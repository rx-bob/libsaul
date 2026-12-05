#ifndef LIBSAUL_H
#define LIBSAUL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct SaulBundle SaulBundle;
typedef struct SaulReplay SaulReplay;
typedef struct SaulCoverage SaulCoverage;
typedef struct SaulShrinker SaulShrinker;
typedef struct SaulFrontier SaulFrontier;
typedef struct SaulFiniteTuples SaulFiniteTuples;

typedef struct SaulBytes {
    const uint8_t* ptr;
    size_t len;
} SaulBytes;

/* Source slices are borrowed for this call. A null proof source selects standalone mode. */
SaulBundle* saul_bundle_compile(
    SaulBytes laws_name,  SaulBytes laws_src,
    SaulBytes proof_name, SaulBytes proof_src
);

/* Release returned buffers with saul_bytes_free. */
SaulBytes saul_bundle_verify(SaulBundle* bundle);
/* Describe a single verified machine as UTF-8 JSON. The returned bytes own
 * their contents and may outlive bundle. Errors have {"ok":false,"error":"..."}.
 *
 * A successful document has ok=true, schema_version={major:1,minor:7}, machine
 * (the declared name), init (ordered members), state_type and action_type
 * (type IDs), and types (the reachable type graph). Reject unsupported major
 * versions and malformed documents. Empty collections are represented by [].
 * Since minor 3, world_type identifies the associated world state record
 * in the same graph. It is absent for worldless machines and older minors.
 * Since minor 5, coverage_targets lists the machine's law target names in
 * coverage report order, including unsupported targets. Earlier minors omit it.
 * Since minor 7, has_choice reports whether any service transition can reach
 * a choice expression. Initialization of a verified machine is deterministic.
 * Since minor 4, effects contains the machine's declared effects in order, or
 * [] when it has none. Each entry has name, parameters (ordered external
 * members), and result_type (the public reply's type ID). The native effect
 * machinery supplies the current world and consumes the successor internally.
 *
 * A member has name and type (an ID). Type IDs are local to the document.
 * Each type has id and kind with these additional properties:
 *   scalar       name ("Bool", "Nat", "Int", or "Symbol"), optional bounds
 *                with exact inclusive lower and upper integers
 *   record       name, parameters (names), fields (ordered members)
 *   sum          name, parameters (names), constructors (ordered entries with
 *                declared name and arguments, an ordered member array)
 *                Since minor 6, the prelude Option and Result declarations
 *                carry a prelude discriminator with the declaration name.
 *   application  declaration (record/sum ID), type_arguments (ordered IDs)
 *   map          key_type (payload-free sum ID), value_type (type ID)
 *   parameter    declaration (its declaring record/sum ID), index (zero-based
 *                in that declaration's parameters array)
 * The state record's fields are service fields. The action sum's constructors
 * are actions. A generic declaration describes its open shape and can be
 * referenced by multiple applications. References may be forward or recursive.
 * A map wire object contains exactly one value for each named key. Encoders
 * write keys in declaration order. Decoders also accept a different order.
 */
SaulBytes saul_machine_describe(SaulBundle* bundle, SaulBytes machine);
/* Export constructor, dispatcher, and verified invariant assumptions for a
 * deterministic primitive machine. Request schema version 1. Returned UTF-8
 * bytes own their contents and may outlive bundle. Release with saul_bytes_free.
 * Unsupported nodes return ok=false with node and source coordinates.
 *
 * Success returns ok=true, version, contract_id (same source identity as the
 * coverage report), machine, ordered state members, init and
 * step definitions (params, result type, body), ordered actions (name, qualified
 * constructor, params), invariants (name, params, body), and functions (reachable
 * helper definitions keyed by qualified name). A member has name and type.
 * Types have kind (bool, nat, int, symbol, record, action, result). Bounded types
 * have inclusive lower and upper as decimal strings.
 *
 * Expression objects have an op. Literals carry value (integer decimal string,
 * boolean, or symbol string). Variable and field names, callable names and
 * constructor names are explicit. Calls and constructors have ordered args.
 * Match arms are ordered and carry pattern and body. If expressions choose
 * exactly one of then and else. Nat subtraction saturates at zero and integer
 * arithmetic is unbounded. StepResult.rejected has a reason and preserves the
 * step pre-state. The $reject_with_successor builtin carries reason and state.
 */
#define SAUL_OBLIGATION_EXPORT_VERSION 1u
SaulBytes saul_machine_export_obligations(SaulBundle* bundle, SaulBytes machine, uint32_t version);
/* Compose one typed primitive model expression for either C/CBMC or SMT-LIB.
 * Request is JSON {dialect:"c"|"smt", op:string, args:[{sort:"int"|"bool",term:string}]}.
 * Returns owned JSON {ok:true,sort,term} or {ok:false,error}; free with
 * saul_bytes_free. Inputs are borrowed for this call. Terms are trusted host
 * compiler expressions, not text from an untrusted source. Nat.- saturates.
 * Numeric SMT terms retain unbounded integer semantics. */
SaulBytes saul_model_render(SaulBytes request_json);
SaulBytes saul_machine_init(SaulBundle* bundle, SaulBytes machine, SaulBytes args_json);
/* A rejected outcome has a reason and includes state when the action declares
 * a rejected successor. Reason-only rejection outcomes preserve the old state.
 */
SaulBytes saul_machine_step(SaulBundle* bundle, SaulBytes machine, SaulBytes state_json, SaulBytes action_json);
/* Checks init_args and the ordered steps' action inputs, including environment
 * steps, against the verified machine without evaluating them. Returns ok=true
 * on success, or ok=false with an error and, for invalid inputs, a step index.
 * Index zero means initialization and action steps are one-based.
 */
SaulBytes saul_machine_validate_trace(SaulBundle* bundle, SaulBytes machine, SaulBytes trace_json);
SaulBytes saul_machine_generate_traces(
    SaulBundle* bundle, SaulBytes machine,
    uint64_t seed, uint32_t count, uint32_t max_steps
);

/*
 * Start returns NULL for an invalid bundle or machine, failed verification, or
 * allocation failure. Each session borrows one verified bundle and retains a
 * reference until saul_replay_free. Sessions have independent model state.
 * Callers must coordinate release with any operations on the same handle.
 *
 * Begin init with an argument array, then begin actions with {"name":...,"args":[...]}.
 * Every successful begin returns ok:true and requires a matching finish. Init
 * also returns state_fields, an array of the declared state field names.
 * Finish observes {"status":"accepted","state":{...}} with all named state fields,
 * {"status":"rejected","reason":"...","state":{...}} for a rejected action,
 * {"status":"rejected","reason":"..."} for a rejected init, or
 * {"status":"host_crash"} for a host failure. The reason must match exactly.
 * Omitting a reason yields a reason mismatch when the model rejects. A
 * rejected action must report state, which must match the declared rejected
 * successor or the pre-action state when no successor is declared.
 *
 * A service action's trailing parameter named world and typed as its
 * associated world record is supplied by the session from the live world
 * at begin-action. JSON args, generated machine schemas, and trace inputs
 * omit it. Supplying an extra argument is an error. The deterministic
 * saul_machine_step API returns LiveWorldRequired for these actions.

 *
 * Finish returns an object with ok:true, kind, action ("init" during
 * initialization), field_path, expected and actual. Field path is an array of
 * field names and argument indices. Kind is matched, status_mismatch,
 * field_mismatch, reason_mismatch, or host_crash. A match has an empty path and
 * null expected and actual. A divergence, host crash, or matched rejected
 * initialization terminates the session. A matched rejected action commits
 * the declared successor or preserves the previous model state. A finite-choice divergence additionally provides
 * rejected_candidates with each candidate's kind, field_path, and the source
 * spans of the selected alternatives (source index and start/end byte offsets).
 *
 * Invalid calls return {"ok":false,"error":"..."} and preserve protocol state.
 * Input slices are borrowed only during the call. Free all reply buffers with
 * saul_bytes_free. An empty reply indicates allocation failure.
 */
SaulReplay* saul_replay_start(SaulBundle* bundle, SaulBytes machine);
SaulBytes saul_replay_begin_init(SaulReplay* replay, SaulBytes args_json);
SaulBytes saul_replay_finish_init(SaulReplay* replay, SaulBytes observation_json);
SaulBytes saul_replay_begin_action(SaulReplay* replay, SaulBytes action_json);
SaulBytes saul_replay_finish_action(SaulReplay* replay, SaulBytes observation_json);
/* World fields and environment actions are separate from service observations.
 * Read returns {"ok":true,"value":...} once initialization begins. Environment
 * takes the usual named action and arguments and returns ok and status, plus
 * a reason on rejection. Call it between initialized service actions.
 * Machines without a world return NoWorld. The proof must implement the
 * generated world initializer. If that initializer rejects, begin-init
 * returns InvalidOutcome and leaves the session uninitialized.
 */
SaulBytes saul_replay_world_read(SaulReplay* replay, SaulBytes field);
SaulBytes saul_replay_apply_environment(SaulReplay* replay, SaulBytes action_json);
/* Invoke a typed, declared effect during an open service action. The request
 * is {"name":...,"args":[...]}. A successful call returns ok and result and
 * commits the successor world once. Finish includes the ordered effects array
 * (name, args, result) even when the subject later rejects that action.
 * A monitored action can return effect_missing, effect_extra, effect_arguments,
 * effect_forbidden, or effect_order. Its field path is ["effects", operation].
 * The difference identifies the operation and observed index, where present.
 * Expected and actual values contain the relevant argument arrays or null.
 *
 * In LAWS, "monitor action" enables checks and
 * "monitor action requires effect, other_effect" establishes proof obligations.
 * A proof handler can use "expect effect(args)" for one required call,
 * "expect optional effect(args)" for zero or one, "expect forbidden
 * effect(args)" for zero, and "expect ordered effect(args)" for one call in
 * relative order. Repeat an expectation for multiplicity. Matching is
 * unordered unless an expectation is marked ordered.

 */
SaulBytes saul_replay_call_effect(SaulReplay* replay, SaulBytes effect_json);
/* Samples from the current matched replay state between actions. The reply
 * contains ok, action, and environment, or a null action if no actions exist.
 * A generated batch marked incremental contains initialization plans only.
 * A finite choice verdict includes choice_paths, an array of compatible
 * sequences of source spans. On divergence these are the paths most compatible
 * with the observed calls and outcome; rejected_candidates retains all paths.
 */
SaulBytes saul_replay_next_action(SaulReplay* replay, uint64_t seed);
void saul_replay_free(SaulReplay* replay);

/* A coverage run owns counts for one named, verified machine. Start returns
 * NULL on invalid input. Covered replays retain the run and its bundle until
 * freed. Coordinate release with operations on the same handle.
 *
 * Normal replays credit actions and source branches when finishing with a
 * valid observation, including rejected actions and diverging observations.
 * Initialization, host crashes, and the other replay purposes add no normal
 * coverage. A matched witness action credits only applicable premise targets.
 * An unfinished step adds no coverage.
 *
 * A report has ok, machine, snapshots, actions, branches, and fields. Actions
 * include their declared name, span and count. Branch entries include action,
 * declaration, span, kind (guard, conditional, match_arm, choice), outcome and count.
 * Guard/conditional outcomes are 0=false and 1=true. Match outcomes are
 * zero-based arm indices. Choice outcomes are zero-based alternative indices.
 * Spans contain a source name and start/end byte
 * offsets. Each field includes its name, first observed value (or null) and
 * a varied flag. Release reports with saul_bytes_free.
 */
enum {
    SAUL_REPLAY_PURPOSE_NORMAL = 0,
    SAUL_REPLAY_PURPOSE_WITNESS = 1,
    SAUL_REPLAY_PURPOSE_SHRINK = 2,
    SAUL_REPLAY_PURPOSE_SETUP = 3
};
SaulCoverage* saul_coverage_start(SaulBundle* bundle, SaulBytes machine);
SaulReplay* saul_replay_start_covered(SaulCoverage* run, uint32_t purpose);
SaulBytes saul_coverage_report(SaulCoverage* run);
/* required_json is an array of law names. The report lists each requirement
 * with status hit, unhit, unsupported, or unknown. requirements_met is true
 * when all requirements hit. An unhit requirement is not a native error.
 */
SaulBytes saul_coverage_report_required(SaulCoverage* run, SaulBytes required_json);
/* Search takes {"targets":[...],"depth":N,"states":N,"inputs":N}. The
 * bounds limit path length, visited states, and input attempts per state.
 * Search returns candidate inputs and does not credit any coverage.
 */
SaulBytes saul_coverage_search(SaulCoverage* run, SaulBytes search_json);
void saul_coverage_free(SaulCoverage* run);

SaulShrinker* saul_shrinker_start(SaulBundle* bundle, SaulBytes machine, SaulBytes failing_trace_json);
/* A null pointer and zero length indicate convergence. Report each candidate before requesting another. */
SaulBytes saul_shrinker_next(SaulShrinker* shrinker);
void saul_shrinker_report(SaulShrinker* shrinker, bool still_failing);
SaulBytes saul_shrinker_best(SaulShrinker* shrinker);
void saul_shrinker_free(SaulShrinker* shrinker);

void saul_bytes_free(SaulBytes bytes);
void saul_bundle_free(SaulBundle* bundle);

/* Independent breadth-first session. The caller owns and frees each session;
 * all input slices are borrowed only during a call. Replies are owned SaulBytes
 * freed with saul_bytes_free. The caller compares model and subject before
 * visiting a state and supplies canonical, complete equality keys for both.
 * Supply all roots (parent=-1) before taking the first queued node; children
 * are accepted only for the current node returned by next. Input must
 * be a JSON value: initialization arguments for roots and action objects for
 * children. Duplicate equality compares both keys byte-for-byte, not hashes.
 * Visit returns {ok:true,kind:inserted|duplicate,id} or {ok:true,kind:limit};
 * errors are {ok:false,error}. The caller retains the pending edge on a limit
 * or mismatch. Path returns the ordered JSON array of input fragments. next
 * returns -1 when empty. Work reservation is atomic and never consumes the
 * budget on failure. Free cancels all remaining work and releases all memory.
 * Each session is externally synchronized and independent of all bundles. */
SaulFrontier* saul_frontier_start(uint32_t max_states, uint64_t max_work);
bool saul_frontier_reserve(SaulFrontier* frontier, uint64_t amount);
SaulBytes saul_frontier_visit(SaulFrontier* frontier, int64_t parent, SaulBytes input_json, SaulBytes model_key, SaulBytes host_key);
int64_t saul_frontier_next(SaulFrontier* frontier);
SaulBytes saul_frontier_path(SaulFrontier* frontier, uint64_t id);
void saul_frontier_free(SaulFrontier* frontier);

/* Lazy ordered Cartesian product. domain_json is an array of descriptors
 * {"type":"int","min":"decimal","max":"decimal"} or
 * {"type":"bool","min":false,"max":true}. Integer bounds are canonical
 * signed decimal strings of arbitrary size. The last coordinate varies
 * fastest. Zero coordinates yield one empty tuple. Start returns NULL for an
 * invalid domain or allocation failure. next returns owned JSON bytes of
 * {ok:true,done:false,values:[...]} or {ok:true,done:true}, or an error reply.
 * Integer tokens are exact; a caller must parse them without floating point.
 * Free cancels enumeration and releases all memory. */
SaulFiniteTuples* saul_finite_tuples_start(SaulBytes domain_json);
SaulBytes saul_finite_tuples_next(SaulFiniteTuples* tuples);
void saul_finite_tuples_free(SaulFiniteTuples* tuples);

#ifdef __cplusplus
}
#endif
#endif
