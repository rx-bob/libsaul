#include "libsaul.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

static SaulBytes input(const char *text) {
    return (SaulBytes){ (const uint8_t *)text, strlen(text) };
}

static const uint8_t *find_text(SaulBytes bytes, const char *text) {
    size_t len = strlen(text);
    if (!bytes.ptr || bytes.len < len) return NULL;
    for (size_t i = 0; i <= bytes.len - len; ++i) {
        if (memcmp(bytes.ptr + i, text, len) == 0) return bytes.ptr + i;
    }
    return NULL;
}

static bool contains(SaulBytes bytes, const char *text) {
    return find_text(bytes, text) != NULL;
}

static size_t read_schema_id(SaulBytes bytes, const char *prefix) {
    const uint8_t *match = find_text(bytes, prefix);
    assert(match);
    const uint8_t *cursor = match + strlen(prefix);
    const uint8_t *end = bytes.ptr + bytes.len;
    assert(cursor < end && *cursor >= '0' && *cursor <= '9');
    size_t id = 0;
    while (cursor < end && *cursor >= '0' && *cursor <= '9') {
        id = id * 10 + (*cursor++ - '0');
    }
    return id;
}

static void expect_and_free(SaulBytes bytes, const char *text) {
    if (!contains(bytes, text)) {
        fprintf(stderr, "Expected %s in native response: ", text);
        if (bytes.ptr) fwrite(bytes.ptr, 1, bytes.len, stderr);
        fputc('\n', stderr);
    }
    assert(contains(bytes, text));
    saul_bytes_free(bytes);
}

static void replay_account_test(void) {
    static const char laws[] =
        "machine Account\n"
        "  field balance: Nat\n"
        "  init(initial: Nat)\n"
        "  action deposit(amount: Nat)\n"
        "  action clear()\n"
        "end\n";
    static const char proof[] =
        "require \"LAWS\"\n"
        "implement Account\n"
        "  def init(initial: Nat) : StepResult(Account)\n"
        "    guard initial > 0, :below_minimum\n"
        "    StepResult.accepted(Account.new(balance: initial))\n"
        "  end\n"
        "  on deposit(amount: Nat) do\n"
        "    self.with(balance: self.balance + amount)\n"
        "  end\n"
        "  on clear() do\n"
        "    reject :cleared, self.with(balance: 0)\n"
        "  end\n"
        "end\n";
    static const char deposit[] = "{\"name\":\"deposit\",\"args\":[1]}";
    static const char clear[] = "{\"name\":\"clear\",\"args\":[]}";
    static const char cleared[] = "{\"status\":\"rejected\",\"reason\":\"cleared\",\"state\":{\"balance\":0}}";
    static const char observed_two[] = "{\"status\":\"accepted\",\"state\":{\"balance\":2}}";
    static const char *replies[] = {
        "{\"ok\":true,\"kind\":\"matched\",\"action\":\"init\",\"field_path\":[],\"expected\":null,\"actual\":null}",
        "{\"ok\":true,\"kind\":\"matched\",\"action\":\"deposit\",\"field_path\":[],\"expected\":null,\"actual\":null}",
        "{\"ok\":true,\"kind\":\"field_mismatch\",\"action\":\"deposit\",\"field_path\":[\"balance\"],\"expected\":3,\"actual\":4}",
        "{\"ok\":true,\"kind\":\"matched\",\"action\":\"clear\",\"field_path\":[],\"expected\":null,\"actual\":null}",
    };
    SaulBundle *bundle = saul_bundle_compile(input("LAWS"), input(laws), input("PROOF"), input(proof));
    assert(bundle);
    SaulBytes export = saul_machine_export_obligations(bundle, input("Account"), SAUL_OBLIGATION_EXPORT_VERSION);
    SaulBytes repeated = saul_machine_export_obligations(bundle, input("Account"), SAUL_OBLIGATION_EXPORT_VERSION);
    assert(export.len == repeated.len && export.ptr != repeated.ptr);
    assert(memcmp(export.ptr, repeated.ptr, export.len) == 0);
    saul_bytes_free(repeated);
    expect_and_free(saul_machine_export_obligations(bundle, input("Account"), 0), "UnsupportedObligationVersion");
    expect_and_free(saul_machine_step(bundle, input("Account"), input("{\"balance\":11}"), input(clear)), cleared);
    assert(saul_replay_start(bundle, input("Unknown")) == NULL);
    assert(saul_coverage_start(bundle, input("Unknown")) == NULL);
    SaulCoverage *coverage = saul_coverage_start(bundle, input("Account"));
    assert(coverage);
    assert(saul_replay_start_covered(coverage, UINT32_MAX) == NULL);
    SaulReplay *sessions[] = {
        saul_replay_start_covered(coverage, SAUL_REPLAY_PURPOSE_NORMAL),
        saul_replay_start(bundle, input("Account")),
        saul_replay_start(bundle, input("Account")),
    };
    for (size_t i = 0; i < sizeof(sessions) / sizeof(*sessions); ++i) assert(sessions[i]);
    saul_bundle_free(bundle); /* Replay handles retain the bundle. */

    static const struct {
        size_t session;
        bool init;
        const char *args;
        const char *observation;
        size_t reply;
    } transitions[] = {
        {0, true, "[1]", "{\"status\":\"accepted\",\"state\":{\"balance\":1}}", 0},
        {1, true, "[10]", "{\"status\":\"accepted\",\"state\":{\"balance\":10}}", 0},
        {0, false, deposit, observed_two, 1},
        {1, false, deposit, "{\"status\":\"accepted\",\"state\":{\"balance\":11}}", 1},
        {2, true, "[0]", "{\"status\":\"rejected\",\"reason\":\"below_minimum\"}", 0},
        {0, false, deposit, "{\"status\":\"accepted\",\"state\":{\"balance\":4}}", 2},
        {1, false, clear, cleared, 3},
        {1, false, deposit, "{\"status\":\"accepted\",\"state\":{\"balance\":1}}", 1},
    };
    for (size_t i = 0; i < sizeof(transitions) / sizeof(*transitions); ++i) {
        SaulReplay *replay = sessions[transitions[i].session];
        SaulBytes args = input(transitions[i].args);
        SaulBytes observation = input(transitions[i].observation);
        if (transitions[i].init) {
            expect_and_free(saul_replay_begin_init(replay, args), "{\"ok\":true,\"state_fields\":[\"balance\"]}");
            expect_and_free(saul_replay_finish_init(replay, observation), replies[transitions[i].reply]);
        } else {
            expect_and_free(saul_replay_begin_action(replay, args), "{\"ok\":true}");
            if (i == 2) {
                expect_and_free(saul_replay_finish_action(replay, input("{")), "InvalidJson");
                expect_and_free(saul_replay_finish_action(replay, input("{\"status\":\"accepted\",\"state\":{}}")), "InvalidValue");
            }
            expect_and_free(saul_replay_finish_action(replay, observation), replies[transitions[i].reply]);
        }
    }
    expect_and_free(saul_replay_finish_action(sessions[1], input(observed_two)), "InvalidReplayOrder");
    expect_and_free(saul_replay_begin_action(sessions[0], input(deposit)), "ReplayTerminated");
    expect_and_free(saul_replay_begin_action(sessions[2], input(deposit)), "ReplayTerminated");
    expect_and_free(saul_replay_begin_action(NULL, input(deposit)), "InvalidReplay");
    SaulBytes report = saul_coverage_report(coverage);
    assert(contains(report, "\"snapshots\":2"));
    assert(contains(report, "\"kind\":\"match_arm\",\"outcome\":0,\"count\":2"));
    assert(contains(report, "\"name\":\"balance\",\"varied\":true,\"first\":2"));
    saul_bytes_free(report);
    expect_and_free(saul_coverage_report_required(coverage, input("[\"unknown_law\"]")), "\"status\":\"unknown\"");
    expect_and_free(saul_coverage_report_required(coverage, input("[true]")), "InvalidValue");
    expect_and_free(saul_coverage_search(coverage,
        input("{\"targets\":[\"unknown_law\"],\"depth\":0,\"states\":0,\"inputs\":0}")), "\"reason\":\"unknown_target\"");
    expect_and_free(saul_coverage_search(coverage,
        input("{\"targets\":[],\"depth\":-1,\"states\":2,\"inputs\":3}")), "InvalidValue");
    saul_coverage_free(coverage);
    expect_and_free(saul_coverage_report(NULL), "InvalidCoverage");
    for (size_t i = 0; i < sizeof(sessions) / sizeof(*sessions); ++i) saul_replay_free(sessions[i]);
    saul_replay_free(NULL);
    assert(contains(export, "\"version\":1"));
    expect_and_free(export, "$reject_with_successor");

}

static void test_machine_description(void) {
    static const char laws[] =
        "machine Account\n"
        "  field balance: Nat\n"
        "  init(initial: Nat, minimum: Nat)\n"
        "  action deposit(amount: Nat)\n"
        "end\n";
    static const char proof[] =
        "require \"LAWS\"\n"
        "implement Account\n"
        "  def init(initial: Nat, minimum: Nat) : StepResult(Account)\n"
        "    guard initial >= minimum, :below_minimum\n"
        "    StepResult.accepted(Account.new(balance: initial))\n"
        "  end\n"
        "  on deposit(amount: Nat) do\n"
        "    self.with(balance: self.balance + amount)\n"
        "  end\n"
        "end\n";
    SaulBundle *bundle = saul_bundle_compile(input("LAWS"), input(laws), input("PROOF"), input(proof));
    assert(bundle);
    SaulBytes first = saul_machine_describe(bundle, input("Account"));
    SaulBytes second = saul_machine_describe(bundle, input("Account"));
    expect_and_free(saul_machine_describe(bundle, input("Missing")), "\"error\":\"UnknownMachine\"");
    expect_and_free(saul_machine_describe(bundle, (SaulBytes){NULL, 1}), "\"error\":\"InvalidBytes\"");
    expect_and_free(saul_machine_validate_trace(bundle, input("Account"),
        input("{\"init_args\":[0,1],\"steps\":[{\"action\":{\"name\":\"deposit\",\"args\":[1]}}]}")),
        "{\"ok\":true}");
    expect_and_free(saul_machine_validate_trace(bundle, input("Account"),
        input("{\"init_args\":[0,1],\"steps\":[{\"action\":{\"name\":\"deposit\",\"args\":[-1]}}]}")),
        "\"step\":1");
    saul_bundle_free(bundle);
    assert(first.ptr && second.ptr && first.len == second.len);
    assert(memcmp(first.ptr, second.ptr, first.len) == 0);
    assert(contains(first, "\"schema_version\":{\"major\":1,\"minor\":7}"));
    assert(contains(first, "\"has_choice\":false"));
    assert(contains(first, "\"machine\":\"Account\""));
    assert(!contains(first, "\"world_type\""));
    assert(contains(first, "\"effects\":[]"));
    assert(contains(first, "\"init\":[{\"name\":\"initial\",\"type\":0},{\"name\":\"minimum\",\"type\":0}]"));
    assert(contains(first, "\"id\":0,\"kind\":\"scalar\",\"name\":\"Nat\""));
    assert(contains(first, "\"fields\":[{\"name\":\"balance\",\"type\":0}]"));
    assert(contains(first, "\"name\":\"deposit\",\"arguments\":[{\"name\":\"amount\",\"type\":0}]"));
    saul_bytes_free(first);
    saul_bytes_free(second);
}

static void finite_choice_test(void) {
    static const char laws[] =
        "machine Router\n"
        "  field account: Nat\n"
        "  init()\n"
        "  action route()\n"
        "  action reuse()\n"
        "end\n";
    static const char proof[] =
        "require \"LAWS\"\n"
        "implement Router\n"
        "  def init() : StepResult(Router)\n"
        "    StepResult.accepted(Router.new(account: 0))\n"
        "  end\n"
        "  on route() do\n"
        "    choose\n"
        "      self.with(account: 1)\n"
        "    or\n"
        "      self.with(account: 2)\n"
        "    or\n"
        "      reject :busy\n"
        "    end\n"
        "  end\n"
        "  on reuse() do\n"
        "    self\n"
        "  end\n"
        "end\n";
    static const char *observations[] = {
        "{\"status\":\"accepted\",\"state\":{\"account\":1}}",
        "{\"status\":\"accepted\",\"state\":{\"account\":2}}",
        "{\"status\":\"rejected\",\"reason\":\"busy\",\"state\":{\"account\":0}}",
        "{\"status\":\"accepted\",\"state\":{\"account\":3}}",
    };
    SaulBundle *bundle = saul_bundle_compile(input("LAWS"), input(laws), input("PROOF"), input(proof));
    assert(bundle);
    expect_and_free(saul_bundle_verify(bundle), "\"ok\":true");
    for (size_t i = 0; i < sizeof(observations) / sizeof(*observations); ++i) {
        SaulReplay *replay = saul_replay_start(bundle, input("Router"));
        assert(replay);
        expect_and_free(saul_replay_begin_init(replay, input("[]")), "\"ok\":true");
        expect_and_free(saul_replay_finish_init(replay, input("{\"status\":\"accepted\",\"state\":{\"account\":0}}")),
                        "\"kind\":\"matched\"");
        expect_and_free(saul_replay_begin_action(replay, input("{\"name\":\"route\",\"args\":[]}")), "\"ok\":true");
        SaulBytes verdict = saul_replay_finish_action(replay, input(observations[i]));
        if (i < 3) {
            expect_and_free(verdict, "\"kind\":\"matched\"");
            expect_and_free(saul_replay_begin_action(replay, input("{\"name\":\"reuse\",\"args\":[]}")), "\"ok\":true");
            const char *reused = i < 2 ? observations[i] : "{\"status\":\"accepted\",\"state\":{\"account\":0}}";
            expect_and_free(saul_replay_finish_action(replay, input(reused)), "\"kind\":\"matched\"");
        } else {
            assert(contains(verdict, "\"kind\":\"field_mismatch\""));
            assert(contains(verdict, "\"rejected_candidates\":[{\"alternatives\":[{\"source\":1"));
            assert(contains(verdict, "},{\"alternatives\":[{\"source\":1"));
            saul_bytes_free(verdict);
            expect_and_free(saul_replay_begin_action(replay, input("{\"name\":\"reuse\",\"args\":[]}")), "ReplayTerminated");
        }
        saul_replay_free(replay);
    }
    saul_bundle_free(bundle);
}

static void world_replay_test(void) {
    static const char laws[] =
        "machine Router\n"
        "  field reads: Nat\n"
        "  world ttl: Nat\n"
        "  world owned: Bool\n"
        "  init()\n"
        "  action probe()\n"
        "  env action advance_day()\n"
        "  env action revoke()\n"
        "end\n";
    static const char proof[] =
        "require \"LAWS\"\n"
        "implement Router\n"
        "  def init() : StepResult(Router)\n"
        "    StepResult.accepted(Router.new(reads: 0))\n"
        "  end\n"
        "  on probe() do\n"
        "    self.with(reads: self.reads + 1)\n"
        "  end\n"
        "end\n"
        "implement RouterWorld\n"
        "  def init() : StepResult(RouterWorld)\n"
        "    StepResult.accepted(RouterWorld.new(ttl: 7, owned: true))\n"
        "  end\n"
        "  on advance_day() do\n"
        "    self.with(ttl: self.ttl - 1)\n"
        "  end\n"
        "  on revoke() do\n"
        "    self.with(owned: false)\n"
        "  end\n"
        "end\n";
    const SaulBytes advance = input("{\"name\":\"advance_day\",\"args\":[]}");
    const SaulBytes revoke = input("{\"name\":\"revoke\",\"args\":[]}");
    const SaulBytes probe = input("{\"name\":\"probe\",\"args\":[]}");
    SaulBundle *bundle = saul_bundle_compile(input("LAWS"), input(laws), input("PROOF"), input(proof));
    static const char bad_proof[] =
        "require \"LAWS\"\n"
        "implement Router\n"
        "  def init() : StepResult(Router)\n"
        "    StepResult.accepted(Router.new(reads: 0))\n"
        "  end\n"
        "  on probe() do\n"
        "    self\n"
        "  end\n"
        "end\n"
        "implement RouterWorld\n"
        "  def init() : StepResult(RouterWorld)\n"
        "    StepResult.accepted(RouterWorld.new(ttl: 7, owned: true))\n"
        "  end\n"
        "  on advance_day() do\n"
        "    self.with(ttl: false)\n"
        "  end\n"
        "  on revoke() do\n"
        "    self.with(owned: false)\n"
        "  end\n"
        "end\n";
    SaulBundle *invalid = saul_bundle_compile(input("LAWS"), input(laws), input("PROOF"), input(bad_proof));
    assert(invalid);
    expect_and_free(saul_bundle_verify(invalid), "\"ok\":false");
    assert(saul_replay_start(invalid, input("Router")) == NULL);
    saul_bundle_free(invalid);
    assert(bundle);
    expect_and_free(saul_bundle_verify(bundle), "\"ok\":true");
    assert(saul_replay_start(bundle, input("RouterWorld")) == NULL);
    SaulReplay *left = saul_replay_start(bundle, input("Router"));
    SaulReplay *right = saul_replay_start(bundle, input("Router"));
    assert(left && right);
    expect_and_free(saul_replay_world_read(left, input("ttl")), "InvalidReplayOrder");
    expect_and_free(saul_replay_apply_environment(left, advance), "InvalidReplayOrder");
    SaulReplay *replays[] = { left, right };
    for (size_t i = 0; i < sizeof(replays) / sizeof(*replays); ++i) {
        expect_and_free(saul_replay_begin_init(replays[i], input("[]")), "\"state_fields\":[\"reads\"]");
        expect_and_free(saul_replay_world_read(replays[i], input("ttl")), "\"value\":7");
        expect_and_free(saul_replay_finish_init(replays[i], input("{\"status\":\"accepted\",\"state\":{\"reads\":0}}")),
                        "\"kind\":\"matched\"");
    }
    for (int day = 0; day < 6; ++day) {
        expect_and_free(saul_replay_apply_environment(left, advance), "\"status\":\"accepted\"");
    }
    expect_and_free(saul_replay_world_read(left, input("ttl")), "\"value\":1");
    expect_and_free(saul_replay_apply_environment(left, revoke), "\"status\":\"accepted\"");
    expect_and_free(saul_replay_world_read(left, input("owned")), "\"value\":false");
    expect_and_free(saul_replay_apply_environment(left, probe), "InvalidValue");
    expect_and_free(saul_replay_world_read(left, input("reads")), "UnknownWorldField");
    expect_and_free(saul_replay_apply_environment(left, advance), "\"status\":\"accepted\"");
    expect_and_free(saul_replay_world_read(left, input("ttl")), "\"value\":0");
    expect_and_free(saul_replay_world_read(right, input("ttl")), "\"value\":7");
    expect_and_free(saul_replay_world_read(right, input("owned")), "\"value\":true");
    expect_and_free(saul_replay_begin_action(left, probe), "\"ok\":true");
    expect_and_free(saul_replay_apply_environment(left, advance), "InvalidReplayOrder");
    expect_and_free(saul_replay_world_read(left, input("ttl")), "\"value\":0");
    expect_and_free(saul_replay_finish_action(left, input("{\"status\":\"accepted\",\"state\":{\"reads\":1}}")),
                    "\"kind\":\"matched\"");
    expect_and_free(saul_machine_generate_traces(bundle, input("Router"), 42, 4, 8), "\"environment\":true");
    for (size_t i = 0; i < sizeof(replays) / sizeof(*replays); ++i) saul_replay_free(replays[i]);
    saul_bundle_free(bundle);
}

static void effect_replay_test(void) {
    static const char laws[] =
        "machine Provider\n"
        "  field reads: Nat\n"
        "  world ttl: Nat\n"
        "  world other: Nat\n"
        "  init()\n"
        "  action query()\n"
        "  action query_rejected()\n"
        "  monitor query requires provider_query\n"
        "  env action advance_day()\n"
        "  env action fill_account()\n"
        "  env action external_query(account: Nat, topic: Nat)\n"
        "  effect provider_query(account: Nat, topic: Nat): Result(Nat, Symbol)\n"
        "end\n";
    static const char proof[] =
        "require \"LAWS\"\n"
        "implement Provider\n"
        "  def init() : StepResult(Provider)\n"
        "    StepResult.accepted(Provider.new(reads: 0))\n"
        "  end\n"
        "  on query() do\n"
        "    expect provider_query(1, 1)\n"
        "    self.with(reads: self.reads + 1)\n"
        "  end\n"
        "  on query_rejected() do\n"
        "    reject :declined\n"
        "  end\n"
        "end\n"
        "implement ProviderWorld\n"
        "  def init() : StepResult(ProviderWorld)\n"
        "    StepResult.accepted(ProviderWorld.new(ttl: 7, other: 0))\n"
        "  end\n"
        "  on advance_day() do\n"
        "    self.with(ttl: self.ttl - 1)\n"
        "  end\n"
        "  on fill_account() do\n"
        "    self.with(other: 1)\n"
        "  end\n"
        "  on external_query(account: Nat, topic: Nat) do\n"
        "    self.provider_query(account, topic).world\n"
        "  end\n"
        "  def provider_query(self, account: Nat, topic: Nat) : ProviderWorld_provider_query_Effect\n"
        "    if account != 1 or topic != 1 then\n"
        "      ProviderWorld_provider_query_Effect.new(world: self, result: Result.err(:unknown_topic))\n"
        "    elsif self.ttl > 0 then\n"
        "      ProviderWorld_provider_query_Effect.new(world: self, result: Result.ok(0))\n"
        "    elsif self.other >= 1 then\n"
        "      ProviderWorld_provider_query_Effect.new(world: self, result: Result.err(:quota_exceeded))\n"
        "    else\n"
        "      ProviderWorld_provider_query_Effect.new(world: self.with(ttl: 7), result: Result.ok(1))\n"
        "    end\n"
        "  end\n"
        "end\n";
    const SaulBytes advance = input("{\"name\":\"advance_day\",\"args\":[]}");
    const SaulBytes fill = input("{\"name\":\"fill_account\",\"args\":[]}");
    const SaulBytes query = input("{\"name\":\"query\",\"args\":[]}");
    const SaulBytes rejected = input("{\"name\":\"query_rejected\",\"args\":[]}");
    const SaulBytes effect = input("{\"name\":\"provider_query\",\"args\":[1,1]}");
    const SaulBytes external = input("{\"name\":\"external_query\",\"args\":[1,1]}");
    const char *free = "\"$variant\":\"ok\",\"$args\":[0]";
    const char *consumed = "\"$variant\":\"ok\",\"$args\":[1]";
    const char *quota = "\"$variant\":\"err\",\"$args\":[{\"$sym\":\"quota_exceeded\"}]";
    SaulBundle *bundle = saul_bundle_compile(input("LAWS"), input(laws), input("PROOF"), input(proof));
    assert(bundle);
    expect_and_free(saul_bundle_verify(bundle), "\"ok\":true");
    SaulReplay *replay = saul_replay_start(bundle, input("Provider"));
    assert(replay);
    expect_and_free(saul_replay_begin_init(replay, input("[]")), "\"ok\":true");
    expect_and_free(saul_replay_call_effect(replay, effect), "InvalidReplayOrder");
    expect_and_free(saul_replay_finish_init(replay, input("{\"status\":\"accepted\",\"state\":{\"reads\":0}}")),
                    "\"kind\":\"matched\"");
    for (int day = 0; day < 6; ++day) expect_and_free(saul_replay_apply_environment(replay, advance), "\"ok\":true");
    expect_and_free(saul_replay_call_effect(replay, effect), "InvalidReplayOrder");
    expect_and_free(saul_replay_world_read(replay, input("ttl")), "\"value\":1");
    expect_and_free(saul_replay_begin_action(replay, query), "\"ok\":true");
    expect_and_free(saul_replay_call_effect(replay, effect), free);
    expect_and_free(saul_replay_finish_action(replay, input("{\"status\":\"accepted\",\"state\":{\"reads\":1}}")),
                    "\"effects\":[{\"name\":\"provider_query\",\"args\":[1,1]");
    expect_and_free(saul_replay_apply_environment(replay, advance), "\"ok\":true");
    expect_and_free(saul_replay_world_read(replay, input("ttl")), "\"value\":0");

    expect_and_free(saul_replay_begin_action(replay, rejected), "\"ok\":true");
    expect_and_free(saul_replay_call_effect(replay, input("{\"name\":\"provider_query\",\"args\":[false,1]}")), "InvalidValue");
    expect_and_free(saul_replay_call_effect(replay, effect), consumed);
    expect_and_free(saul_replay_call_effect(replay, effect), free);
    SaulBytes verdict = saul_replay_finish_action(replay, input(
        "{\"status\":\"rejected\",\"reason\":\"declined\",\"state\":{\"reads\":1}}"));
    assert(contains(verdict, "\"kind\":\"matched\"") && contains(verdict, consumed) && contains(verdict, free));
    saul_bytes_free(verdict);
    expect_and_free(saul_replay_world_read(replay, input("ttl")), "\"value\":7");

    for (int day = 0; day < 7; ++day) expect_and_free(saul_replay_apply_environment(replay, advance), "\"ok\":true");
    expect_and_free(saul_replay_apply_environment(replay, external), "\"ok\":true");
    expect_and_free(saul_replay_world_read(replay, input("ttl")), "\"value\":7");
    expect_and_free(saul_replay_apply_environment(replay, fill), "\"ok\":true");
    for (int day = 0; day < 7; ++day) expect_and_free(saul_replay_apply_environment(replay, advance), "\"ok\":true");
    expect_and_free(saul_replay_begin_action(replay, query), "\"ok\":true");
    expect_and_free(saul_replay_call_effect(replay, effect), quota);
    expect_and_free(saul_replay_finish_action(replay, input("{\"status\":\"accepted\",\"state\":{\"reads\":2}}")),
                    "\"kind\":\"matched\"");
    expect_and_free(saul_replay_world_read(replay, input("ttl")), "\"value\":0");
    saul_replay_free(replay);
    SaulReplay *missing = saul_replay_start(bundle, input("Provider"));
    assert(missing);
    expect_and_free(saul_replay_begin_init(missing, input("[]")), "\"ok\":true");
    expect_and_free(saul_replay_finish_init(missing, input("{\"status\":\"accepted\",\"state\":{\"reads\":0}}")),
                    "\"kind\":\"matched\"");
    expect_and_free(saul_replay_begin_action(missing, query), "\"ok\":true");
    expect_and_free(saul_replay_world_read(missing, input("ttl")), "\"value\":7");
    expect_and_free(saul_replay_finish_action(missing, input("{\"status\":\"accepted\",\"state\":{\"reads\":1}}")),
                    "\"kind\":\"effect_missing\",\"action\":\"query\",\"field_path\":[\"effects\",\"provider_query\"],\"expected\":[1,1]");
    saul_replay_free(missing);
    saul_bundle_free(bundle);
}

static void frontier_test(void) {
    SaulFrontier *a = saul_frontier_start(2, 3), *b = saul_frontier_start(4, 20);
    assert(a && b);
    expect_and_free(saul_frontier_visit(a, -1, input("[0]"), input("model"), input("host")), "\"id\":0");
    expect_and_free(saul_frontier_visit(a, -1, input("[1]"), input("model"), input("other")), "\"id\":1");
    char borrowed_root[] = "[2]";
    expect_and_free(saul_frontier_visit(b, -1, input(borrowed_root), input("model"), input("host")), "\"id\":0");
    borrowed_root[1] = '9';
    expect_and_free(saul_frontier_visit(a, 0, input("{}"), input("new"), input("host")), "InvalidParentOrder");
    assert(saul_frontier_reserve(a, 2));
    assert(!saul_frontier_reserve(a, 2));
    assert(saul_frontier_reserve(a, 1));
    assert(saul_frontier_next(a) == 0);
    expect_and_free(saul_frontier_visit(a, -1, input("[3]"), input("m"), input("h")), "RootsClosed");
    expect_and_free(saul_frontier_visit(a, 0, input("{\"name\":\"take\",\"args\":[]}"), input("model"), input("host")), "\"kind\":\"duplicate\"");
    expect_and_free(saul_frontier_visit(a, 0, input("{}"), input("new"), input("host")), "\"kind\":\"limit\"");
    expect_and_free(saul_frontier_visit(a, 0, input("invalid"), input("new"), input("host")), "InvalidJson");
    assert(saul_frontier_next(a) == 1);
    expect_and_free(saul_frontier_visit(a, 0, input("{}"), input("new"), input("host")), "InvalidParentOrder");
    assert(saul_frontier_next(a) == -1);
    expect_and_free(saul_frontier_path(a, 1), "[[1]]");
    saul_frontier_free(a); /* cancellation leaves other sessions intact */
    assert(saul_frontier_next(b) == 0);
    expect_and_free(saul_frontier_visit(b, 0, input("{\"name\":\"take\",\"args\":[]}"), input("m2"), input("host")), "\"id\":1");
    expect_and_free(saul_frontier_path(b, 1), "[[2],{\"name\":\"take\",\"args\":[]}]");
    expect_and_free(saul_frontier_path(b, 2), "InvalidNode");
    saul_frontier_free(b);
    SaulFiniteTuples *tuples = saul_finite_tuples_start(input("[{\"type\":\"int\",\"min\":\"18446744073709551616\",\"max\":\"18446744073709551617\"},{\"type\":\"bool\",\"min\":false,\"max\":true}]"));
    assert(tuples);
    expect_and_free(saul_finite_tuples_next(tuples), "[18446744073709551616,false]");
    expect_and_free(saul_finite_tuples_next(tuples), "[18446744073709551616,true]");
    expect_and_free(saul_finite_tuples_next(tuples), "[18446744073709551617,false]");
    expect_and_free(saul_finite_tuples_next(tuples), "[18446744073709551617,true]");
    expect_and_free(saul_finite_tuples_next(tuples), "\"done\":true");
    saul_finite_tuples_free(tuples);
    tuples = saul_finite_tuples_start(input("[]"));
    assert(tuples);
    expect_and_free(saul_finite_tuples_next(tuples), "\"values\":[]");
    expect_and_free(saul_finite_tuples_next(tuples), "\"done\":true");
    saul_finite_tuples_free(tuples);
    assert(!saul_finite_tuples_start(input("[{\"type\":\"int\",\"min\":\"01\",\"max\":\"2\"}]")));
}

void saul_c_consumer_test(void) {
    expect_and_free(saul_model_render(input("{\"dialect\":\"smt\",\"op\":\"Nat.-\",\"args\":[{\"sort\":\"int\",\"term\":\"x\"},{\"sort\":\"int\",\"term\":\"y\"}]}")), "(ite (< x y) 0 (- x y))");
    expect_and_free(saul_model_render(input("{\"dialect\":\"c\",\"op\":\"Nat.-\",\"args\":[{\"sort\":\"int\",\"term\":\"x\"},{\"sort\":\"bool\",\"term\":\"y\"}]}")), "InvalidModelSort");
    frontier_test();
    effect_replay_test();
    world_replay_test();
    finite_choice_test();
    test_machine_description();
    replay_account_test();
    static const char laws[] =
        "machine Counter\n"
        "  field value: Nat\n"
        "  init(value: Nat)\n"
        "  action bump()\n"
        "end\n"
        "law :reflexive do |n: Nat|\n"
        "  n == n\n"
        "end\n";
    static const char proof[] =
        "require \"LAWS\"\n"
        "implement Counter\n"
        "  def init(value: Nat) : StepResult(Counter)\n"
        "    StepResult.accepted(Counter.new(value: value))\n"
        "  end\n"
        "  on bump() do\n"
        "    self.with(value: self.value + 1)\n"
        "  end\n"
        "end\n"
        "proof :reflexive do |n|\n"
        "  refl\n"
        "end\n";
    SaulBundle *bundle = saul_bundle_compile(input("LAWS"), input(laws), input("PROOF"), input(proof));
    assert(bundle);
    expect_and_free(saul_bundle_verify(bundle), "\"ok\":true");
    SaulBytes machine = input("Counter");
    expect_and_free(saul_machine_init(bundle, machine, input("[1]")), "\"value\":1");
    expect_and_free(saul_machine_step(bundle, machine, input("{\"value\":1}"),
        input("{\"name\":\"bump\",\"args\":[]}")), "\"value\":2");
    expect_and_free(saul_machine_generate_traces(bundle, machine, 42, 4, 8), "\"traces\"");
    expect_and_free(saul_machine_init(bundle, machine, input("[oops]")), "error");
    expect_and_free(saul_machine_generate_traces(bundle, input("Unknown"), 0, 0, 0), "error");
    expect_and_free(saul_machine_init(bundle, input(""), input("[]")), "error");
    expect_and_free(saul_machine_step(bundle, machine, input("not-json"), input("{}")), "error");
    expect_and_free(saul_machine_init(bundle, (SaulBytes){NULL, 1}, input("[]")), "InvalidBytes");
    expect_and_free(saul_machine_step(NULL, machine, input("{}"), input("{}")), "InvalidBundle");
    expect_and_free(saul_machine_generate_traces(bundle, (SaulBytes){NULL, 1}, 0, 0, 0), "InvalidBytes");

    assert(saul_shrinker_start(NULL, machine, input("{}")) == NULL);
    expect_and_free(saul_shrinker_next(NULL), "InvalidShrinker");
    expect_and_free(saul_shrinker_best(NULL), "InvalidShrinker");
    saul_shrinker_report(NULL, false);
    saul_shrinker_free(NULL);

    SaulShrinker *shrinker = saul_shrinker_start(bundle, machine, input(
        "{\"init_args\":[1],\"init_result\":{\"status\":\"accepted\",\"state\":{\"value\":1}},"
        "\"steps\":[{\"action\":{\"name\":\"bump\",\"args\":[]},"
        "\"expected\":{\"status\":\"accepted\",\"state\":{\"value\":2}}}]}"));
    assert(shrinker);
    for (size_t attempt = 0;; ++attempt) {
        assert(attempt < 256);
        SaulBytes next = saul_shrinker_next(shrinker);
        if (!next.ptr) {
            assert(next.len == 0);
            saul_bytes_free(next);
            break;
        }
        saul_bytes_free(next);
        saul_shrinker_report(shrinker, false);
    }
    expect_and_free(saul_shrinker_best(shrinker), "\"name\":\"bump\"");
    saul_shrinker_free(shrinker);
    saul_bundle_free(bundle);

    SaulBytes empty = {0};
    SaulBundle *bad = saul_bundle_compile(input("malformed.saul"), input("law ???"), empty, empty);
    assert(bad);
    assert(saul_replay_start(bad, machine) == NULL);
    expect_and_free(saul_bundle_verify(bad), "\"ok\":false");
    expect_and_free(saul_machine_init(bad, machine, input("[]")), "UnverifiedBundle");
    saul_bundle_free(bad);
    expect_and_free(saul_bundle_verify(NULL), "InvalidBundle");
    saul_bytes_free(empty);
}

typedef struct {
    SaulBytes request;
    SaulBytes expected_reply;
} ReplayEffect;

typedef struct {
    size_t index;
    bool environment;
    SaulBytes action;
    const ReplayEffect *effects;
    size_t effect_count;
    SaulBytes observation;
    SaulBytes expected_verdict;
} ReplayStep;

typedef struct {
    SaulBytes machine;
    SaulBytes expected_coverage;
    SaulBytes init_args;
    SaulBytes init_observation;
    SaulBytes expected_init_verdict;
    const ReplayStep *steps;
    size_t step_count;
} ReplayFixture;

typedef bool (*ReplayCheck)(SaulBytes expected, SaulBytes actual);

static void check_and_free(ReplayCheck check, SaulBytes expected, SaulBytes actual) {
    assert(actual.ptr && check(expected, actual));
    saul_bytes_free(actual);
}

static void check_router_description(SaulBundle *bundle, SaulBytes machine) {
    SaulBytes description = saul_machine_describe(bundle, machine);
    assert(contains(description, "\"coverage_targets\":["));
    assert(contains(description, "\"reroutes_after_expiry\""));
    size_t world = read_schema_id(description, "\"world_type\":");
    size_t owned = read_schema_id(description, "{\"name\":\"first_owned\",\"type\":");
    size_t ttl = read_schema_id(description, "{\"name\":\"first_ttl\",\"type\":");
    size_t topic = read_schema_id(description, "{\"name\":\"route\",\"arguments\":[{\"name\":\"topic\",\"type\":");

    char expected[256];
    snprintf(expected, sizeof(expected), "\"id\":%zu,\"kind\":\"record\",\"name\":\"ProviderQuotaRouterWorld\","
        "\"parameters\":[],\"fields\":[{\"name\":\"first_owned\",\"type\":%zu}", world, owned);
    assert(contains(description, expected));
    snprintf(expected, sizeof(expected), "{\"id\":%zu,\"kind\":\"scalar\",\"name\":\"Bool\"}", owned);
    assert(contains(description, expected));
    snprintf(expected, sizeof(expected), "{\"id\":%zu,\"kind\":\"sum\",\"name\":\"Topic\"", topic);
    assert(contains(description, expected));
    snprintf(expected, sizeof(expected), "{\"id\":%zu,\"kind\":\"map\",\"key_type\":%zu,\"value_type\":", ttl, topic);
    size_t ttl_value = read_schema_id(description, expected);
    snprintf(expected, sizeof(expected), "{\"id\":%zu,\"kind\":\"scalar\",\"name\":\"Nat\","
        "\"bounds\":{\"lower\":0,\"upper\":7}}", ttl_value);
    assert(contains(description, expected));
    snprintf(expected, sizeof(expected), "{\"name\":\"route\",\"arguments\":[{\"name\":\"topic\",\"type\":%zu}]}", topic);
    assert(contains(description, expected));

    size_t account = read_schema_id(description, "\"effects\":[{\"name\":\"provider_query\","
        "\"parameters\":[{\"name\":\"account\",\"type\":");
    snprintf(expected, sizeof(expected), "{\"id\":%zu,\"kind\":\"sum\",\"name\":\"Account\"", account);
    assert(contains(description, expected));
    snprintf(expected, sizeof(expected), "\"effects\":[{\"name\":\"provider_query\","
        "\"parameters\":[{\"name\":\"account\",\"type\":%zu},{\"name\":\"topic\",\"type\":%zu}],"
        "\"result_type\":", account, topic);
    size_t result_type = read_schema_id(description, expected);
    snprintf(expected, sizeof(expected), "{\"id\":%zu,\"kind\":\"application\",\"declaration\":", result_type);
    size_t result_decl = read_schema_id(description, expected);
    snprintf(expected, sizeof(expected), "{\"id\":%zu,\"kind\":\"sum\",\"name\":\"Result\"", result_decl);
    assert(contains(description, expected));
    assert(contains(description, "\"prelude\":\"Option\""));
    assert(contains(description, "\"prelude\":\"Result\""));
    size_t nat = read_schema_id(description, "{\"name\":\"raw\",\"type\":");
    snprintf(expected, sizeof(expected), "{\"id\":%zu,\"kind\":\"application\",\"declaration\":%zu,"
        "\"type_arguments\":[%zu,", result_type, result_decl, nat);
    size_t symbol = read_schema_id(description, expected);
    snprintf(expected, sizeof(expected), "{\"id\":%zu,\"kind\":\"scalar\",\"name\":\"Symbol\"}", symbol);
    assert(!contains(description, "ProviderQuotaRouterWorld_provider_query_Effect"));
    expect_and_free(description, expected);
}

void saul_c_consumer_replay(SaulBytes laws, SaulBytes proof, const ReplayFixture *fixture, ReplayCheck check) {
    SaulBundle *bundle = saul_bundle_compile(input("ProviderQuotaRouter.laws.saul"), laws,
        input("ProviderQuotaRouter.proof.saul"), proof);
    assert(bundle);
    expect_and_free(saul_bundle_verify(bundle), "\"ok\":true");
    check_router_description(bundle, fixture->machine);
    SaulCoverage *coverage = saul_coverage_start(bundle, fixture->machine);
    assert(coverage);
    check_and_free(check, fixture->expected_coverage, saul_coverage_report(coverage));
    saul_coverage_free(coverage);
    SaulReplay *replay = saul_replay_start(bundle, fixture->machine);
    assert(replay);
    expect_and_free(saul_replay_begin_init(replay, fixture->init_args), "\"state_fields\":[\"primary\",\"reverse\"]");
    check_and_free(check, fixture->expected_init_verdict, saul_replay_finish_init(replay, fixture->init_observation));
    for (size_t i = 0; i < fixture->step_count; ++i) {
        const ReplayStep *step = &fixture->steps[i];
        assert(step->index == i + 1);
        if (step->environment) {
            assert(step->effect_count == 0);
            check_and_free(check, step->expected_verdict, saul_replay_apply_environment(replay, step->action));
            continue;
        }
        expect_and_free(saul_replay_begin_action(replay, step->action), "\"ok\":true");
        for (size_t call = 0; call < step->effect_count; ++call) {
            const ReplayEffect *effect = &step->effects[call];
            check_and_free(check, effect->expected_reply, saul_replay_call_effect(replay, effect->request));
        }
        check_and_free(check, step->expected_verdict, saul_replay_finish_action(replay, step->observation));
    }
    saul_replay_free(replay);
    saul_bundle_free(bundle);
}
