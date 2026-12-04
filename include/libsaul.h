#ifndef LIBSAUL_H
#define LIBSAUL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct SaulBundle SaulBundle;
typedef struct SaulShrinker SaulShrinker;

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
SaulBytes saul_machine_init(SaulBundle* bundle, SaulBytes machine, SaulBytes args_json);
SaulBytes saul_machine_step(SaulBundle* bundle, SaulBytes machine, SaulBytes state_json, SaulBytes action_json);
SaulBytes saul_machine_generate_traces(
    SaulBundle* bundle, SaulBytes machine,
    uint64_t seed, uint32_t count, uint32_t max_steps
);

SaulShrinker* saul_shrinker_start(SaulBundle* bundle, SaulBytes machine, SaulBytes failing_trace_json);
/* A null pointer and zero length indicate convergence. Report each candidate before requesting another. */
SaulBytes saul_shrinker_next(SaulShrinker* shrinker);
void saul_shrinker_report(SaulShrinker* shrinker, bool still_failing);
SaulBytes saul_shrinker_best(SaulShrinker* shrinker);
void saul_shrinker_free(SaulShrinker* shrinker);

void saul_bytes_free(SaulBytes bytes);
void saul_bundle_free(SaulBundle* bundle);

#ifdef __cplusplus
}
#endif
#endif
