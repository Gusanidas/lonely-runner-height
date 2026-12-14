# Verification record

## Standalone Lean build on 14 December 2026

The local build used Apple Silicon, Lean 4.36.0 and the pinned Mathlib cache. The project proofs, including the Uyar and Boolean ports, were compiled from source. See the [build and declaration report](reports/build.txt) and [reproduction commands](README.md#reproduce).

| Check | Result |
|---|---|
| Source scan | 354 Lean files. Challenge imports only Mathlib and contains the five statement placeholders. No other source contains a proof placeholder, a new axiom declaration or a use of native_decide. |
| Lake | Both entry points built. The build reported the five expected Challenge placeholders and ten linter warnings about unused variables or tactics in the research and ported sources. |
| Statement comparison | All five theorem types and all 45 named definitions and abbreviations agree through the separate Challenge and Solution environments. |
| Transitive axioms | Each proof depends only on propext, Classical.choice and Quot.sound. |

The local comparison checks the declaration kind and universe parameters, expression printouts and hashes for types, and the corresponding data for definition bodies. It reads compiled modules. The separate Comparator workflow checks the exported proofs.

## Relationship to the review archive

The [source comparison](reports/port.txt) checked every entry in the research archive's checksum manifest. All 352 modules in the recorded Lean replay are present. Of those, 166 match byte for byte. Reversing the documented port operations reproduces the other 186 exactly. See [provenance](PROVENANCE.md). The new Challenge and Solution files were checked in this standalone project.

The earlier research replay used Lean's kernel over Mathlib and omitted unsafe or partial implementation declarations. That evidence concerns the research archive. It does not independently certify the module port or the new declarations.

## Independent checks

The [local script](scripts/verify-comparator.sh) invokes Comparator with the toolchain's NanoDa and con-ron. On macOS the script requires the unsandboxed option, which means the caller must trust the source. The [mechanical preflight](.github/workflows/palomar-preflight.yml) requests Palomar's own sandboxed pipeline on the exact commit. A preflight result applies only to the commit checked. No registry endorsement or human peer review is claimed.
