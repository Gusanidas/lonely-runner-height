# Source and release record

Alejandro Alvarez directed the mathematical work, the formalization and this release with AI assistance from Claude and Codex. Attribution of each step to a particular system is unavailable. The agent reviews of the research development used software from the same proof ecosystem. A human specialist has yet to review the result independently.

## Research source

The mathematical source is the December 2026 draft *Subexponential height for checking the Lonely Runner Conjecture*. Its accompanying Lean review archive, `height-lean-review.zip`, has SHA-256

```text
622fff0c0781f60da2ac19db85668fa33b98e8173cb53cf356359912b1f55670
```

The review archive records a Lean kernel replay over the pinned Mathlib environment of 352 proof modules. This package uses that list and the corresponding archived source, including the ports of the two outside proof libraries. It adds independent statements in [Challenge.lean](Challenge.lean) and their proofs in [Solution.lean](Solution.lean). The latter relates the Boolean test to its modular formulation and shows the little-o estimate for the same dyadic bound.

| Source in the review archive | Location here |
|---|---|
| Height project and Boolean proof | [Height](Height) including [the Boolean sources](Height/Task4/Vendor) |
| Nine three-speed and prime-row modules | Root modules ending in [PrimeRow.lean](PrimeRow.lean) |
| Three finite-plane modules | [StructuredSubset](StructuredSubset) |
| Uyar port in the isolated integration project | [LonelyRunner](LonelyRunner) |

The standalone package follows Lean's module visibility rules. It uses public imports and exposed declarations where required. Several private helpers referenced by exposed definitions or public theorems became public. Prime certificate rows have distinct names for each band. Three additional Mathlib imports bring in the finite-set counting lemma, the ring tactic and the natural floor lemma. A private import of the full rows module allows a proof to unfold the two endpoints. References to isolated build directories inside research comments describe the original development. Build all modules from the root of this package.

The [port comparison](reports/port.txt) checks all archived checksums. It reverses the enumerated source changes and compares the results byte for byte. Reviewers with the original archive can repeat it with `python3 scripts/check-port.py /path/to/height-lean-review.zip`. All build and proof checks are independent of that archive.

## Mathematical dependencies and differences

- The integer height and descent results follow Theorem 1.1. The majority proposition uses the final bound $\log H(S)\le\sqrt{N}$ and the growth argument uses a rational margin. The manuscript discusses a sharper intermediate majority bound.
- [Ali Uyar's measure theorem](https://aliuyar.dev/math/lonely-runner-universal-gap/) enters the majority proof by dilation. The proof of the measure theorem itself is in the dependency tree. No conjectural input or axiom representing the theorem is introduced.
- The manuscript uses Braverman for Boolean approximation. The checked proof uses a [Bazzi–Razborov sandwich](Height/Task4/Vendor/CslibFrontier/Computability/Circuit/Boolean/Unbounded/BazziRazborovDNF.lean) from Samuel Schlesinger's development. The [degree budget](Height/Task4/Budget.lean) and [averaging argument](Height/Task4/Average.lean) connect it to the application.
- The design-matrix argument includes the needed rank estimate. Dvir, Saraf and Wigderson provide background. The reductions by Tao and by Malikiosis, Santos and Schymura provide earlier finite-checking results. See [formalization.yaml](formalization.yaml) for bibliographic details.
- The finite checking statement keeps the below-onset cases on its right-hand side. The comparator does not cover the real-velocity argument or the manuscript's minimum with a classical cutoff.

## Source ports and licenses

The project's own material is under [MIT](LICENSE), with the following separately licensed components. The direct Lake dependency is Mathlib 4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Lean 4.36.0 is pinned by [lean-toolchain](lean-toolchain).

- The [Uyar sources](https://github.com/aliuyar1234/verified-math-bounds/tree/446dcfe64dc98fa6cf2015844a116bbc12b0162e/161-lonely-runner-gap/lean) retain [Ali Uyar's MIT license](LonelyRunner/LICENSE). The package contains the 113 modules used by the measure proof. The [4.36 compatibility patch](integration/Task4/uyar.patch) preceded the module and visibility changes recorded here.
- The 84 modules from [CSLib Frontier](https://github.com/cslib-community/cslib-frontier/tree/f61f1457a08e0ae33d76abe94d6bc226e7f20bd6) and [CSLib](https://github.com/leanprover/cslib/tree/25276c4f91decbefca686493af028a1319b293a0) retain [Apache 2.0](Height/Task4/Vendor/LICENSE) and their author notices. The [extraction script](integration/Task4/frontier.py) prefixes import paths, drops an unused linter and selects the needed part of the sandwiching module. The [compatibility patch](integration/Task4/frontier.patch) adapts Finset and List calls. These files document the research port. The Lean build uses the included sources.
- The packaging checks and workflow follow the author's [earlier classification package](https://github.com/Gusanidas/lonely-runner-classification/tree/05bdb432f9f07084948ce632e833b5ee309d1049), also under MIT. The classification theorem plays no role in this proof.
