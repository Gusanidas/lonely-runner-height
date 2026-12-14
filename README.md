# Subexponential height for checking the integer Lonely Runner Conjecture

**AI-assisted work.** Claude (Anthropic) and Codex (OpenAI) contributed to the mathematics, Lean proofs and text under Alejandro Alvarez's direction. The work awaits independent mathematical review.

For large runner counts, it suffices to check a bounded set of integer speeds once all smaller counts are known. The logarithm of the speed cutoff is $O(N^{2/3}\log^{4/3}(2N))=o(N)$. The cutoff bounds **each primitive speed**. The number of sets to search can still be enormous, and the explicit starting count is far beyond reach.

Read the [five statements](Challenge.lean) independently of the [proofs](Solution.lean). The [verification record](VERIFICATION.md) distinguishes local checks from registry review.

## What the theorems say

One of $N$ runners is at rest. The other speeds form a set $V$ of $N-1$ distinct positive integers. A time on the unit circle is safe if every moving runner is at distance at least $1/N$ from the stationary runner. Write $\mathrm{LR}(N)$ for the existence of a safe time for every such set. A weak cover means that at every time some runner is at distance **at most** $1/N$. Equality cases can therefore be both safe and weak covers. A strict failure has no safe time.

For a nonempty set $S$ write $H(S)=\max(S)/\gcd(S)$ and put $\Phi(N)=N^{2/3}\log^{4/3}(2N)$. The Challenge specifies a positive rational constant $C$ and an integer $N_0\ge 2$ by finite formulas. The declarations are in the namespace `LonelyRunnerHeight`.

| Theorem | Conclusion |
| --- | --- |
| `weak_cover_bound` | Assume $N\ge N_0$ and $\mathrm{LR}(j)$ for every $2\le j<N$. Every weak cover has $\log H(V)\le C\Phi(N)$. |
| `majority` | For $N\ge N_0$, every weak cover has a subset $S$ of size greater than $(1/2+2^{-119})N$ with $\log H(S)\le\sqrt N$. This uses the gcd of $S$ itself and needs no smaller cases. |
| `descent` | For $N\ge 2N_0$, any strict failure gives a strict failure $U$ at some $N/2<M\le N$, retaining more than $N/2$ speeds from $V$ with $\log H(U)\le(C+1)\Phi(M)$. Auxiliary speeds are allowed. This also needs no smaller cases. |
| `finite_check` | For every target $N$, the integer conjecture through $N$ is equivalent to the cases below $N_0$ through that target together with the finite tests at all $N_0\le j\le N$. For $N<N_0$ there are no new tests. |
| `subexponential_cutoff` | For the very same test cutoff $B(j)$, $\log B(j)\le 72\lceil C\rceil\Phi(j)$ for $j\ge 2$, and $\log B(j)/j$ tends to zero. |

## The finite test

At count $j$, set $b=\lceil\log_2(2j)\rceil$ and take

$$
B(j)=2^{2\lceil C\rceil\lceil\sqrt[3]{j^2}\rceil\lceil\sqrt[3]{b^4}\rceil}.
$$

Consider every $(j-1)$-element subset of $\{1,\ldots,B(j)\}$ with gcd one. For each set, try the times $(jk+1)/(jv)$ for $v$ in the set and $0\le k<v$. A time passes if, for every speed $u$, the residue $r=u(jk+1)\bmod(jv)$ satisfies $v\le\min(r,jv-r)$. The test succeeds if every set has a passing time. It uses only finite integer arithmetic. The [endpoint proof](Height/Assembly/Endpoints.lean) also covers an isolated safe time.

For the converse in `finite_check`, take a first failure and divide by its gcd. All smaller cases hold, and the failure is a weak cover. The height bound puts the normalized set inside the finite test, a contradiction. The [precise deduction](Height/Final.lean) separates the above-onset test from the classical small-count reduction.

## Proof guide

1. [The three-speed argument](ThreeSpeedTheorem.lean) and [growth theorem](Height/Task1/Main.lean) bound the cost of adjoining speeds to a low-height majority. The formal growth theorem uses rational margins, including the specific margin needed here.
2. [Fourier comparison](Height/Task2), a [Boolean sandwich](Height/Task4/Main.lean), [rank and recovery](Height/Task3), and [exceptional relations](Height/Task6) enter the [bounded-dimensional model](Height/Task7).
3. [Strip bounds](Height/Task5) and [finite translations](Height/Task8) support denominator removal in [Tasks 9](Height/Task9), [10](Height/Task10), [11](Height/Task11) and [12](Height/Task12). The final measure estimate uses [Uyar's theorem](Height/Task4/Uyar.lean), built here from source.
4. [Explicit constants](Height/Assembly), [descent](Height/Assembly/Descent.lean) and [final assembly](Height/Final.lean) give the results. [Solution](Solution.lean) also identifies the finite test directly with its modular formula and proves the logarithmic rate for that cutoff.

## Scope and sources

The research draft treats real velocities and combines the dyadic cutoff with an earlier bound of [Malikiosis, Santos and Schymura](https://doi.org/10.1017/fms.2025.10107). The five declarations cover integer speeds and retain the cases below the onset. The separate theorem `Height.integer_check_of_classical` takes the classical implication as a hypothesis and is outside the compared declarations. Neither that implication nor the real-velocity extension is claimed here. The Lonely Runner Conjecture remains open.

The [provenance record](PROVENANCE.md) describes the alternative Boolean proof, the source ports and licenses. The [metadata](formalization.yaml) identifies the mathematical sources, AI assistance and scope. The permitted Lean axioms are propositional extensionality, classical choice and quotient soundness.

## Reproduce

Use the pinned Lean toolchain through Elan, Python 3.10 or newer and Git. Start at the repository root.

```sh
python3 -B scripts/check-sources.py
lake exe cache get
lake build
python3 -B scripts/check-build.py
bash scripts/verify-comparator.sh --use-existing-cache
```

The last command uses Bubblewrap on Linux. On macOS, run it only for trusted source and add `--no-sandbox`. A local unsandboxed run gives evidence about this checkout. Palomar runs its own separate checks. The five `sorry` placeholders belong only to the Challenge. The proof module never imports it.

Original material is licensed under [MIT](LICENSE). The [Uyar port](LonelyRunner/LICENSE) retains its MIT license and the [CSLib and CSLib Frontier port](Height/Task4/Vendor/LICENSE) retains Apache 2.0.
