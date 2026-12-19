# Erdős Problem 1131: the sum of squared L² norms of the Lagrange basis on [-1, 1]

This Lean 4 project concerns [Erdős Problem 1131](https://www.erdosproblems.com/1131), as cataloged by Thomas F. Bloom. For distinct nodes `x₁, …, xₙ` in `[-1, 1]`, let `l₁, …, lₙ` be their Lagrange basis polynomials and let `I = ∫_{-1}^{1} ∑_k l_k(x)² dx`. Erdős asked for the least value of `I`. He also asked whether `min I = 2 − (1 + o(1))/n`. This project formalizes the sharp first-order asymptotic in Lean:

```
min I = 2 − c*/n + o(1/n),     c* = Γ(1/4)⁴ / (16π²) = 1.0942198076…
```

This determines `min I` to first order in `1/n`, and since `c* ≠ 1` it answers the second question in the negative. The Lean statements concern the asymptotic minimum, not its exact value for each fixed `n`, which Howe, Huffman, Kohlmeyer and Kruer determine, and they do not assert that the infimum is attained.

The upper-bound proof uses `±1` together with the zeros of `P_{n−2}^{(5/4, 5/4)}`, the Gauss–Lobatto nodes for the weight `(1 − x²)^{1/4}`. The lower bound holds with a uniform `o(1/n)` error over node sets. An unsigned manuscript attributed to Liam Price and a manuscript by Kaiwen Jin proved the asymptotic on paper before this project, and seanm27lol had proved the negative answer to the second question in Lean. Literature and scope gives this history and compares the proofs.

`Challenge.lean` uses only Mathlib imports and states five theorems. They give the limit, its matching upper and lower bounds, the negative answer to the second question, and a supporting explicit lower bound for every node set. `Solution.lean` proves all five, and Comparator checks them against `Challenge.lean`.

Plasma AI developed the paper proofs in `blueprint/` and wrote the Lean formalization with AI agents. Plasma AI has reviewed the proof internally. The [blueprint](blueprint/proof.md) summarizes the argument in prose, following the Lean development module by module. `formalization.yaml` records the models and tools used in each phase.

The complete paper proofs are in `blueprint/upper_bound.md` and `blueprint/lower_bound.md`.

This formalization has been [registered in Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000011).

## The argument

**Fejér's identity.** For a node set with `n > 0` and node polynomial `w`, put `E_k = w''(x_k)/w'(x_k)`. Hermite interpolation gives `∑_k (1 − E_k(x − x_k)) l_k(x)² = 1`, and integrating gives the exact formula `2 − I = ∑_k E_k ∫_{-1}^{1} (x_k − x) l_k(x)² dx`. Jin (§6.2) cites Brutman and Toledano's Theorem 2.1, Eq. (7), for the cardinal-square identity before integration.

**Upper bound.** For fixed `1/2 < a < 2`, take the nodes `±1` and the zeros of `P_{n−2}^{(a,a)}`. At the interior nodes the Jacobi differential equation gives `E_k` in closed form, and orthogonality removes the singular part of the integrals. Estimates from the Liouville normal form of the Jacobi equation, valid up to the endpoints and derived without Szegő's asymptotic theorems, turn the sum into a Riemann sum with `o(1/n)` total error. An explicit Hilbert transform of `(1 − x²)^γ` and beta integrals evaluate the limit:

```
I = 2 − c(a)/n + o(1/n),     c(a) = 2 Γ(5/2 − a) Γ(a) / (Γ(a − 1/2) Γ(2 − a)).
```

Log-concavity of `Γ(z + 1/2)/Γ(z)` shows that `c` has a unique maximum at `a = 5/4`, where `c(5/4) = c*`, and that `c* > c(1) = 1`. With `m = n − 2` and `D_m` the defect `2 − I` at those nodes, Lean proves that `m · D_m` converges for `1 < a < 3/2` (`tendsto_mul_jacobiDefect`) and that its limit is `c(a)` (`lambdaK_two_sub_eq_jacobiConstant`). It proves the displayed `n`-normalized limit at `a = 5/4` (`tendsto_mul_jacobiDefect_five_fourths`). The blueprint proves the displayed asymptotic for the full range `1/2 < a < 2`.

**Lower bound.** For an arbitrary node set with `n ≥ 1`, reproduction identities for Chebyshev and sine kernels give the explicit bound `I ≥ 2 − 807/n`, and they bound the interpolation residuals. Along a sequence of node sets, the node polynomials converge in a Hardy space of the disk, and the residual bound forces a relation between the limiting oscillation phase of the nodes and the limit function. A comparison with the Legendre reproducing kernel and the top Legendre coefficients of the `l_k` bounds `limsup n(2 − I)` by an energy expression. An arithmetic–geometric mean inequality in a positive kernel bounds that energy by the `H^{1/2}` energy of `(1 − x²)^{1/4}`, which equals `c*`.

Two steps are the most delicate: the endpoint estimates in the upper bound, and the limiting energy comparison in the lower bound, where the limit function can be rough and can vanish near the endpoints.

## Literature and scope

**Classical results.** [Fejér](https://www.numdam.org/item/ASNSP_1932_2_1_3_263_0/) showed in 1932 that `±1` and the zeros of the derivative of a Legendre polynomial minimize the maximum of `∑_k l_k(x)²` on `[-1, 1]`. Erdős conjectured that these nodes also minimize `I`. [Szabados](https://link.springer.com/article/10.1007/BF02020451) disproved this for every `n > 3` in 1966.

In 1994 [Erdős, Szabados, Varma and Vértesi](https://real-j.mtak.hu/5471/1/StudScientMath_29.pdf) proved `min I ≥ 2 − O((log n)²/n)`. Integrating their equation (5) gives `min I ≤ 2 − 2/(2n − 1)` from Fejér's nodes. They conjectured the first-order coefficient `1`.

[Brutman and Toledano's 1997 abstract](https://doi.org/10.1016/S0898-1221(97)00232-0) reports high-precision numerical optimization of the minimum for `n = 3, …, 100` and Richardson extrapolation of the first two asymptotic terms, giving a numerical disproof of the 1994 conjecture. Jin's October manuscript (§1), described below, attributes the prediction `1.094219…` for the leading coefficient of `2 − min I` to Eq. (28) and Tables 1–2. It cites Eqs. (33), (35)–(36) for the separate Average node set, its similar leading digits and its conjectured asymptotic optimality.

**Work from 2026.**

- In January, Rafik Zeraoulia claimed `min I ≥ 2 − O(1/n)` for large `n` in a [preprint](https://www.preprints.org/manuscript/202601.0875). The manuscript gives a conditional first-order analysis based on endpoint universality.
- On 26 April, Liam Price [posted in Bloom's forum](https://www.erdosproblems.com/forum/thread/1131#post-5917) that GPT-5.5 Pro claims a disproof, and linked the live Overleaf project *Perturbed Lobatto nodes*. The version compiled in October claims `min I ≤ 2 − (1 + ε)/n` for some `ε > 0` and all large `n`, which would answer the second question in the negative.
- On 23 July, seanm27lol published a [Lean proof](https://github.com/seanm27lol/erdos-1131-lean/blob/31574acf09ae50430c08da92288800fe7d26c7fd/Erdos1131/Main.lean) that `n(2 − min I) ≥ 106/105` for `n ≥ 24781`, which answers the second question in the negative. [Formal Conjectures PR #4585](https://github.com/google-deepmind/formal-conjectures/pull/4585) proposes statements of both parts and links to the Lean proof.
- In August, Patrick White published an [exact certificate](https://raw.githubusercontent.com/pw/erdosproblemaday-verification/fc14c82ce5ab736fefe3cb6c79bebc54cde77e1c/1131/n4-exact/README.md) for the global minimum at `n = 4`. On 14 August, mzn [posted certified brackets](https://erdosproblems.com/forum/thread/1131#post-8444) for the minimum at `n = 2, …, 5`.
- On 7 September, savcab [ported](https://jig.so/p/345?s=3) seanm27lol's Chebyshev refutation to Jig, a public board for work on open problems with Lean-checked submissions.
- The unsigned manuscript [*Sharp asymptotics for quadratic Lagrange interpolation*](https://github.com/Leeham06972452/1131-sharp-asymptotic/blob/36c0067b522ef5cc7b923d06b393509c7f3f8722/main.pdf), attributed to Liam Price, was committed on 23 October. The date of first public access is unknown. Theorem 1.1 gives the sharp limit with the same nodes as this project. The nodes had appeared as candidates in [January](https://github.com/neelsomani/gpt-erdos/blob/52b81dc2c3a8e9173af50499c7b907ebd7b3fb7a/data/solutions/1131/candidate_solution.md#L79-L99) and [July](https://github.com/AlperTheKing/ErdosProblems/blob/6ae1ea408658a6974a256f0cda45e1847a1d11b4/problems_external/erdos_1131/APPROACH_REGISTRY.md#L15-L45). Proposition 2.2 gives `c(a)` for `1 < a < 3/2` and shows that `a = 5/4` maximizes it on that interval.
- On 24 October, Kaiwen Jin posted a proof of the sharp asymptotic, [*Sharp first-order asymptotics for the squared Lagrange interpolation integral*](https://github.com/yuiyuiui/awards/blob/f76795e4767c71cedad883129ba82ab788a2f154/papers/JSP-000938-sharp-asymptotics-v1.pdf), in a [dated submission](https://github.com/TheJustinSunPrize/awards/pull/5133) to the Justin Sun Prize. Jin's coefficient `Γ(1/4)²/(8Γ(3/4)²)` equals `c*` by the reflection formula. Jin's upper bound uses the interior zeros of `P_n^{(−3/4, −3/4)}`. Proposition 6.1 gives the same formula `c(a)` at the interior zeros of `P_n^{(α,α)}` with `a = α + 2` and `1 < a ≤ 3/2`.
- In November, Howe, Huffman, Kohlmeyer and Kruer gave an exact algebraic construction of the minimum for each positive `n` in a [preprint](https://hexagonmath.org/2611.00757v1) and proved it in [Lean](https://github.com/Ghuffy1/erdos-1131-exact-minimum/tree/c92a579e22deadb32960c97fe11779e3d9df3251).

Both October manuscripts give proofs of the sharp first-order asymptotic and predate this project. Our upper bound uses the same Jacobi–Lobatto nodes as the manuscript attributed to Price, and Jin's uses interior Jacobi nodes. Our lower bound shares the structure of Jin's §§2–5, including reproducing kernels, a Hardy-space limit, the phase law, the top Legendre modes and the fractional energy comparison. The finite-size estimates and the proof of the phase law differ from Jin's. Price's lower bound also uses a Hardy-space limit and a phase law. In the final comparison, our blueprint uses an arithmetic–geometric mean inequality, where the October manuscripts use exact identities with nonnegative remainders.

When accessed on 25 November 2026, [Bloom's problem page](https://www.erdosproblems.com/1131), last edited on 23 January 2026, recorded no result beyond the 1994 bounds.

To our knowledge, this is the first Lean proof of the sharp limit and of either matching sharp bound. The "to our knowledge" novelty claim reflects a targeted search on November 25, 2026 of GitHub, Formal Conjectures, the Justin Sun Prize submissions, Jig and Lean Pool.

As a supporting estimate, Lean proves `I ≥ 2 − 807/n` for every admissible node set with `n ≥ 1`. Jin's Eq. (2.1) gives a stronger explicit bound for `n ≥ 2`, namely `I ≥ 2 − (49 + 8π)/(2n) + 1/[n(2n − 1)]`.

On paper, `blueprint/upper_bound.md` extends the Jacobi–Lobatto limit with coefficient `c(a)` to the full range `1/2 < a < 2`. It also gives an `O(n^{−1−1/11})` error for the constructed node sets at `a = 5/4`. These extensions are not formalized.

## Publication layout

`Challenge.lean` states the results using only Mathlib imports. Its five `sorry` proofs are deliberate: this file contains the statements to audit.

- `nodeSets n` is the set of injective maps `Fin n → ℝ` with values in `[-1, 1]`.
- `lagrangeIntegral x` is `∫_{-1}^{1} ∑_k l_k(t)² dt`, with `l_k` Mathlib's `Lagrange.basis Finset.univ x k`. Up to parentheses, this is the expression of `functional` in seanm27lol's Lean proof and of the statement proposed in Formal Conjectures PR #4585.
- `minI n` is the infimum of `lagrangeIntegral` over `nodeSets n`. It is a true infimum, since the set of values is nonempty and bounded below by `0`, and `minI 0 = 0`, `minI 1 = 2`. The module docstring records every modeling choice.

The five theorems are:

- `erdos_1131`, `n(2 − minI n) → Γ(1/4)⁴/(16π²)`;
- `minI_upper_bound`, for every `ε > 0`, eventually `minI n ≤ 2 − (c* − ε)/n`;
- `minI_lower_bound`, for every `ε > 0`, eventually `2 − (c* + ε)/n ≤ minI n`;
- `not_tendsto_one`, `n(2 − minI n)` does not tend to `1`, the negative answer to the second question;
- `lagrangeIntegral_explicit_lower_bound`, for `n ≥ 1` and every `x ∈ nodeSets n`, `2 − 807/n ≤ lagrangeIntegral x`.

The two bounds together are equivalent to `erdos_1131`.

`Solution.lean` imports the proof development and supplies the same five theorems. `comparator.json` selects their names and the allowed axioms for [Comparator](https://github.com/leanprover/comparator).

The proof development lives under `Erdos1131/`, grouped into subfolders by part of the proof:

- `Statement.lean` repeats the definitions of `Challenge.lean`.
- `Basic.lean` proves that `minI n` is a genuine infimum, that `minI 0 = 0` and `minI 1 = 2`, and that the nodes `±1` give `I = 4/3`.
- `HermiteFejer.lean` proves the integrated Fejér identity `2 − I = ∑ E_k m_k` for `n > 0`.
- `Constant.lean` defines `c(a)` and proves `c(5/4) = Γ(1/4)⁴/(16π²)`, `c(1) = 1`, that `a = 5/4` is the unique maximizer on `(1/2, 2)`, and `c* > 1`, so `not_tendsto_one` follows from `erdos_1131`.
- `Jacobi/` defines the symmetric Jacobi polynomials `P_m^{(a,a)}` and proves their parity, leading terms, differential equation, Rodrigues' formula, orthogonality and norms, their `m` simple roots in `(−1, 1)`, and Gauss–Lobatto exactness with positive weights.
- `Upper/` proves the upper bound. `Nodes` gives the Jacobi–Lobatto node set and the exact formula for `2 − I`, `JacobiBounds` and `Liouville` the size bounds and the Liouville normal form of the Jacobi equation, `Kernel` the divided-difference kernel at the nodes, and `HilbertTransform` a finite Hilbert transform and its evaluation, which identifies the limit as `c(a)`. `Limit` proves `tendsto_mul_jacobiDefect` for `1 < a < 3/2`, evaluates the `n`-normalized limit at `a = 5/4` in `tendsto_mul_jacobiDefect_five_fourths`, and proves `minI_upper_bound'`.
- `LowerBound/` proves the explicit bound `n(2 − I) ≤ 807` for every node set, so `I ≥ 2 − 807/n` and `minI n ≥ 2 − 807/n` for `n ≥ 1`, from the reproduction identities, a kernel bound, power sums of the node angles and endpoint counts.
- `Lower/` proves the sharp lower bound, following `blueprint/lower_bound.md` §§4–13: Hardy-space facts on the disk (`Hardy`, `HardyJensen`), the finite node-set data (`NodeData`), the limit envelope and the functional it bounds (`Envelope`), compactness (`Extraction`), the phase law (`PhaseLaw`), the reciprocal envelope (`Outer`), Legendre and Christoffel asymptotics (`Legendre`), the sine deficit (`SineDeficit`), the top Legendre modes (`TopModes`), smoothing and the positive-kernel bound (`Smoothing`), and the removal of the endpoint cutoff with the evaluation of the constant (`Cutoff` and its helpers `CutoffProfile`, `CutoffProfiles`, `CutoffPower`, `CutoffSeminorm`, `CutoffExterior`, `CutoffQuarterEnergy`). `Assembly` proves uniformity over node sets and `minI_lower_bound'`.
- `Assembly.lean` combines the two bounds into the limit. `FinalAssembly.lean` assembles the proofs of the five Challenge theorems, including the supporting estimate from `LowerBound/ExplicitBound.lean`. `Solution.lean` restates the five results.

`blueprint/` holds the complete paper proofs of the two bounds, `upper_bound.md` and `lower_bound.md`. `blueprint/proof.md` summarizes the argument in prose and names the modules that prove each part. It also records where the Lean proof departs from the paper, the representation choices of the Lean development, and its module order. The Lean development is the proof of record.

Every Lean file uses the module system: it begins with `module`, imports with `public import`, and exposes its definitions with `@[expose] public section`. The exceptions to the imports are six modules, `Lower/CutoffProfiles`, `Lower/CutoffQuarterEnergy`, `Lower/Legendre`, `Lower/Smoothing`, `Upper/JacobiBounds` and `Upper/Liouville`, which also import Mathlib modules privately with a plain `import`. `Lower/Smoothing` also imports `Upper/HilbertTransform` privately, and it imports Mathlib's Chebyshev orthogonality module with `import all`, to unfold that module's definition `measureT`, whose body the module does not expose. No file imports all of Mathlib. The sources use no `native_decide`, `implemented_by`, `extern`, custom axioms, `unsafe` or `opaque` declarations, or options that bypass the kernel. The only instances the project declares are two `IsFiniteMeasure` instances, and it declares one tactic macro.

`formalization.yaml` records the mathematical sources, authorship, AI use, source fidelity, and review status for a registry submission.

`scripts/StatementCheck.lean` restates the five theorems of `Challenge.lean` against fresh copies of its three definitions and proves them from the theorems of `Solution.lean`. It checks by `rfl` that the copied `minI` agrees with the development's `minI`. `scripts/` also holds the checks of the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate), unchanged: `check-lean-sources.py` checks the module headers and the 10,000-line limit, `validate-formalization.rb` checks `formalization.yaml`, and `verify-comparator.sh` runs the toolchain's `lake comparator` with its bundled NanoDa and con-ron kernels (it needs Linux and `bwrap`). Palomar registers only NanoDa with `lake comparator` and replays con-ron afterwards as a separate, advisory check.

The Lean and Mathlib versions are fixed by `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The full build includes `Challenge` and therefore reports its five intentional `sorry` warnings. The proofs in `Solution` can also be built directly with `lake build Solution`. Lake runs one `lean` process per worker thread, so cap the thread count to fit the available memory, for example with `LEAN_NUM_THREADS=2 lake build`.

## Citation

```bibtex
@misc{PlasmaAI:erdos-1131,
  author = {{Plasma AI}},
  title = {{Erdős Problem 1131: the sum of squared L² norms of the Lagrange basis on [-1, 1]}},
  howpublished = {\url{https://github.com/plasma-ai/erdos-1131}},
  year = {2026}
}
```
