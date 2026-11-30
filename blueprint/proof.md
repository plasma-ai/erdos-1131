# Blueprint: the sharp asymptotic for the sum of squared L² norms of the Lagrange basis

This document summarizes in prose the argument for the five theorems that
Comparator checks, following the Lean development under `Erdos1131/` module
by module. Each section names the modules that prove it and says where the
Lean proof departs from the paper; the Lean development is the proof of
record. The complete paper proofs of §§4–5 and §6 are in
[`upper_bound.md`](upper_bound.md) and [`lower_bound.md`](lower_bound.md).
The upper-bound proof derives the needed asymptotics from the Liouville
normal form, without Szegő's asymptotic theorems. `Solution.lean` proves the
five theorems of `Challenge.lean` with no `sorry` and only the axioms
`propext`, `Classical.choice` and `Quot.sound`. §8 records the
representation choices of the Lean development and its module order.

Plasma AI developed the two proofs and wrote the Lean formalization with AI
agents. The proofs grew out of a numerical study and a heuristic variational
argument. `formalization.yaml` records the models and tools used in each
phase.

Two October 2026 manuscripts prove the sharp limit. The unsigned
[manuscript attributed to Liam Price](https://github.com/Leeham06972452/1131-sharp-asymptotic/blob/36c0067b522ef5cc7b923d06b393509c7f3f8722/main.pdf)
(Theorem 1.1 and Proposition 2.2) was committed on 23 October and uses the
same Jacobi–Lobatto nodes as §4. Kaiwen Jin posted a
[proof](https://github.com/yuiyuiui/awards/blob/f76795e4767c71cedad883129ba82ab788a2f154/papers/JSP-000938-sharp-asymptotics-v1.pdf)
(Theorem 1.1 and §§2–5) on 24 October and uses interior Jacobi nodes. The
lower bound in §6 shares the structure of Jin's §§2–5, and Price's lower
bound also uses a Hardy-space limit and a phase law. The finite-size
estimates and phase-law proof here differ from Jin's. Both October
manuscripts end the comparison with identities having nonnegative
remainders. The comparison in §6.5 uses an arithmetic–geometric mean
inequality. Jin's Eq. (2.1) gives a stronger explicit bound than §6.1 for
`n ≥ 2`.

**Theorem.** For distinct nodes `x₁, …, xₙ` in `[-1, 1]` with Lagrange basis
polynomials `l_k`, let `I = ∫_{-1}^{1} ∑_k l_k(x)² dx`. Then

    min I = 2 − c*/n + o(1/n),     c* = Γ(1/4)⁴ / (16π²) = 1.0942198076…

The proof of the upper bound uses the nodes `±1` together with the zeros of
the Jacobi polynomial `P_{n−2}^{(5/4, 5/4)}`, the Gauss–Lobatto nodes for the
weight `(1 − x²)^{1/4}`. Their integral agrees with the minimum to first order.
Since `c* ≠ 1`, `min I = 2 − (1 + o(1))/n` is false.

In July 2026, seanm27lol ruled out coefficient `1` in
[Lean](https://github.com/seanm27lol/erdos-1131-lean/blob/31574acf09ae50430c08da92288800fe7d26c7fd/Erdos1131/Main.lean#L27-L64)
by proving `n(2 − min I) ≥ 106/105` for `n ≥ 24781`.

---

## 0. Conventions

Write `u(x) = 1 − x²`. For a node set `T` with node polynomial
`w(x) = ∏_{t ∈ T} (x − t)`, the Lagrange basis polynomial of `t` is
`l_t(x) = w(x) / (w'(t)(x − t))`. `P_m^{(a,a)}` is the symmetric Jacobi
polynomial of degree `m`, normalized by
`P_m^{(a,a)}(1) = Γ(m + a + 1) / (Γ(a + 1) Γ(m + 1))`. Angles are written
`x = cos θ`. `M_γ = ∫_{-1}^{1} u(x)^γ dx = B(1/2, γ + 1)` for `γ > −1`.
Constants written `C_a` depend only on `a`. "PV" denotes a Cauchy principal
value.

---

## 1. The statement and elementary facts

`Erdos1131/Statement.lean`, `Erdos1131/Basic.lean`.

- **Definitions.** `nodeSets n`, `lagrangeIntegral` and `minI` repeat
  `Challenge.lean`. `Lagrange.basis Finset.univ x k` is the product
  `∏_{i ≠ k} (X − xᵢ)/(x_k − xᵢ)`.
- **Small cases.** `minI 0 = 0` (empty sum) and `minI 1 = 2` (`l₁ = 1`)
  are `minI_zero` and `minI_one`. `lagrangeIntegral_neg_one_one` proves that
  `I = 4/3` at the nodes `±1`, so `n(2 − I) = 4/3` there. This matches the
  value of about `1.333` for `n(2 − min I)` at `n = 2` in the certified
  brackets for `n = 2, …, 5` that mzn posted on 14 August 2026. This confirms
  the normalization of `I`. Patrick White also gave an exact global
  certificate at `n = 4`. [mzn's forum post](https://erdosproblems.com/forum/thread/1131#post-8444),
  [four-node certificate](https://raw.githubusercontent.com/pw/erdosproblemaday-verification/fc14c82ce5ab736fefe3cb6c79bebc54cde77e1c/1131/n4-exact/README.md).
- **Finiteness and bounds.** `I` is the integral of a polynomial over a
  compact interval. It is nonnegative, so `minI n` is a true infimum.
  Erdős, Szabados, Varma and Vértesi proved `min I ≥ 2 − O((log n)²/n)`,
  and integrating their equation (5) at Fejér's nodes (the nodes of §4 at
  `a = 1`) gives `min I ≤ 2 − 2/(2n − 1)`; neither bound is needed.
- **Attainment.** For fixed `n ≥ 1` the infimum is attained. If two nodes
  collide along a sequence of node sets, some `l_k` has a leading
  coefficient `1/∏_{i≠k}(x_k − xᵢ)` tending to infinity, while the other gaps
  stay bounded by `2`. The leading coefficient is a bounded linear functional
  on the finite-dimensional space of polynomials of degree at most `n − 1`
  with the `L²(dx)` norm, so `I → ∞`. Compactness of the ordered node simplex
  gives a minimizer. The compared theorems do not use attainment, and it is
  not proved in Lean.

---

## 2. Fejér's identity

`Erdos1131/HermiteFejer.lean`.

Assume `n > 0`. For `t ∈ T` put `E(t) = w''(t)/w'(t)` and `v(t) = w'(t)^{−2}`. From
`w(x) = (x − t) w'(t) l_t(x)` one gets `2 l_t'(t) = E(t)`. The polynomial
`∑_t (1 − E(t)(x − t)) l_t(x)² − 1` has degree at most `2n − 1` and vanishes
with its derivative at every node, so

    ∑_{t ∈ T} (1 − E(t)(x − t)) l_t(x)² = 1.

Jin cites Brutman and Toledano's Theorem 2.1, Eq. (7), for this identity.
[Jin, §6.2](https://github.com/yuiyuiui/awards/blob/f76795e4767c71cedad883129ba82ab788a2f154/papers/JSP-000938-sharp-asymptotics-v1.pdf).

Integrating over `[-1, 1]` gives Fejér's identity

    2 − I = ∑_{t ∈ T} E(t) m_t,     m_t = ∫_{-1}^{1} (t − x) l_t(x)² dx.     (2.1)

This is pure algebra and Hermite interpolation. A numerical check of (2.1),
whose script is not in this repository, agrees to 25 digits. The upper bound (§4) starts from it; the lower bound
(§6.1 to §6.5) does not use it.

---

## 3. Symmetric Jacobi polynomials

`Erdos1131/Jacobi/Basic.lean`, `Erdos1131/Jacobi/Quadrature.lean`,
`Erdos1131/Upper/JacobiBounds.lean`, `Erdos1131/Upper/Liouville.lean`.
Mathlib has no Jacobi or Gegenbauer polynomials, so this part is built from
scratch. References are to Szegő, *Orthogonal Polynomials*, 4th ed. (1975).

**Algebra** (`Jacobi/Basic.lean`). Define `P = P_m^{(a,a)}` by the explicit
sum

    P(x) = 2^{−m} ∑_{j=0}^{m} C(m+a, j) C(m+a, m−j) (x − 1)^{m−j} (x + 1)^j,

with real binomial coefficients, which Rodrigues' formula
`u^a P = (−1)^m (2^m m!)^{−1} (u^{m+a})^{(m)}` produces. Prove:

- parity `P(−x) = (−1)^m P(x)`, the value at `1`, the leading coefficient
  `k_m = 2^{−m} C(2m + 2a, m)`;
- orthogonality against lower degrees for the weight `u^a`, and the norm
  `h_m = 2^{2a+1} Γ(m+a+1)² / ((2m+2a+1) Γ(m+1) Γ(m+2a+1))`;
- the differential equation `u P'' − 2(a+1) x P' + m(m+2a+1) P = 0`;
- the derivative rule `P' = ½ (m+2a+1) P_{m−1}^{(a+1,a+1)}` and
  `u P' + m x P = (m + a) P_{m−1}^{(a,a)}`;
- `m` distinct roots `t_j = cos θ_j` in `(−1, 1)`.

The paper proves orthogonality by integrating Rodrigues' formula by parts
`m` times. Lean instead uses the self-adjoint form of the differential
equation (`jacobi_eigen_integration_by_parts`): two solutions with
different eigenvalues are orthogonal (`jacobi_pairwise_orthogonal`). The
paper computes `h_m` from Rodrigues' formula in the same way. Lean computes
it by induction on `m` (`jacobiNorm_eq_choose`), from the derivative rule
and the same self-adjoint form.

**Quadrature** (`Jacobi/Quadrature.lean`). By Christoffel–Darboux the
Gaussian weights for `u^a` at the roots are

    λ_j = K_m / (u(t_j) P'(t_j)²),   K_m = 2^{2a+1} Γ(m+a+1)² / (Γ(m+1) Γ(m+2a+1)).

The node set `T = {−1, 1, t₁, …, t_m}` is the Gauss–Lobatto rule for the
weight `u^{a−1}`: dividing a polynomial of degree at most `2m + 1` by
`w = uP` and using orthogonality proves exactness, and the weights are
positive. Lean proves the exactness and the positivity of the weights; it
does not need the closed form of `λ_j`.

**Asymptotics** (`Upper/JacobiBounds.lean`, `Upper/Liouville.lean`).
`Upper/JacobiBounds.lean` proves the size bounds `P(1) ≍ m^a`, `m h_m ≍ 1`
and `|P| ≤ P(1)` on `[-1, 1]` ([`upper_bound.md`](upper_bound.md),
Lemmas 1.2 and 1.3). With `N = m + a + 1/2`,
`y(θ) = √m (sin θ)^{a+1/2} P(cos θ)` satisfies the Liouville normal form
`y'' + (N² − (a² − 1/4)/sin² θ) y = 0` on `(0, π)`
([`upper_bound.md`](upper_bound.md), §3). From it:

- node spacing by Sturm comparison: `θ_1 > π/N`, `θ_{j+1} − θ_j > π/N` and
  `π − θ_m > π/N` (Lemma 3.2);
- Sonin–Prüfer amplitude and phase variables `y = R cos ψ` on the bulk, with
  `κ_m = R(π/2)²`, two-sided amplitude bounds and phase-speed bounds, and no
  initial data at `θ = π/2` (Lemma 3.3);
- node derivatives `y'(θ_j)² = N² κ_m (1 + ρ_j)` with `ε_a ≤ 1 + ρ_j ≤ 1`,
  where `ε_a = 1 − (a² − 1/4)/4`, at every node, including those near `±1`,
  and hence the weights
  `v(t_j) = m (sin θ_j)^{2a−1} / (N² κ_m (1 + ρ_j))` (Lemma 3.4);
- the normalization `κ_m ≍ 1` and the global bound `y² ≤ C` (Lemma 3.6);
- the angular density
  `|∫_0^π F (y² − κ_m/2) dφ| ≤ (C/m)(sup |F| + ∫ |F'|)` (Lemma 3.7);
- Riemann sums over the nodes (Lemma 3.8).

This route uses only the elementary facts above, no Bessel functions (which
Mathlib lacks in real order), and none of the Darboux, Hilb or Mehler–Heine
asymptotics.

---

## 4. The upper bound: Jacobi–Lobatto nodes

`Erdos1131/Upper/Nodes.lean`, `Erdos1131/Upper/Kernel.lean`,
`Erdos1131/Upper/HilbertTransform.lean`, `Erdos1131/Upper/Limit.lean`.

**Theorem** ([`upper_bound.md`](upper_bound.md), Theorem 1). For fixed
`1/2 < a < 2`, let `I_n(a)` be `I` at the nodes `±1` and the zeros of
`P_{n−2}^{(a,a)}`. Then

    I_n(a) = 2 − c(a)/n + o(1/n),     c(a) = 2 Γ(5/2 − a) Γ(a) / (Γ(a − 1/2) Γ(2 − a)).

Write `m = n − 2`, `D_m = 2 − I_n(a)`, and

    H_{r,m}(t) = ∫_{-1}^{1} u(x)^r P(x)² / (t − x) dx,   V_m = ∫_{-1}^{1} u(x) P(x)² dx.

Lean proves `m · D_m → ((a − 1)/π) ∫ t u(t)^{a−2} G_2(t) dt`, with `G_2` as
below, for `1 < a < 3/2`, and that this limit equals `c(a)`
(`lambdaK_two_sub_eq_jacobiConstant`). It proves the displayed
`n`-normalized limit at `a = 5/4`, as needed for the compared upper bound.

**Exact formula** (`Upper/Nodes.lean`). Fejér's identity becomes
`D_m = ∑_{t∈T} E(t) v(t) H_{2,m}(t)`. At interior nodes the differential
equation gives `E(t_j) = 2(a − 1) t_j / u(t_j)` and `w'(t_j) = u(t_j) P'(t_j)`.
At the endpoints `E(±1) = ±(1 + m(m+2a+1)/(a+1))`, `v(±1) = 1/(4P(1)²)` and
`H_{2,m}(±1) = ±V_m`. The partial fractions of `1/w(z)²` give
`∑_t t E(t) v(t) = ∑_t v(t)` for every `a`, and with
`H_{2,m}(t) = t V_m + u(t) H_{1,m}(t)` this yields, for use when `a ≤ 1`,

    D_m = V_m ∑_{t∈T} v(t) + 2(a − 1) ∑_j t_j v(t_j) H_{1,m}(t_j).     (4.1)

Orthogonality removes the singular part of the interior integrals: with
`k = r − a` and `L_k(t, x) = (u(x)^k − u(t)^k)/(t − x)`,

    H_{r,m}(t_j) = ∫_{-1}^{1} u(x)^a P(x)² L_k(t_j, x) dx.     (4.2)

Take `r = 2` when `a > 1` and `r = 1` when `a ≤ 1`, so `0 ≤ k < 1`. Lean
proves the formula for `D_m` with `r = 2` and (4.2) with `k = 2 − a`; it
does not prove (4.1).

**Error estimates** (`Upper/Kernel.lean`, `Upper/Limit.lean`). With `x = cos φ`,
`m H_{r,m}(t_j) = ∫_0^π y(φ)² L_k(t_j, cos φ) dφ`. The angular density of §3,
applied to `F(φ) = L_k(t, cos φ)` at interior nodes, gives
`m H_{r,m}(t_j) = (κ_m/2) G_r(t_j) + O(δ^{−4}/m)` for
`G_r(t) = ∫_0^π L_k(t, cos φ) dφ` and `δ ≤ θ_j ≤ π − δ`. Near the endpoints
the bound `|L_k(t, x)| ≤ 2 max(u(t), u(x))^{k−1}` controls the nodes within
angle `δ` of an endpoint by `C_a ω_k(δ)`, where `ω_k(δ)` is `δ^{2−2k}`,
`δ(1 + |log δ|)` or `δ` according as `k > 1/2`, `k = 1/2` or `k < 1/2`. The
bulk sum is a Riemann sum with angular density `1/π`. The endpoint terms of
the exact formula are `O(m^{2−2a})`, `O((1 + log m)/m)` or `O(1/m)`
according as `1 < a < 3/2`, `a = 3/2` or `a > 3/2`. For `a ≤ 1`, with
`κ = lim κ_m = 2^{2a+1}/π`, `m V_m → (κ/2) M_{1/2−a}` and `∑_t v(t) → M_{a−1}/(κπ)`. The bulk weights,
node integrals and Riemann sum contribute `O(δ^{−5}/m)` to `m D_m`. Taking
`δ = m^{−1/6}` makes every error in `m D_m` `o(1)`; at
`a = 5/4`, `δ = m^{−2/11}` gives an error `O(n^{−1−1/11})` in `I_n(5/4)`.
Lean proves the estimates for `1/2 < k < 1` and takes `δ = m^{−1/6}`; it
proves no rate.

This is the most delicate step of the upper bound: near the endpoints both
`P'` and the divided difference `L_k` vary quickly, and the estimate there
must be summed with `o(1/m)` total error.

**The limit** (`Upper/HilbertTransform.lean`, `Upper/Limit.lean`). For `γ > −1` the principal value
`𝓗_γ(t) = PV ∫_{-1}^{1} u(x)^γ / (t − x) dx` satisfies

    𝓗_γ(t) = (2γ + 1) M_γ u(t)^γ ∫_0^t u(s)^{−γ−1} ds,     (4.3)

proved from the differential equation `u F' + 2γ z F = (2γ + 1) M_γ` for the
Cauchy integral `F(z) = ∫ u(x)^γ/(z − x) dx`, its boundary values and
oddness. In particular `𝓗_{−1/2} = 0`, and so `G_r = 𝓗_{k−1/2}`. With
`p = a − 1` and `b = 3/2 − a`:

- for `1 < a < 2`, `lim m D_m = (p/π) ∫ t u^{p−1} 𝓗_b = p(2b + 1) M_b M_{p−1}/π`;
- for `1/2 < a ≤ 1`, `lim m D_m = M_{b−1} M_p (1/2 + p(2b − 1))/π`.

Both evaluate, by Tonelli and the beta–gamma relation, to
`2 Γ(b+1) Γ(p+1) / (Γ(b+1/2) Γ(p+1/2)) = c(a)`. Passing from `m` to
`n = m + 2` changes `c(a)/m` by `O(n^{−2})`.

Mathlib does not package principal values or boundary values of Cauchy
integrals, so Lean proves (4.3) in real variables. It writes `𝓗_γ` without
a principal value, as an absolutely convergent integral of the divided
difference plus `u(t)^γ log((1 + t)/(1 − t))`. For `γ ≥ 2`,
differentiation under the integral gives the differential equation, and the
relation `𝓗_{γ+1} = u 𝓗_γ + t M_γ` carries the closed form down from
`γ + 1` to `γ`.

---

## 5. The constant

`Erdos1131/Constant.lean`.

Write `R(z) = Γ(z + 1/2)/Γ(z)`. Euler's limit formula writes `R(z)` as the
limit of `√n ∏_{j=0}^{n} (z + j)/(z + j + 1/2)`. Each factor is strictly
log-concave in `z`, and keeping the factor `j = 0` exact in the limit shows
that `R` is strictly log-concave. ([`upper_bound.md`](upper_bound.md), §7.1,
proves this instead with Hölder's inequality for `B(z, 1/2) = √π/R(z)`.)
Since `c(a) = 2 R(a − 1/2) R(2 − a)` and the arguments sum to
`3/2`, `c` has a unique maximum on `(1/2, 2)` at `a = 5/4`. By the
recurrence and reflection formulas,

    c(5/4) = 2 Γ(5/4)² / Γ(3/4)² = Γ(1/4)⁴ / (16π²) = c*,

and `c* > c(1) = 1` with no decimal estimate. The compared theorems use only
the closed form, the value `c* = c(5/4)` and `c* ≠ 1`.

---

## 6. The lower bound for every node set

`Erdos1131/LowerBound/` (§6.1) and `Erdos1131/Lower/` (§6.2 to §6.5).
The modules of `Lower/` follow [`lower_bound.md`](lower_bound.md) §§4–13
and cite it by section.

**Theorem** ([`lower_bound.md`](lower_bound.md), Theorem A(c)).
`limsup_{n→∞} sup_X n(2 − I(X)) ≤ c*`, where the supremum is over node sets
`X` of size `n`. This is the hard half.

### 6.1 Reproduction identities and an explicit bound

`LowerBound/Trigonometric.lean`, `LowerBound/KernelBound.lean`,
`LowerBound/Reproduction.lean`, `LowerBound/PowerSums.lean`,
`LowerBound/NodeCount.lean`, `LowerBound/ExplicitBound.lean`. Put `x_i = cos φ_i`, `p_i(θ) = l_i(cos θ)`, and use the
measure `sin θ dθ` on `[0, π]`, so `I = ∑_i ‖p_i‖²`. Define

    K_c(θ, φ) = 1 + 2 ∑_{k=1}^{n−1} cos kθ cos kφ,
    K_s(θ, φ) = 2 ∑_{k=1}^{n−1} sin kθ sin kφ,
    K_{s,+} = K_s + 2 sin nθ sin nφ.

Interpolating Chebyshev polynomials gives `∑_i p_i(θ) K_c(θ, φ_i) = K_c(θ, θ)`,
and orthogonality of sines gives
`∫ p(cos θ) K_{s,+}(θ, φ) sin θ dθ = π sin φ p(cos φ)` for `deg p ≤ n − 1`.
Expanding `‖p_i − K(·, φ_i)/n‖² ≥ 0` for both kernels and averaging gives

    I ≥ τ_n − (1/(2n²)) ∑_i B_n(φ_i),   τ_n = 2 − 1/n + 1/(n(2n − 1)),
    B_n(φ) = ‖K_c(·, φ)‖² + ‖K_{s,+}(·, φ)‖² − 2πn sin φ.

Dirichlet-kernel estimates give `B_n(φ) ≤ 34/3 + π² log(π / max(d, 1/n))`
with `d = min(φ, π − φ)`; Lean proves the constant `22` in place of
`34/3`, which (6.1) has room for. If `I ≤ 2`, interpolating `T_{n−1}` bounds
`‖2^n w‖_∞ ≤ 8n²`. The function `log |∏_i (z² − 2x_i z + 1)|` on the unit
circle has mean zero, so its Fourier coefficients bound the power sums of
the roots `e^{±iφ_i}`. This gives weak convergence of the node angles to
`dφ/π` and an endpoint count. Averaging the logarithm then gives the
explicit bound

    I ≥ 2 − 807/n   for every n ≥ 1 and every node set.   (6.1)

Lean proves the multiplied form as `mul_two_sub_lagrangeIntegral_le`,
(6.1) as `two_sub_div_le_lagrangeIntegral`, and its form for `minI` as
`two_sub_div_le_minI`. The compared theorem is
`lagrangeIntegral_explicit_lower_bound`. Jin's Eq. (2.1) proves the
stronger bound `I ≥ 2 − (49 + 8π)/(2n) + 1/[n(2n − 1)]` for `n ≥ 2`.
[Jin, §2](https://github.com/yuiyuiui/awards/blob/f76795e4767c71cedad883129ba82ab788a2f154/papers/JSP-000938-sharp-asymptotics-v1.pdf).

### 6.2 Bounded residuals and the phase law

`Lower/NodeData.lean`, `Lower/Hardy.lean`, `Lower/HardyJensen.lean`,
`Lower/Envelope.lean`, `Lower/Extraction.lean`, `Lower/PhaseLaw.lean`,
`Lower/Outer.lean`. Fix a sequence of node sets with `I ≤ 2` and pass to
subsequences freely. With `W_n = 2^{n−1} w`, `b_i = 1/W_n'(x_i)`,
`t_i = n b_i` and `η_i = e^{inφ_i}`, the residuals
`u_{n,i} = p_i − D_n(· − φ_i)/(2n)` satisfy `n ∑_i ‖u_{n,i}‖² = O(1)`. This
gives `‖W_n‖_{L²} = O(1)` and `n ∑ b_i² = O(1)`.

Put `F_n(z) = ∏_i (1 − 2x_i z + z²)`. The functions `√(1 − z²) F_n(z)` are
bounded in the Hardy space `H²` of the disk, so along a subsequence
`F_n → F` locally uniformly, with `F` zero-free and nonzero almost
everywhere on the circle. The empirical laws of `(φ_i, t_i, η_i)` converge
weakly to a law `ν` with angle marginal `dφ/π`. Testing the residuals
against modulated test functions and using Lebesgue differentiation gives
the phase law

    t F(e^{iφ}) = −i sin φ · η,   η² = −F(e^{iφ})² / |F(e^{iφ})|²   ν-almost everywhere.

From it, `B(z) = (1 − z²)/F(z)` is also in `H²`, and `log |F|` is the
Poisson integral of its boundary values `H(θ) = log |F(e^{iθ})| ∈ L²`.

Mathlib has no Hardy spaces on the disk, so `Lower/Hardy.lean` represents
a function in `H²` by its real Taylor coefficients and a boundary function
with those Fourier coefficients, and proves the facts the argument uses
without radial limits. `Lower/HardyJensen.lean` proves the Poisson–Jensen
inequality on the closed disk following Mathlib's proof of Jensen's formula;
applied to both factors of `A B = (1 − z²)^{3/2}`, it replaces the canonical
factorization that the paper uses. The limit law comes from Mathlib's
Prokhorov theorem.

### 6.3 Legendre comparison and the sine deficit

`Lower/Legendre.lean`, `Lower/SineDeficit.lean`. Let `K_{n−1}` be the reproducing kernel of the orthonormal
Legendre polynomials and `λ_n(x) = 1/K_{n−1}(x, x)`. Then
`E_n = ∑_i ‖l_i − λ_n(x_i) K_{n−1}(·, x_i)‖² = I − ∑_i λ_n(x_i)`, and

    λ_n(cos θ) = π sin θ/n + O(n^{−2})   uniformly,
    λ_n(cos θ) = π sin θ/n + (π/(2n²)) cos 2nθ + O(n^{−3})   on interior compacts,

both proved from the Liouville normal form of the Legendre equation with
initial data at `θ = π/2`. The sine deficit `Δ_n = 2n − π ∑_i sin φ_i` has
the exact form `Δ_n = −½ ∫_0^1 (1 + r^{−2}) log(F_n(r) F_n(−r)) dr`, and
`Δ_n → Δ = ∫_0^π H Λ s dθ`, where `s = |sin θ|` and `Λ` is the circular
Fourier multiplier `|j|`.

### 6.4 The penalty from the top Legendre coefficients

`Lower/TopModes.lean`. The top Legendre coefficients of `l_i` in the
orthonormal basis converge, after division by `b_i`, to `√π` times the
Taylor coefficients of `A(z)/(1 − 2x_i z + z²)`, where `A = √(1 − z²) F`.
With the shifted tails `f_j(z) = ∑_{p>j} A_p z^{p−j}`, weak convergence gives

    liminf n E_n ≥ 𝓔 = ∫_0^π ∑_{j≥1} (Im f_j(e^{iθ}))² / |F(e^{iθ})|² dθ,

and, with §6.3 and the phase law,

    limsup n(2 − I) ≤ Δ + ½ ∫_0^π Re(F² / |F|²) dθ − 𝓔.     (6.2)

### 6.5 Smoothing and the positive-kernel bound

`Lower/Smoothing.lean`, `Lower/Cutoff.lean` and its helper modules
`Lower/CutoffProfile.lean`, `Lower/CutoffProfiles.lean`,
`Lower/CutoffPower.lean`, `Lower/CutoffSeminorm.lean`,
`Lower/CutoffExterior.lean`, `Lower/CutoffQuarterEnergy.lean`. It remains
to show that the right side of (6.2) is at most
`c*`. Replace `A` by `A(rz)` and multiply by an angular cutoff `β`; the
bound `∑_j ‖B f_j‖²_{H²} < ∞` (S1) justifies the limits `r ↑ 1`. For the
smoothed function an exact identity expresses the tail sum as

    s Re(zF'/F) + ½ Re(F²/|F|²) − (Λp − cot θ · 𝓗p)/(4|F|²),   p = |A|² = 2s|F|²,

with `𝓗` the circular Hilbert transform (multiplier `−i sgn k`). Integrated
against `β`, the first term becomes `∫_0^π H Λ(βs) dθ` as `r ↑ 1`, which
tends to `Δ` when the cutoff is removed, and the second term tends to the
phase term of (6.2). In the variable `x = cos θ`, with
`G(x) = |F(e^{i arccos x})|²` and `b(x) = β(arccos x) √(1 − x²)`, the
subtracted term pairs to

    (1/(4π)) ∬ (v(x) − v(y)) (G(x) − G(y)) / (x − y)² dx dy,   v = b/G.

The arithmetic–geometric mean inequality
`v(x) G(y) + v(y) G(x) ≥ 2 √(b(x) b(y))` bounds this by

    c[β] = (1/(4π)) ∬ (√b(x) − √b(y))² / (x − y)² dx dy.

Removing the cutoff, `√b → g = (1 − x²)_+^{1/4}` in the homogeneous `H^{1/2}`
seminorm, and

    (1/(4π)) ∬ (g(x) − g(y))² / (x − y)² dx dy = c*.     (6.3)

So the right side of (6.2) is at most `c*`.

The write-up evaluates (6.3) with the Fourier transform of `g`, a Bessel
function `J_{3/4}`, and the Weber–Schafheitlin integral. The same quadratic
form equals `(1/(2π)) ∫ g'(y) PV ∫ g(x)/(x − y) dx dy`, which is the limit
of §4 at `a = 5/4`. So (6.3) also follows from (4.3) with `γ = 1/4` and the
beta integrals of §4. Lean takes that route, since Mathlib has no Bessel
functions of real order: `Lower/CutoffQuarterEnergy.lean` integrates by
parts, and `Lower/Cutoff.lean` evaluates the result with the closed form of
`Upper/HilbertTransform.lean`.

This limiting energy comparison is the most delicate step of the lower
bound: the limiting envelope can be rough and can vanish near the endpoints,
so the argument compares smoothed functions on interior intervals and
removes the cutoffs with quantitative bounds.

---

## 7. Final assembly

`Erdos1131/Upper/Limit.lean`, `Erdos1131/Lower/Assembly.lean`,
`Erdos1131/Assembly.lean`, `Erdos1131/FinalAssembly.lean`, `Solution.lean`.

- `minI_upper_bound`: the node set of §4 at `a = 5/4` lies in `nodeSets n`
  for `n ≥ 2`, so `minI n ≤ I_n(5/4) = 2 − c*/n + o(1/n)`
  (`minI_upper_bound'`).
- `minI_lower_bound`: §6 bounds `n(2 − I)` along a subsequence of every
  sequence of node sets with `I ≤ 2`. Uniformity over node sets follows by
  contradiction: if node sets of infinitely many sizes `n` had
  `n(2 − I) > c* + ε`, one of each such size would form such a sequence.
  Since `minI n` is the infimum of the values it bounds, this gives
  `minI_lower_bound'`.
- `erdos_1131`: the two bounds give `n(2 − minI n) → c*`
  (`tendsto_mul_two_sub_minI_of_bounds`).
- `not_tendsto_one`: limits in `ℝ` are unique and `c* ≠ 1` (§5,
  `not_tendsto_one_of_tendsto`).
- `lagrangeIntegral_explicit_lower_bound` gives the pointwise bound in
  §6.1 using `two_sub_div_le_lagrangeIntegral`.

`FinalAssembly.lean` assembles the five proofs, and `Solution.lean`
restates the theorems.

---

## 8. The Lean development

**Representation choices.**

- **Nodes.** The upper-bound node set is `lobattoNodes a m : Fin (m + 2) → ℝ`,
  the sorted Jacobi–Lobatto nodes. Interior nodes are indexed by the finite
  set `jacobiZeros a m`, and their angles are `arccos t`; no ordering of the
  zeros is needed.
- **Constants.** "For `m` large, with a constant depending only on `a`" is
  `∃ C, ∃ m₀, ∀ m ≥ m₀`. The threshold `K` of
  [`upper_bound.md`](upper_bound.md), Lemma 3.3, is existential in each
  lemma that uses it; a proof combining two lemmas takes the larger `K`.
- **Removable singularities.** `L_k(t, x)` is
  `-dslope (fun y => (1 - y²)^k) t x`, so `F_θ(φ) = L_k(cos θ, cos φ)` has
  its true value at `φ = θ`, and its smoothness hypotheses are meaningful.
- **Hardy space.** `HardyFn` stores real coefficients and a boundary
  function characterized by its Fourier coefficients. No radial limits are
  used anywhere.
- **Λ and 𝓗 of §6.** The circular `Λ` enters only through `lambdaPairing`,
  defined by Fourier coefficients. For dilations, `lambdaModSq` and
  `hilbertModSq` are the explicit absolutely convergent series.
- **Limits along subsequences.** `NodeSeq` is the standing hypothesis (H)
  of [`lower_bound.md`](lower_bound.md), §5; `LowerLimit` holds the
  subsequence, the envelope `A` and the law `ν` with their defining
  convergences. Every later statement is about a fixed `LowerLimit`, so no
  further subsequences are taken.
- **Admissibility.** `HardyFn.Admissible` bundles exactly the properties of
  the limit envelope that §§11–12 of `lower_bound.md` use.
  `LowerLimit.admissible` proves them from §§5–10.
- **Infinite energies.** `[g]²` is a lower Lebesgue integral (`hHalfSq`),
  so its finiteness is a separate claim: (S6) assumes it, and Lemma 12.3
  supplies it for the cutoffs `β_δ`. The energy density `topDensity` is a
  `tsum`, which is `0` where the series diverges, so a.e. convergence of the
  series and integrability of the density are part of (T3) and of
  `Admissible`.

**Module order.** Each arrow points to a module that imports the one
before it.

- `Statement` → `Basic`, `HermiteFejer`, `Constant`, `Assembly`.
- `Jacobi/Basic` → `Jacobi/Quadrature`, `Upper/JacobiBounds`.
- `Upper/Nodes` (with `Basic`, `HermiteFejer`, `Jacobi/Quadrature`) →
  `Upper/Liouville` (with `Upper/JacobiBounds`) → `Upper/Kernel` →
  `Upper/HilbertTransform` (with `Constant`) → `Upper/Limit`.
- `LowerBound/Trigonometric` → `LowerBound/KernelBound` →
  `LowerBound/Reproduction`; `LowerBound/Trigonometric` →
  `LowerBound/PowerSums`; both → `LowerBound/NodeCount` →
  `LowerBound/ExplicitBound` (with `Basic`).
- `Lower/HardyJensen` → `Lower/Hardy` → `Lower/NodeData` (with
  `Jacobi/Basic`, `LowerBound/ExplicitBound`); `Lower/Hardy` →
  `Lower/Envelope`; both → `Lower/Extraction` → `Lower/PhaseLaw` →
  `Lower/Outer` → `Lower/SineDeficit` → `Lower/Smoothing` (with
  `Upper/HilbertTransform`).
- `Upper/Liouville` → `Lower/Legendre`; `Lower/Legendre` and
  `Lower/SineDeficit` → `Lower/TopModes`.
- `Lower/CutoffProfile` → `Lower/CutoffProfiles`; `Lower/Smoothing` →
  `Lower/CutoffPower`, `Lower/CutoffSeminorm`; `Lower/CutoffProfile` and
  `Lower/Smoothing` → `Lower/CutoffExterior` → `Lower/CutoffQuarterEnergy`
  (with `Upper/HilbertTransform`); `Lower/CutoffProfiles`, `Lower/CutoffPower`,
  `Lower/CutoffSeminorm`, `Lower/CutoffQuarterEnergy` and
  `Upper/HilbertTransform` → `Lower/Cutoff`.
- `Lower/Cutoff` and `Lower/TopModes` → `Lower/Assembly`.
- `Assembly`, `Lower/Assembly`, `LowerBound/ExplicitBound` and `Upper/Limit`
  → `FinalAssembly`. `Solution` imports `FinalAssembly`.

---

## 9. Numerical evidence

The study that led to the claim, not part of any proof. Its scripts are not in
this repository.

- Gauss–Newton minimization gives `n(2 − min I)` = 1.1569676 (n = 4),
  1.0954867 (64), 1.0948073 (128) and 1.0945019 (256); a three-term
  extrapolation gives 1.0942193, against `c*` = 1.0942198.
- In the family `±1` plus the zeros of `P_{n−2}^{(a,a)}`, the best `a` tends
  to `5/4`, and at `n = 256` the family is within `1.5 × 10⁻⁵` of the
  computed optimum. `c(a)` matches direct computation up to `n = 1024` for
  seven values of `a`.
- Brutman and Toledano's abstract reports numerical optimization for
  `n = 3, …, 100` and Richardson extrapolation, giving a numerical
  disproof of the coefficient-one conjecture. Jin locates their prediction
  `1.094219…` for the limit of `n(2 − min I)` at Eq. (28) and Tables 1–2,
  and cites Eqs. (33),
  (35)–(36) for the separate Average node set and the conjecture that it
  is asymptotically optimal. [Brutman and Toledano's abstract](https://doi.org/10.1016/S0898-1221(97)00232-0),
  [Jin, §1](https://github.com/yuiyuiui/awards/blob/f76795e4767c71cedad883129ba82ab788a2f154/papers/JSP-000938-sharp-asymptotics-v1.pdf).
