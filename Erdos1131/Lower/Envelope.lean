module

public import Erdos1131.Lower.Hardy
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The limit envelope and the functional of the lower bound (lower bound, §§5.3, 9, 10, 11)

For `A ∈ H²` with real coefficients (a `HardyFn`) the lower-bound proof uses

* the envelope `F = A / (1 - z²)^{1/2}` (principal branch) and its boundary function
  `F* = A* / (1 - e^{2iθ})^{1/2}`;
* `H = log |F*|` and the Taylor coefficients `L_k` of `log F`;
* the shifted tails `f_j(z) = ∑_{p > j} A_p z^{p-j}`, whose boundary functions are
  `f_j* = e^{-ijθ} (A* - ∑_{p ≤ j} A_p e^{ipθ})`;
* the top-mode energy `𝓔 = ∫_0^π ∑_{j ≥ 1} (Im f_j*)² / |F*|² dθ` (T3);
* the sine deficit `Δ = -½ ∫_0^1 (1 + r⁻²) log(F(r) F(-r)) dr` (Lemma 9.2);
* the phase term `½ ∫_0^π Re(F*² / |F*|²) dθ`.

The right side of (T4) is `lowerFunctional A = Δ + phase term - 𝓔`. The tails and the energy
density are defined for raw data (coefficients and a boundary function), so that they also apply
to the dilations `A(r z)` of §11.

`HardyFn.Admissible` collects the properties of the limit envelope that §§11–12 use; the lemmas
of `Lower/Extraction.lean`, `Lower/Outer.lean` and `Lower/TopModes.lean` prove them for the
extracted limit.
-/

@[expose] public section

open Complex Filter MeasureTheory Real Set Topology

namespace Erdos1131

/-- The principal square root `(1 - z²)^{1/2}`, analytic on the disc and continuous on its
closure. -/
noncomputable def sqrtOneSubSq (z : ℂ) : ℂ :=
  (1 - z ^ 2) ^ (1 / 2 : ℂ)

/-- The boundary function `f_j*(θ) = e^{-ijθ} (bd(θ) - ∑_{p ≤ j} a_p e^{ipθ})` of the shifted tail
`f_j = ∑_{p > j} a_p z^{p-j}`, for coefficients `a` and boundary function `bd`. -/
noncomputable def tailBoundary (a : ℕ → ℝ) (bd : ℝ → ℂ) (j : ℕ) (θ : ℝ) : ℂ :=
  circlePoint (-(j * θ)) *
    (bd θ - ∑ p ∈ Finset.range (j + 1), ((a p : ℝ) : ℂ) * circlePoint θ ^ p)

/-- The top-mode energy density `∑_{j ≥ 1} (Im f_j*)² / |F*|²` with
`F* = bd / (1 - e^{2iθ})^{1/2}`. Where the series diverges, the `tsum` is `0`, so statements
about the energy also assert convergence of the series (`HardyFn.Admissible`). -/
noncomputable def topDensity (a : ℕ → ℝ) (bd : ℝ → ℂ) (θ : ℝ) : ℝ :=
  (∑' j : ℕ, (tailBoundary a bd (j + 1) θ).im ^ 2) /
    ‖bd θ / sqrtOneSubSq (circlePoint θ)‖ ^ 2

namespace HardyFn

/-- The envelope `F(z) = A(z) / (1 - z²)^{1/2}` on the disc. -/
noncomputable def envF (A : HardyFn) (z : ℂ) : ℂ :=
  A.eval z / sqrtOneSubSq z

/-- The boundary function `F*(θ) = A*(θ) / (1 - e^{2iθ})^{1/2}`. -/
noncomputable def envFb (A : HardyFn) (θ : ℝ) : ℂ :=
  A.boundary θ / sqrtOneSubSq (circlePoint θ)

/-- `H(θ) = log |F*(θ)|`. -/
noncomputable def logModulus (A : HardyFn) (θ : ℝ) : ℝ :=
  Real.log ‖A.envFb θ‖

/-- The Taylor coefficient `L_k = [z^k] log F`, computed from the principal logarithm near `0`
(where `F(0) = 1`). -/
noncomputable def logCoeff (A : HardyFn) (k : ℕ) : ℝ :=
  (iteratedDeriv k (fun z => Complex.log (A.envF z)) 0 / (k.factorial : ℂ)).re

/-- The top-mode energy `𝓔 = ∫_0^π ∑_{j ≥ 1} (Im f_j*)² / |F*|² dθ`. -/
noncomputable def topEnergy (A : HardyFn) : ℝ :=
  ∫ θ in (0 : ℝ)..π, topDensity A.coeff A.boundary θ

/-- The sine deficit `Δ = -½ ∫_0^1 (1 + r⁻²) log(F(r) F(-r)) dr`; `F` is real and positive on
`(-1, 1)`. -/
noncomputable def sineDeficit (A : HardyFn) : ℝ :=
  -(1 / 2) * ∫ r in (0 : ℝ)..1, (1 + r⁻¹ ^ 2) * Real.log ((A.envF r).re * (A.envF (-r)).re)

/-- The phase term `½ ∫_0^π Re(F*² / |F*|²) dθ`. -/
noncomputable def phaseTerm (A : HardyFn) : ℝ :=
  (1 / 2) * ∫ θ in (0 : ℝ)..π, (A.envFb θ ^ 2 / ((‖A.envFb θ‖ ^ 2 : ℝ) : ℂ)).re

/-- The right side of (T4): `Δ + ½ ∫_0^π Re(F*²/|F*|²) - 𝓔`. -/
noncomputable def lowerFunctional (A : HardyFn) : ℝ :=
  A.sineDeficit + A.phaseTerm - A.topEnergy

/-- The properties of the limit envelope used in §§11–12 of `lower_bound.md`: `A(0) = 1`, `A`
zero-free on the disc and `A* ≠ 0` a.e. (Lemma 5.2); `B = (1 - z²)/F ∈ H²` (Lemma 7.1); the
series in the energy density converges a.e. and `𝓔 < ∞` (T3); `H ∈ L²` with Fourier coefficients
`Ĥ(±k) = L_k/2`, `Ĥ(0) = 0` (Lemma 7.2(2, 3)); and `log |A(r·)| → log |A*|` in `L²`
(Lemma 7.2(4)). -/
structure Admissible (A : HardyFn) : Prop where
  coeff_zero : A.coeff 0 = 1
  eval_ne_zero : ∀ z : ℂ, ‖z‖ < 1 → A.eval z ≠ 0
  boundary_ne_zero : ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), A.boundary θ ≠ 0
  recip : ∃ B : HardyFn, (∀ z : ℂ, ‖z‖ < 1 → B.eval z * A.envF z = 1 - z ^ 2) ∧
    ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), B.boundary θ * A.envFb θ = 1 - circlePoint θ ^ 2
  topDensity_summable : ∀ᵐ θ ∂(volume.restrict (Ioo 0 π)),
    Summable fun j : ℕ => (tailBoundary A.coeff A.boundary (j + 1) θ).im ^ 2
  topEnergy_integrable : IntegrableOn (topDensity A.coeff A.boundary) (Ioo 0 π)
  logModulus_memLp : MemLp A.logModulus 2 (volume.restrict (Ioc (-π) π))
  logModulus_fourier : ∀ k : ℤ,
    fourierCoeffOn (neg_lt_self pi_pos) (fun θ => (A.logModulus θ : ℂ)) k =
      if k = 0 then 0 else ((A.logCoeff k.natAbs / 2 : ℝ) : ℂ)
  tendsto_log_dilate : Tendsto (fun r : ℝ => ∫ θ in (-π)..π,
      (Real.log ‖A.eval (r * circlePoint θ)‖ - Real.log ‖A.boundary θ‖) ^ 2) (𝓝[<] 1) (𝓝 0)

end HardyFn

end Erdos1131
