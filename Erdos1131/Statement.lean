module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Statement of Erdős Problem 1131: the sum of squared L² norms of the Lagrange basis on [-1, 1]

The definitions here repeat those of `Challenge.lean` for the proof
development; Comparator requires them to agree exactly.
-/

@[expose] public section

namespace Erdos1131

/-- The node sets of size `n`: injective maps `Fin n → ℝ` with values in `[-1, 1]`. -/
def nodeSets (n : ℕ) : Set (Fin n → ℝ) :=
  {x | Function.Injective x ∧ ∀ k, x k ∈ Set.Icc (-1 : ℝ) 1}

/-- The integral `I(x) = ∫_{-1}^{1} ∑_k l_k(t)² dt` of the squared Lagrange basis
polynomials `l_k` of the nodes `x`. -/
noncomputable def lagrangeIntegral {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, ∑ k : Fin n, (Lagrange.basis Finset.univ x k).eval t ^ 2

/-- The least value `min I` of `lagrangeIntegral` over node sets of size `n`, as an
infimum. -/
noncomputable def minI (n : ℕ) : ℝ :=
  sInf (lagrangeIntegral '' nodeSets n)

end Erdos1131
