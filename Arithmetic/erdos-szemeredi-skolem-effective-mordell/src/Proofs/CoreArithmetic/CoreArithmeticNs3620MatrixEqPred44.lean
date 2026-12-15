import Proofs.CoreArithmetic.CoreArithmeticUnitPart41
import Proofs.CoreArithmetic.CoreArithmeticNs3620PolynomialRingsChain
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmetic1696
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticStep
import Proofs.CoreArithmetic.CoreArithmeticNs3620MatrixMatrixExists
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticNe

namespace CoreArithmeticNs3620

open ArtinGaloisNs790 SchemesCurvesNs286 PolynomialRingsNs410 CoreArithmeticNs1168.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : AlgClosureLoc10} [NumberField M]
  {E : ℚ → AlgebraicNumbers} {θ : PolynomialRingsStruct384 n → AlgebraicNumbers} {Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ PolynomialRingsNs410.MatrixLinearNs2444 n)} {θ' : PolynomialRingsStruct384 n' → AlgebraicNumbers}
  {Φ' : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n' ⧸ PolynomialRingsNs410.MatrixLinearNs2444 n')} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

def IsMatrixEqPred44 (Ω : Matrix n n ℂ) (y : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n) : Prop :=
  ∀ φ : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n, PolynomialRingsChainNs4 Ω φ → Commute φ y

section
omit [DecidableEq n] [DecidableEq n']

end

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → PolynomialRingsStruct384 n' →ₗ[ℚ] PolynomialRingsStruct384 n'}

theorem CoreArithmeticNs2956.core_arithmetic_exists_lem_318 (h : CoreArithmeticNs2956 Ω P J j) (l) : IsMatrixEqPred44 Ω (j l) := fun _ k =>
  LinearMap.ext ((h.matrix_linear_prop_of_mvpoly_poly_lem_16 h).1 k l)

theorem core_arithmetic_ne_zero_lem_692 (y : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n') : ∃ N : ℕ, N ≠ 0 ∧ ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n, N • y a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n' := by
  obtain ⟨-, b, -, hb⟩ := core_arithmetic_eq_lem_9742 (n := n)
  choose m m0 hm using fun i => CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 (y (b i))
  refine ⟨∏ i, m i, Finset.prod_ne_zero_iff.2 fun i _ => m0 i, fun a ha => ?_⟩
  rw [← b.sum_repr a, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨z, hz⟩ := hb a ha i
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  rw [hz, map_smul, Int.cast_smul_eq_zsmul, smul_comm, hc, mul_comm, mul_smul]
  exact zsmul_mem (nsmul_mem (hm i) _) _

theorem core_arithmetic_eq_lem_8798 (h : MatrixLinearNs1282 Ω) {φ : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n} (k : ∀ y, IsMatrixEqPred44 Ω y → Commute φ y) : PolynomialRingsChainNs4 Ω φ := by
  obtain ⟨P, J, j, t⟩ := core_arithmetic_exists_lem_216 h
  exact (t.matrix_linear_prop_of_mvpoly_poly_lem_16 t).2 fun l => LinearMap.congr_fun (k _ (t.core_arithmetic_exists_lem_318 l)).eq

end CoreArithmeticNs3620
