import Proofs.CoreArithmetic.MatrixLinearNs2236CoreArithmetic1788
import Proofs.MatrixLinear.MatrixLinearNs2236NormAbsLe
import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs2236
open PureShimura ArtinGaloisNs2270 K Matrix
variable {D : PolynomialRingsNs280} {R b : ℕ}

theorem IsSubmoduleMatrixCardExistsPred (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem norm_le_lem_430 (s : ArtinGaloisNs818 D R) : ‖mvpoly_poly_eq_lem_10 D.y₀‖ ≤ R + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  obtain ⟨P, a, b, c, d⟩ := s.2.2 (i, ())
  exact (CoreArithmeticNs186.norm_le_lem_130 R _ ⟨P, a, b, c, (Polynomial.aeval_algebraMap_apply ℂ (D.y₀ i) P).trans ((congrArg _ d).trans (map_zero _))⟩).1

set_option synthInstance.maxSize 9999 in
theorem artin_galois_le_lem_3720 (s : ArtinGaloisNs818 D R) (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (h : IsArtinGaloisEqPred1018 ℂ R c.B) :
    ∃ G : Matrix (Fin c.N) (Fin D.n) ℂ, G * c.B = 1 ∧ ∀ i j, ‖G i j‖ ≤ A 35 R + 1 := by
  obtain ⟨F, PolynomialRingsNs1186, -⟩ := ComplexAnalyticNs6.MatrixLinearNs984.left c
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 s.1) D.n 0 := ⟨s.2.1.1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 s.1) c.N 0 := ⟨(IsSubmoduleMatrixCardExistsPred c).trans s.2.1.1⟩
  have : LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 s.1) c.B 0 := ⟨h⟩
  obtain ⟨G, CoreArithmeticNs3954, G2⟩ := (PolynomialRingsNs736.ncard_abs_exists_lem_6 (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 30) s.1) (S := fun G : Matrix (Fin c.N) (Fin D.n) ℂ => G * c.B = 1) (absDef (coreArithmeticDef_2880 s.1) _ 30)
    (polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 s.1) 30) (x := LinearMap.toMatrix' F) (ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, PolynomialRingsNs1186, one_mulVec])).1
  rw [core_arithmetic_le_lem_2860] at G2
  exact ⟨G, CoreArithmeticNs3954, fun i j => (CoreArithmeticNs186.norm_le_lem_130 _ _ (G2 (i, j, ()))).1⟩

theorem core_arithmetic_eq_lem_6362 (s : ArtinGaloisNs818 D R) (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (h : IsArtinGaloisEqPred1018 ℂ R c.B) (l : A 50 R ≤ b) : IsCoreArithmeticExistsPred92 D b c := by
  have abs_lt_lem_418 := s.1
  have n := s.2.1.1
  obtain ⟨G, CoreArithmeticNs3954, G2⟩ := artin_galois_le_lem_3720 s c h
  have : R ≤ R := le_rfl
  have : A 35 R ≤ A 35 R := le_rfl
  exact diff_on_diff_exists_of_matrix_lem c R.cast_nonneg (by positivity) (fun i j k => by exact_mod_cast s.2.1.2 i j k) (norm_le_lem_430 s) CoreArithmeticNs3954 G2 rfl (by
    exact_mod_cast le_trans (show 200 * (D.n * (D.n * R * (D.n * (R + 1))) + D.n * (A 35 R + 1) + (R + 1)) ^ 4 ≤ A 50 R from by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad abs_lt_lem_418 | apply core_arithmetic_le_lem_90 abs_lt_lem_418 | apply tensorPower abs_lt_lem_418 | apply linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418) l)

variable {F : ℕ → ℕ} (g : PolynomialRingsNs712 F)
include g
theorem core_arithmetic_eq_lem_25168 (h : PolynomialRingsNs736.IsAbsNeZeroPred26 F) : IsSubmoduleExistsPred48 F := fun D R b s l =>
  have := (J.core_arithmetic_le_lem_8 g R).trans l
  norm_abs_le_lem_58 (le_trans (by decide) (s.1.trans this)) (s.2.1.1.trans this) fun y m => ((h D R b s l).1 y m).imp_right (·.1)
theorem core_arithmetic_eq_zero_lem_822 : coreArithmeticDef_2806 (IsCombinatoricsGraphLePred60 F) := fun _ R _ s l c h => core_arithmetic_eq_lem_6362 s c h.1 ((PolynomialRingsNs736.artin_galois_le_lem_1066 g R (i := 0) (k := 9)).trans (PolynomialRingsNs736.artin_galois_le_lem_1132 g l))
end PureShimuraBounds.MatrixLinearNs2236
