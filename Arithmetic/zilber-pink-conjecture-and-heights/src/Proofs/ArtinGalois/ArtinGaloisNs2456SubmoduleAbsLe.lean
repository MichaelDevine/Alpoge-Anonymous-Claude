import Proofs.MatrixLinear.ArtinGaloisNs2456AbsSumMem
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists
import Proofs.CoreArithmetic.CombinatoricsGraphNs184MatrixSumEq
import Proofs.MatrixLinear.XCen

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.ArtinGaloisNs2456
open Matrix
open L (matrix_eq_lem_1910 det_ne_zero_lem_14 mvpoly_poly_coeff_eq_lem_76 artin_galois_lt_lem_414)
open LT (matrixLinearDef_828 core_arithmetic_eq_lem_12940 matrix_linear_eq_lem_13454 matrix_linear_eq_lem_12662 matrix_linear_eq_lem_13994 combinatorics_graph_ne_lem_46)
open E.MatrixLinearNs1048 (coeff_eq_lem_6 mvpoly_poly_eq_lem_914 matrix_linear_mem_lem_1180 matrix_linear_mem_lem_1862 matrix_linear_eventually_lem_2)
open PolynomialRingsNs606 (coreArithmeticDef_62 CoreArithmeticNs6 CoreArithmeticNs638 MatrixLinearNs2716)
open PolynomialRingsNs606.R (MatrixLinearNs1762 WittSubspaceNs628 matrix_linear_le_of_matrix_lem_2 matrixLinearDef_2 submodule_iff_lem_190 matrix_linear_mem_lem_1614 submodule_iff_lem_108 matrix_linear_le_of_card_lem_2 matrix_linear_le_lem_1296 matrix_linear_exists_lem_486 submodule_le_lem_38 artin_galois_iff_lem_156 matrix_linear_mem_lem_540 submodule_le_lem_132 submodule_matrix_mem_lem_24 matrix_linear_eq_lem_10968 matrix_eq_lem_1334 matrix_linear_mem_lem_1146 matrix_linear_eq_lem_8118)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
section
variable {n n' : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct n'} {S : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} {e : CoreArithmeticNs1920 n ℂ} {e' : CoreArithmeticNs1920 n' ℂ}
  {ψ : Matrix (Fin n') (Fin n) ℂ}
end
variable {D D' : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {U' : MatrixLinearNs1520 D'.n} {β : PolynomialRingsNs606.MatrixLinearNs898 D D'} {e : CoreArithmeticNs1920 D.n ℂ} {e' : CoreArithmeticNs1920 D'.n ℂ} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ}
variable (t : CoreArithmeticNs6 ψ U U' β e e')
include t
omit t
theorem submodule_abs_le_lem_54 (D : PolynomialRingsNs280) : ∃ y : Fin D.n × Fin D.n → CoreArithmeticNs1920 D.n ℤ, (∀ j a b, |y j a b| ≤ ((D.n * D.n).factorial *
    (D.n * (D.n * D.n) * ((PureShimuraBounds.X.sum_iff_lem D + PureShimuraBounds.X.sum_iff_lem D) * (PureShimuraBounds.X.sum_iff_lem D + PureShimuraBounds.X.sum_iff_lem D)) + 1) ^ (D.n * D.n) : ℕ)) ∧
    Submodule.span ℚ (Set.range fun j => (y j).map ((↑) : ℤ → ℚ)) = Subalgebra.toSubmodule (coeff_eq_lem_6 D.L ℚ) :=
  (PureShimuraBounds.X.cen D.L.c (core_arithmetic_le_lem_1066 D)).imp fun _ h => ⟨h.1, Submodule.ext fun ω => (h.2 ω).trans (mvpoly_poly_eq_lem_914.trans CombinatoricsGraphNs184.matrix_iff_lem_26).symm⟩
theorem artin_galois_mem_lem_664 (S : Set ℂ) (f : S.Finite) (h : ∀ z ∈ S, IsIntegral ℚ z ∧ star z = z ∧ ∀ σ : ℂ ≃+* ℂ, σ z ∈ S) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) ∧ ∀ z ∈ IntermediateField.adjoin ℚ S, ∀ σ : ℂ ≃+* ℂ,
      σ z ∈ IntermediateField.adjoin ℚ S ∧ star z = z := by
  have := f.to_subtype
  refine ⟨IntermediateField.finiteDimensional_adjoin fun z m => (h z m).1, fun z m σ => ?_⟩
  induction m using IntermediateField.adjoin_induction with
  | mem z m => exact ⟨IntermediateField.subset_adjoin _ _ ((h z m).2.2 σ), (h z m).2.1⟩
  | algebraMap a => simp
  | add a b _ _ p q => exact ⟨by rw [map_add]; exact add_mem p.1 q.1, by rw [star_add, p.2, q.2]⟩
  | inv a _ p => exact ⟨by rw [map_inv₀]; exact inv_mem p.1, by rw [star_inv₀, p.2]⟩
  | mul a b _ _ p q => exact ⟨by rw [map_mul]; exact mul_mem p.1 q.1, by rw [star_mul', p.2, q.2]⟩
theorem cardDef_102 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] [CombinatoricsGraphNs140] (core_arithmetic_eq_lem_20068 : IsContExistsPred12) (val_fld_3346 : F.PolynomialRingsNs1912) : PureShimura.CoreArithmeticNs2568.T.IsSubmoduleAbsExistsPred60 := fun D D' => by
  obtain ⟨Y, coreArithmeticDef_1234, hT⟩ := submodule_abs_le_lem_54 D'
  have val_lt_lem_128 : ∀ (ω : CoreArithmeticNs1920 D'.n ℚ) (σ : ℂ ≃+* ℂ), ∀ z ∈ spectrum ℂ (polynomial_rings_eq_of_matrix_lem_166 ω), σ z ∈ spectrum ℂ (polynomial_rings_eq_of_matrix_lem_166 ω) := fun ω σ z m => by
    obtain ⟨x, d, e⟩ := poly_iff_lem_26.1 m
    exact poly_iff_lem_26.2 ⟨σ ∘ x, combinatorics_graph_ne_lem_46 σ d, by rw [← matrix_eq_lem_1334 σ, ← matrix_linear_eq_lem_10968, e, matrix_linear_eq_lem_13994]⟩
  have artin_galois_le_lem_2990 := fun j => ev ((Y j).map (↑)) fun a b => (Int.cast_abs.ge.trans (Int.cast_le.2 (coreArithmeticDef_1234 j a b))).trans_eq (Int.cast_natCast _)
  obtain ⟨f1, f2⟩ := artin_galois_mem_lem_664 (⋃ j, spectrum ℂ (polynomial_rings_eq_of_matrix_lem_166 ((Y j).map (↑)))) (Set.finite_iUnion fun _ => finite_spectrum _) fun z m => by
    obtain ⟨j, m⟩ := Set.mem_iUnion.1 m
    exact ⟨sum_prod_le_of_norm_lem (matrix_linear_eq_of_mvpoly_poly_lem_196 _) m, log_le_lem (hT.le (Submodule.subset_span ⟨j, rfl⟩)) m, fun σ => Set.mem_iUnion.2 ⟨j, val_lt_lem_128 _ σ z m⟩⟩
  have g := mvpolyPolySuppDef_90 (a := D'.n * D'.n * D'.n) ((Set.encard_iUnion_le_of_fintype _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ =>
    (artin_galois_le_lem_2990 j).1).trans_eq (by simp))) fun z m => (Set.mem_iUnion.1 m).elim fun j m => ⟨sum_prod_le_of_norm_lem (by
      convert matrix_linear_eq_of_mvpoly_poly_lem_196 (Y j) using 1; ext; simp) m, ((artin_galois_le_lem_2990 j).2 z m).1, fun σ => ((artin_galois_le_lem_2990 j).2 _ (val_lt_lem_128 _ σ z m)).2⟩
  have mvpoly_poly_tot_deg_le_lem_236 : ∀ D : PolynomialRingsNs280, 0 < (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := fun D => Int.natAbs_pos.2 fun z => det_ne_zero_lem_14 (R := ℚ) D.mem (by
    rw [show matrix_linear_mem_lem_2370 D.L ℚ = (matrix_linear_mem_lem_2370 D.L ℤ).map (Int.cast : ℤ → ℚ) from Matrix.ext fun i j => by simp [matrix_linear_mem_lem_2370], ← Int.cast_det, z, Int.cast_zero])
  refine ⟨(4 * D.n).factorial * ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs * (matrix_linear_mem_lem_2370 D'.L ℤ).det.natAbs), _, _, g, f1, f2,
    fun y y' U U' β e e' ψ N N' h h' t d d' => ?_⟩
  have s := matrix_linear_mem_lem_1614 val_fld_3346 h
  have s' := matrix_linear_mem_lem_1614 val_fld_3346 h'
  have p := mvpoly_poly_card_ne_zero_lem_12 t h.1.2.1 s s'
  refine ⟨p, fun σ a b => galois_mem_lem_4 t h.1.2.1 s s' σ b hT fun ω ⟨j, u⟩ z m => a z (IntermediateField.subset_adjoin _ _
    (Set.mem_iUnion.2 ⟨j, by subst u; exact m⟩)), fun T R sl =>
    ⟨mul_pos (Nat.factorial_pos _) (mul_pos (mvpoly_poly_tot_deg_le_lem_236 D) (mvpoly_poly_tot_deg_le_lem_236 D')), ?_, ?_⟩⟩
  · obtain ⟨-, ⟨q, q', q0, witt_subspace_eq_lem_336, -, -, k⟩, -⟩ := core_arithmetic_eq_lem_20068 _ _ _ _ ℂ T R e e e (det_ne_zero_lem_14 D.mem) (det_ne_zero_lem_14 D.mem) (matrix_linear_eq_lem_1932 p.1) sl
    exact matrix_linear_prop_of_matrix_det_lem_22 (matrix_linear_eq_lem_1932 p.1) (submodule_iff_lem_190.1 t.fac.1) s d k (mul_dvd_mul (Nat.dvd_factorial q0 witt_subspace_eq_lem_336) (dvd_mul_right _ _))
  · obtain ⟨-, ⟨q, q', q0, witt_subspace_eq_lem_336, -, -, k⟩, -⟩ := core_arithmetic_eq_lem_20068 _ _ _ _ ℂ T R e e' ψ (det_ne_zero_lem_14 D.mem) (det_ne_zero_lem_14 D'.mem) p sl
    exact matrix_linear_prop_of_matrix_det_lem_22 p (submodule_iff_lem_190.1 t.fac.2) s' d' k (mul_dvd_mul (Nat.dvd_factorial q0 witt_subspace_eq_lem_336) (dvd_mul_left _ _))
end PureShimura.CoreArithmeticNs2568.ArtinGaloisNs2456
