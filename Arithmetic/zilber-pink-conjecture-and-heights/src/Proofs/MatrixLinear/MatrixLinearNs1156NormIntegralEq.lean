import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinear1608
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs1156
open Matrix PureShimura.PolynomialRingsNs280

theorem norm_integral_eq_of_measurable_lem (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} (hn : D.ArtinGaloisNs1668 U y) {w : IsPolynomialRingsEqPred490 D.n ℚ}
    (h : ∀ s ∈ U, ad D.L ℚ s *ᵥ w ∈ U) : w ∈ U ⊔ D.cen U := by
  obtain ⟨N, p, k⟩ := (core_arithmetic_le_lem_6338 D U y hn).1
  obtain ⟨d, A, _, q, e, -⟩ := core_arithmetic_exists_lem_586 w w
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := k A
  rw [← matrix_linear_iff_of_submodule_lem q, ← matrix_linear_iff_of_submodule_lem p, ← e, ← add_sub_cancel (submoduleDef_248 b) (_ • _)]
  refine Submodule.add_mem_sup mvpoly_poly_eq_lem_1986 (L.matrix_linear_iff_lem_1120.2 fun s a => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 hn ?_ fun t c => ?_)
  · rw [mulVec_sub, e, mulVec_smul, mulVec_smul]
    exact sub_mem (U.smul_mem _ (U.smul_mem _ (h s a))) (hn.2.1 s a _ mvpoly_poly_eq_lem_1986)
  rw [L.matrix_eq_lem_1636, polynomial_rings_eq_lem_4406 _ (hn.2.1 s a t c), neg_zero]

theorem combinatoricsGraphDef_290 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (c2 : F.ArtinGaloisNs674) (m0 : MatrixLinearNs14) : PolynomialRingsNs2338 := by
  intro D T σ x' x u U U' B m ht hg hx' matrix_linear_mem_lem_2820 ht' mono
  obtain ⟨u', w, -⟩ := (m0 D T σ x' x u m).1
  have key : ∀ a ∈ U', ∀ y ∈ matrixLinearDef_1608 (U ⊔ D.cen U), ad D.L MatrixLinearNs2008 (artinGaloisDef_8 u *ᵥ matrix_linear_prop_lem_860 a) *ᵥ y ∈ matrixLinearDef_1608 U := fun a k y l => by
    obtain ⟨_, c, δ, h, e⟩ := mono a k
    rw [w.h.matrix_linear_eq_lem_11628 w.i, matrix_linear_eq_lem_6104, e, map_sum, Matrix.mul_sum, Matrix.sum_mul, sum_mulVec]
    refine sum_mem fun i _ => ?_
    have : ∀ N, ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, arithmeticAction β x ∈ D.submoduleAbsDef U x ∧ (0 < N → MatrixLinearNs774 N (u N * (δ i).1) (β.1 * u N)) := fun N => by
      rcases N.eq_zero_or_pos with rfl | p
      · exact ⟨1, one_mem _, (WittSubspaceNs26.core_arithmetic_eq_lem_248 x).symm ▸ hg.1, fun p => absurd p (lt_irrefl 0)⟩
      obtain ⟨_, a, v, m₁, r⟩ := matrix_linear_mem_lem_2820 N p _ ((h i).2 x' hx')
      obtain ⟨β, b, rfl, s⟩ := (m0 D T σ x' x u m).2.1 _ (h i).1 _ v m₁
      exact ⟨β, b, a, fun _ => core_arithmetic_dvd_lem_168 (matrix_dvd_lem_12 (matrix_eq_lem_450 r) artin_galois_eq_lem_6518) (s N p)⟩
    choose β mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using this
    have e := matrix_inj_eq_lem_12 polynomial_rings_eq_lem_3516
    rw [matrix_eq_lem_62, matrix_eq_lem_62, core_arithmetic_eq_of_matrix_lem_304] at e
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, map_sub, matrix_eq_lem_186, mul_sub, mul_one, sub_mul, submoduleDef_162, e,
      mul_assoc, w.i, mul_one, ← core_arithmetic_eq_lem_19852, ← matrix_eq_lem_784]
    refine (matrixLinearDef_1608 U).smul_of_tower_mem _ (mul_le' (fun a k => ?_) y l)
    rw [← core_arithmetic_lt_lem_294, ← matrix_linear_prop_lem_876]
    refine matrix_linear_mem_lem_2336 fun N => ?_
    obtain ⟨s, s1, z, matrix_linear_mem_lem_1776, e⟩ := Submodule.mem_sup.1 k
    obtain ⟨f1, f2⟩ := c2 D U x _ (mvpoly_poly_eq_lem_1986 N) ht (hg.2 _ (mvpoly_poly_eq_lem_1986 N) (polynomial_rings_eq_lem_4406 N))
    rw [show submoduleDef_248 (((β N).1 - 1) *ᵥ a) = submoduleDef_162 (β N) *ᵥ submoduleDef_248 a - submoduleDef_248 a by
      rw [sub_mulVec, one_mulVec, submoduleDef_162, ← matrix_linear_eq_of_matrix_lem_974]; exact funext fun _ => Int.cast_sub _ _, ← e, mulVec_add, f2 z matrix_linear_mem_lem_1776,
      add_sub_add_right_eq_sub]
    exact sub_mem (f1.le ⟨s, s1, rfl⟩) s1
  refine matrix_linear_prop_lem_396 w.c (((val_fld_3346 D U' x').2 ht').2.1.ge.trans (Submodule.span_le.2 ?_ :
    _ ≤ (((matrixLinearDef_1608 U).comap (artinGaloisDef_8 u).mulVecLin).restrictScalars ℚ).comap matrix_linear_prop_lem_860))
  rintro _ ⟨a, k, b, l, rfl⟩
  show artinGaloisDef_8 u *ᵥ matrix_linear_prop_lem_860 _ ∈ matrixLinearDef_1608 U
  rw [← inj_eq_lem_20, ← matrix_linear_eq_lem_6104, w.h.matrix_linear_le_of_matrix_lem_2]
  refine key a k _ fun φ => norm_integral_eq_of_measurable_lem core_arithmetic_le_lem_6338 ht.1 fun s c => ?_
  rw [← sum_eq_lem_1640, ← matrix_linear_eq_lem_6104, L.matrix_eq_lem_1910]
  exact neg_mem (key b l _ (matrix_linear_iff_lem_934.2 (Submodule.mem_sup_left c))) φ

end PureShimura.MatrixLinearNs806.MatrixLinearNs1156
