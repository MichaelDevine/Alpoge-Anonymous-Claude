module
public import Proofs.PolynomialRings.GeneratedCotangentSchemesCurvesEqPart2
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170
@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

private theorem deriv_eq_of_mvpoly_poly_lem_214 {ι R F A : Type} [Fintype ι] [CommRing R] [Field F]
    [CommRing A] [Algebra R F] [Algebra F A] [Algebra R A] [IsScalarTower R F A]
    (D : Derivation F A A) (w : ι → A) (P : MvPolynomial ι R) :
    D (aeval w P) = ∑ i, aeval w (pderiv i P) * D (w i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply R F A]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, Pi.single_apply,
      map_add, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, apply_ite (aeval w),
      map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

private theorem det_mem_of_matrix_lem_38 {m F A : Type} [Fintype m] [DecidableEq m] [Field F]
    [CommRing A] [Algebra F A] (S : Subalgebra F A) (M : Matrix m m A) (h : ∀ i j, M i j ∈ S) :
    M.det ∈ S := by
  have hM : M = (Matrix.of fun i j => (⟨M i j, h i j⟩ : S)).map S.val := by
    ext i j
    rfl
  rw [hM, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  exact Subtype.prop _

private theorem matrix_det_ne_zero_of_mvpoly_poly_lem_12 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro diff_det_eq_of_matrix_lem_6
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_61964⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr diff_det_eq_of_matrix_lem_6
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun h_step_hyp_61964 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply core_arithmetic_eq_lem_15176
  funext j
  simpa [V, j.2] using congrFun hV j.1

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_210 {ι T F : Type} [Field F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (P : MvPolynomial ι ℤ) : MvPowerSeries.constantCoeff (aeval w P) = aeval x P := by
  rw [map_aeval, aeval_def]
  simp only [hw0]
  congr 1

theorem PolynomialRingsNs314.mvpoly_poly_eq_of_computable_lem {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
    {mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ} {x : ι → F} (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x)
    {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) {f : MvPowerSeries T F} (hf : PolynomialRingsNs314 x w f)
    (t : T) : PolynomialRingsNs314 x w (MvPowerSeries.pderiv t f) := by
  classical
  set D := MvPowerSeries.pderiv (R := F) t with hD
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ P : MvPolynomial ι F, aeval w P ∈ polynomialRingsDef_1004 x w := fun P =>
    polynomial_rings_iff_lem_302.2 ⟨P, 1, by simp, by simp⟩
  have h_step_hyp_52702 : ∀ P : MvPolynomial ι ℤ, aeval w P ∈ polynomialRingsDef_1004 x w := fun P => by
    rw [← aeval_map_algebraMap F]
    exact matrix_linear_eq_of_mvpoly_poly_lem_444 _
  have h_supp_mem_hyp_54 : ∀ l ∈ T, D (w l) ∈ polynomialRingsDef_1004 x w := by
    intro l hl
    have h := h_mem_hyp_3222 ⟨l, hl⟩
    simp only at h
    rw [h, map_add, Derivation.map_algebraMap, zero_add, hD, MvPowerSeries.pderiv_X,
      Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  let J : Matrix {l // l ∉ T} {l // l ∉ T} (MvPowerSeries T F) :=
    Matrix.of fun j i => aeval w (MvPolynomial.pderiv (i : ι) (mvpoly_poly_fld_6 j))
  let u : {l // l ∉ T} → MvPowerSeries T F := fun i => D (w i)
  let b : {l // l ∉ T} → MvPowerSeries T F :=
    fun j => -∑ l : {l // l ∈ T}, aeval w (MvPolynomial.pderiv (l : ι) (mvpoly_poly_fld_6 j)) * D (w l)
  have h_supp_ne_hyp : J.mulVec u = b := by
    funext j
    have h0 := deriv_eq_of_mvpoly_poly_lem_214 D w (mvpoly_poly_fld_6 j)
    rw [hw j j.2, map_zero, ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, J, u, b]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; convert h0.symm)
  have h_matrix_det_eq_zero_hyp : MvPowerSeries.constantCoeff J.det ≠ 0 := by
    rw [RingHom.map_det]
    convert matrix_det_ne_zero_of_mvpoly_poly_lem_12 hx using 2
    ext j i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, J]
    exact polynomial_rings_eq_of_mvpoly_poly_lem_210 hw0 _
  have h_iff_hyp_98 : ∀ j i, J j i ∈ polynomialRingsDef_1004 x w := fun j i => h_step_hyp_52702 _
  have diff_det_eq_of_matrix_lem_6 : J.det ∈ polynomialRingsDef_1004 x w := det_mem_of_matrix_lem_38 _ J h_iff_hyp_98
  have hadj : ∀ i j, J.adjugate i j ∈ polynomialRingsDef_1004 x w := by
    intro i j
    rw [Matrix.adjugate_apply]
    refine det_mem_of_matrix_lem_38 _ _ fun k l => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact h_iff_hyp_98 k l
  have hb : ∀ j, b j ∈ polynomialRingsDef_1004 x w := fun j =>
    neg_mem (Subalgebra.sum_mem _ fun l _ => mul_mem (h_step_hyp_52702 _) (h_supp_mem_hyp_54 l l.2))
  have h_lin_indep_not_hyp : ∀ i : {l // l ∉ T}, D (w i) ∈ polynomialRingsDef_1004 x w := by
    intro i
    have key : J.det • u = J.adjugate.mulVec b := by
      rw [← h_supp_ne_hyp, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hi := congrFun key i
    simp only [Pi.smul_apply, smul_eq_mul, u] at hi
    have : D (w i) = (J.det)⁻¹ * (J.adjugate.mulVec b) i := by
      rw [← hi, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ h_matrix_det_eq_zero_hyp, one_mul]
    rw [this]
    refine mul_mem (polynomial_rings_iff_lem_302.2 ((polynomial_rings_iff_lem_302.1 diff_det_eq_of_matrix_lem_6).core_arithmetic_eq_lem_90 hw0 h_matrix_det_eq_zero_hyp)) ?_
    exact Subalgebra.sum_mem _ fun j _ => mul_mem (hadj i j) (hb j)
  have core_arithmetic_eq_lem_7230 : ∀ l, D (w l) ∈ polynomialRingsDef_1004 x w := by
    intro l
    by_cases hl : l ∈ T
    · exact h_supp_mem_hyp_54 l hl
    · exact h_lin_indep_not_hyp ⟨l, hl⟩
  have h_step_hyp_57464 : ∀ P : MvPolynomial ι F, D (aeval w P) ∈ polynomialRingsDef_1004 x w := fun P => by
    rw [deriv_eq_of_mvpoly_poly_lem_214 D w P]
    exact Subalgebra.sum_mem _ fun l _ => mul_mem (matrix_linear_eq_of_mvpoly_poly_lem_444 _) (core_arithmetic_eq_lem_7230 l)
  obtain ⟨G, H, hH, h_step_hyp_40094⟩ := hf
  have h_ne_zero_hyp_124 : MvPowerSeries.constantCoeff (aeval w H) ≠ 0 := by
    have h :=
      polynomial_rings_eq_of_mvpoly_poly_lem_1286 hw0 (f := aeval w H) (G := H) (H := 1) (by simp)
    rw [map_one, mul_one] at h
    rw [h]
    exact hH
  have hDf : D f = (D (aeval w G) - f * D (aeval w H)) * (aeval w H)⁻¹ := by
    have h := congrArg D h_step_hyp_40094
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
    rw [← h, add_sub_cancel_left, mul_comm (aeval w H), mul_assoc,
      MvPowerSeries.mul_inv_cancel _ h_ne_zero_hyp_124, mul_one]
  rw [← polynomial_rings_iff_lem_302, hDf]
  refine mul_mem (sub_mem (h_step_hyp_57464 G) (mul_mem ⟨G, H, hH, h_step_hyp_40094⟩ (h_step_hyp_57464 H))) ?_
  exact polynomial_rings_iff_lem_302.2 ((polynomial_rings_iff_lem_302.1 (matrix_linear_eq_of_mvpoly_poly_lem_444 H)).core_arithmetic_eq_lem_90 hw0 h_ne_zero_hyp_124)

end Corollaries.GeneratedCotangent
