import Proofs.PolynomialRings.PAbsEqZero
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002
import Proofs.MatrixLinear.LMatrixLinearEqPart2
import Proofs.MatrixLinear.LMatrixLinear406

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.Q
open Matrix Complex PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab PureShimura.H PureShimura.ArtinGaloisNs2080.P
open PureShimura.L (matrix_linear_eq_lem_10916 submodule_eq_lem_448 card_abs_eq_lem_4)
open PureShimura.MatrixLinearNs806 (deriv_dvd_lem CoreArithmeticNs3214)
open PureShimura.MatrixLinearNs806.ComplexAnalyticNs158 (idealSubmoduleDef)
open PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104 (core_arithmetic_eq_lem_17920)
variable {D : PolynomialRingsNs280} {α β : CoreArithmeticNs1920 D.n ℚ}

theorem det_mem_lem_28 (h : D.MatrixLinearNs62 D α) : IsUnit α.det := Ne.isUnit fun z =>
  (mvpoly_poly_tot_deg_exists_lem_18 h).1.1.ne_zero (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))
theorem det_card_eq_lem_12 (u : IsUnit α.det) (h : L.MatrixLinearNs2814 D.L α) (m : ∀ y ∈ D.X, matrix_linear_eq_lem_120 D α y ∈ D.X) : D.MatrixLinearNs62 D α :=
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 u)).trans (Fintype.card_fin _), rfl, h, m⟩
theorem norm_exists_lem_180 (h : D.MatrixLinearNs62 D α) (y : IsPolynomialRingsEqPred490 D.n ℝ) : matrix_linear_eq_lem_120 D α⁻¹ (matrix_linear_eq_lem_120 D α y) = y := by
  rw [← submodule_eq_lem_418, nonsing_inv_mul _ (det_mem_lem_28 h)]
  exact (congrArg (· *ᵥ y) L.matrix_eq_lem_870).trans (one_mulVec y)
theorem det_eq_lem_328 (h : D.MatrixLinearNs62 D α) (h' : D.MatrixLinearNs62 D β) : D.MatrixLinearNs62 D (α * β) :=
  det_card_eq_lem_12 (by rw [det_mul]; exact (det_mem_lem_28 h).mul (det_mem_lem_28 h')) (L.MatrixLinearNs2814.mul h.2.2.1 h'.2.2.1) fun y m => by
    rw [submodule_eq_lem_418]; exact convexMeasureDef_598 h (convexMeasureDef_598 h' m)
theorem det_eq_lem_346 (h : D.MatrixLinearNs62 D α) : D.MatrixLinearNs62 D α⁻¹ :=
  det_card_eq_lem_12 (isUnit_nonsing_inv_det _ (det_mem_lem_28 h)) (L.MatrixLinearNs2814.core_arithmetic_eq_lem_90 h.2.2.1 (mul_nonsing_inv _ (det_mem_lem_28 h))) fun y m => by
    obtain ⟨z, a, rfl⟩ := (L.bij_subset_lem h).2 m
    exact Set.mem_of_eq_of_mem (norm_exists_lem_180 h z) a
theorem matrix_linear_eq_lem_298 (C : D.LinearRecurrenceNs6) {δ : matrixLinearDef_768 D.n} (d : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) {a : IsPolynomialRingsEqPred490 D.n ℚ} (h : ∀ x ∈ D.X, CoreArithmeticNs3214 D x a) : submoduleDef_162 δ *ᵥ a = a := by
  obtain ⟨n, A, -, n0, e, -⟩ := MatrixLinearNs806.core_arithmetic_exists_lem_586 a a
  have k : δ.1 *ᵥ A = A := funext fun i => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (((C.wf _ _ _ _ ((MatrixLinearNs806.matrixLinearDef_1564 C).one' mvpoly_poly_coeff_le_lem_62 d)).2.2.2.2 (((δ.1 *ᵥ A - A) i).natAbs + 1) (Nat.succ_pos _) A).2 (fun x m => by
      rw [e, show matrix_linear_prop_of_prime_lem_26 ((n : ℚ) • a) = (n : ℝ) • matrix_linear_prop_of_prime_lem_26 a from funext fun i => by simp [matrix_linear_prop_of_prime_lem_26], mulVec_smul, h x m, smul_zero]) i)
    (Nat.lt_succ_self _))
  have := MatrixLinearNs806.matrix_linear_eq_of_matrix_lem_974 δ.1 A
  rw [k, e, mulVec_smul] at this
  exact ((MatrixLinearNs806.matrix_linear_eq_of_ideal_lem n0).1 this).symm
theorem matrix_linear_eq_of_det_lem_54 {n : ℕ} {J : CoreArithmeticNs1920 n ℂ} (h : J.det ≠ 0) {u v : Fin n → ℂ}
    (e : ∀ p, (J.updateRow p u).det = (J.updateRow p v).det) : u = v := by
  have k := mulVec_cramer Jᵀ u
  rw [show cramer Jᵀ u = cramer Jᵀ v from funext fun p => by rw [cramer_transpose_apply, cramer_transpose_apply, e],
    mulVec_cramer, det_transpose] at k
  exact (smul_right_injective _ h k).symm

theorem matrix_linear_eq_lem_10818 (cn : IsDiffAbsExistsPred) (wn : MatrixLinearNs806.IsMatrixLinearExistsPred20) (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) : IsPolyCoeffNatDegNeZeroPred8 := by
  intro D C c k w q α β ⟨⟨a, _⟩, _, a'⟩ ⟨⟨b, _⟩, _, b'⟩ x m e
  have B := (C.base 3 three_pos dvd_rfl).1
  have W := wn D 3 _ _ _ three_pos dvd_rfl B c
  have ho : ∀ i, D.ComplexAnalyticNs154 (mvpolyPolyDef_720 C i) := fun i => (B.artin_galois_prop_lem_1672 i).1
  obtain ⟨I, hI⟩ := (W x m).2
  have up : ∀ p f, deriv_dvd_lem c (Function.update (mvpolyPolyDef_720 C ∘ I) p f) x =
      ((of fun i => idealSubmoduleDef c (mvpolyPolyDef_720 C (I i)) x).updateRow p (idealSubmoduleDef c f x)).det := fun p f =>
    congrArg det (funext fun i => Function.apply_update (fun _ f => idealSubmoduleDef c f x) (mvpolyPolyDef_720 C ∘ I) p f i)
  have mvpolyPolyDef_950 : ∀ i, idealSubmoduleDef c (ArtinGaloisNs2080.cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i)) x = idealSubmoduleDef c (ArtinGaloisNs2080.cont_measurable_norm_eq_lem β k (mvpolyPolyDef_720 C i)) x := fun i => matrix_linear_eq_of_det_lem_54 hI fun p =>
    (up p _).symm.trans ((mul_right_cancel₀ (pow_ne_zero _ hI) (e (I, p, i))).trans (up p _))
  obtain ⟨δ, d, hδ⟩ := (B.sep _ (convexMeasureDef_598 a m) _ (convexMeasureDef_598 b m)).1 ⟨D.detDef_26 (coeff_deg_sum_mem_lem β) x ^ k / D.detDef_26 (coeff_deg_sum_mem_lem α) x ^ k,
    div_ne_zero (pow_ne_zero _ (matrixLinearDef_888 cn b m)) (pow_ne_zero _ (matrixLinearDef_888 cn a m)), funext fun i =>
      ((eq_div_iff (pow_ne_zero _ (matrixLinearDef_888 cn b m))).1 (congrFun (mvpolyPolyDef_950 i) 0)).symm.trans (by
        change C.θ 3 (matrix_linear_eq_lem_120 D α x) i / _ * _ = _ / _ * C.θ 3 (matrix_linear_eq_lem_120 D α x) i
        ring)⟩
  have h_step_hyp_49258 : ∀ y, matrix_linear_eq_lem_120 D (submoduleDef_162 δ) y = arithmeticAction δ y := congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 δ)
  obtain ⟨s, S, hs, matrixLinearDef_1608⟩ : ∃ s, D.MatrixLinearNs62 D s ∧ β * s = submoduleDef_162 δ * α ∧ matrix_linear_eq_lem_120 D s x = x :=
    ⟨_, det_eq_lem_328 (det_eq_lem_346 b) (det_eq_lem_328 ((card_abs_eq_lem_4 D 3).2 δ (((card_abs_eq_lem_4 D 3).1 δ).1 d).1) a),
      mul_nonsing_inv_cancel_left _ _ (det_mem_lem_28 b), by rw [submodule_eq_lem_418, submodule_eq_lem_418, h_step_hyp_49258, ← hδ, norm_exists_lem_180 b]⟩
  refine ⟨δ, d, (mul_one β).symm.trans ((congrArg (β * ·) ?_).trans hs)⟩
  obtain ⟨T, -, t1, t2⟩ := det_exists_lem_42 c matrix_linear_eq_lem_10916 submodule_eq_lem_448 (mvpoly_poly_tot_deg_exists_lem_18 S) m
  obtain ⟨r, t2⟩ := t2 _ (polynomial_rings_eq_lem_6644 cn S k)
  rw [show submoduleMatrixMatrixDef_2 s *ᵥ x = x from matrixLinearDef_1608] at t1 t2
  have core_arithmetic_eq_lem_9840 : ∀ i, idealSubmoduleDef c (ArtinGaloisNs2080.cont_measurable_norm_eq_lem β k (mvpolyPolyDef_720 C i)) x = idealSubmoduleDef c (ArtinGaloisNs2080.cont_measurable_norm_eq_lem β k (mvpolyPolyDef_720 C i)) x ᵥ* core_arithmetic_eq_lem_17920 _ r _ := fun i =>
    (mvpolyPolyDef_950 i).symm.trans ((abs_eq_zero_lem_430 c (fun y n => by
      have e1 := polynomial_rings_le_lem_56 cn (α := submoduleDef_162 δ) (k := k) (f := mvpolyPolyDef_720 C i) a n
      rw [← hs, polynomial_rings_le_lem_56 cn S n, matrix_eq_lem_170] at e1
      refine Eq.trans ?_ (e1.symm.trans ((div_eq_mul_one_div _ _).trans (mul_comm _ _)))
      exact congrArg (· / _) (core_arithmetic_mem_lem_912 cn (mvpoly_poly_eq_lem_2286 w i) d (convexMeasureDef_598 a n)).symm) m).trans (t2 _ (core_arithmetic_eq_lem_2016
        (core_arithmetic_mem_lem_486 c matrix_linear_eq_lem_10916 submodule_eq_lem_448 (mvpoly_poly_tot_deg_exists_lem_18 b) (B.artin_galois_prop_lem_1672 i)).1 (det_norm_ne_zero_lem cn _).1 (fun y n => matrixLinearDef_888 cn b n) k)))
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (W _ (convexMeasureDef_598 b m)).2
  have n0 : (of fun i => idealSubmoduleDef c (ArtinGaloisNs2080.cont_measurable_norm_eq_lem β k (mvpolyPolyDef_720 C (J i))) x).det ≠ 0 :=
    (polynomial_rings_eq_lem_1120 c matrix_linear_eq_lem_10916 submodule_eq_lem_448 cn b m fun i => ho (J i)).trans_ne (div_ne_zero matrix_eq_zero_lem_168 (pow_ne_zero _ (matrixLinearDef_888 cn b m)))
  have o := ((isUnit_iff_isUnit_det _).2 n0.isUnit).mul_left_cancel ((mul_one _).trans (funext fun i => core_arithmetic_eq_lem_9840 (J i) :
    (of fun i => idealSubmoduleDef c (ArtinGaloisNs2080.cont_measurable_norm_eq_lem β k (mvpolyPolyDef_720 C (J i))) x) = (of fun i => idealSubmoduleDef c (ArtinGaloisNs2080.cont_measurable_norm_eq_lem β k (mvpolyPolyDef_720 C (J i))) x) * core_arithmetic_eq_lem_17920 _ r _))
  generalize 1 / D.detDef_26 (coeff_deg_sum_mem_lem s) x ^ k = z at o
  obtain rfl : 1 = z := (one_apply_eq _).symm.trans (congrFun₂ o 0 0)
  obtain rfl : 1 = T := Matrix.ext fun i j => by simpa [core_arithmetic_eq_lem_17920, one_apply] using congrFun₂ o i.succ j.succ
  obtain ⟨G, -, g2⟩ := matrix_linear_exists_lem c matrix_linear_eq_lem_10916 submodule_eq_lem_448 m
  have p1 : D.pm x = (submoduleMatrixMatrixDef_2 s).map ofReal * D.pm x := by
    rw [Matrix.mul_one] at t1
    exact g2.symm.trans ((congrArg (· * G) t1).trans (by rw [Matrix.mul_assoc, g2]))
  have p2 : submoduleMatrixMatrixDef_2 s * ad D.L ℝ x = ad D.L ℝ x := Matrix.ext fun i j => by
    have polynomial_rings_eq_of_matrix_lem_166 : ∀ A B : CoreArithmeticNs1920 D.n ℝ, A.map ofReal * B.map ofReal = (A * B).map ofReal := fun A B =>
      (Matrix.map_mul (f := ofRealHom)).symm
    rw [PolynomialRingsNs280.pm, PolynomialRingsNs280.artinGaloisDef_152, L.matrix_eq_lem_400, pow_two, mul_smul_comm, mul_sub, mul_smul_comm, polynomial_rings_eq_of_matrix_lem_166, polynomial_rings_eq_of_matrix_lem_166, polynomial_rings_eq_of_matrix_lem_166] at p1
    have := congrArg im (congrFun₂ (smul_right_injective _ (inv_ne_zero two_ne_zero) p1) i j)
    generalize submoduleMatrixMatrixDef_2 s * (ad D.L ℝ x * ad D.L ℝ x) = A₁, ad D.L ℝ x * ad D.L ℝ x = A₂, submoduleMatrixMatrixDef_2 s * ad D.L ℝ x = A₃ at this
    simpa using this.symm
  obtain ⟨⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩, -⟩ := sp D
  have le : U ⊔ D.cen U ≤ LinearMap.eqLocus s.mulVecLin .id := sup_le ((wittMvpolyPolyDef_84 x m).1.2 _
    (fun v (h : s *ᵥ v = v) v' (h' : s *ᵥ v' = v') => show s *ᵥ _ = _ from (L.MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 S.2.2.1 v v').trans (by rw [h, h']; rfl))
    fun y ⟨_, v, h⟩ => L.matrix_linear_iff_lem_1258.2 fun φ => (L.matrix_iff_lem_134 φ s y).symm.trans (congrArg (φ ∘ ·) (by
      rw [← h]; exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) p2)))) fun v h =>
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (det_mem_lem_28 b)) (show β *ᵥ s *ᵥ v = β *ᵥ v by
      rw [mulVec_mulVec, hs, ← mulVec_mulVec, a' v ((core_arithmetic_eq_lem_20322 v).1 h), b' v ((core_arithmetic_eq_lem_20322 v).1 h), matrix_linear_eq_lem_298 C d ((core_arithmetic_eq_lem_20322 v).1 h)])
  rw [u1.sup_eq_top] at le
  exact ext_iff_mulVec.2 fun v => (one_mulVec v).trans (le Submodule.mem_top).symm

end PureShimura.ArtinGaloisNs2080.Q
