module
public import Proofs.ConvexMeasure.ConvexMeasureNs506CombinatoricsGraphNsPart5
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.ConvexMeasureNs506CombinatoricsGraphNsPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureEqPart4

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs s n C₀ p)
  {T : TowerConstants W n s.lam (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q']
  (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (towerBound → ZMod q) → W.M.F} (hS : PolynomialRingsNs1658 T j δ yo)
  (hP : ConvexMeasureNs2114 T s j δ q' yo)
  (submoduleDef_50 : ∀ Y : towerBound → ZMod q', MatrixLinearNs1134 Y →
    ∃ E : towerBound → ZMod (p ^ n), MatrixLinearNs1134 E ∧ card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 Y) ω) ≤ 2 * s.J⁻¹ ^ 5)
include h hq hS hP submoduleDef_50
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.zmod_exists_of_abs_lem {Δ : Type} {X₁ : towerBound → ZMod q} {A : towerBound → Δ} {Z : towerBound → ℤ} (hX : MatrixLinearNs1134 X₁) (hi : Indep X₁ A)
    (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m) (matrix_linear_iff_lem_194 : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : towerBound → ZMod q) (E : towerBound → ZMod (p ^ n)), MatrixLinearNs1134 X ∧ MatrixLinearNs1134 E ∧ Indep X (mvpoly_poly_eq_lem_28 E A) ∧ Indep E (mvpoly_poly_eq_lem_28 X₁ A) ∧
      dist (yo (mvpolyPolyDef_12 X₁ fun ω => p * Z ω) ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • T.G j (mvpolyPolyDef_12 E Z))
        (yo X ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • T.G j (mvpolyPolyDef_12 E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • T.G j E) (yo X ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • T.G j E) ≤ δ := by
  obtain ⟨Y, hY, iY⟩ := sum_eq_zero_of_submodule_card_lem (ZMod q') (hX.1.mvpoly_poly_eq_lem_28 hi.2.1)
  obtain ⟨E₀, h_step_hyp_40588, convex_measure_le_lem_3234⟩ := submoduleDef_50 Y hY
  obtain ⟨E, hE, h_step_hyp_43428, val_fld_302⟩ := convex_measure_ne_lem_66 (V := matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 Y)) iY (by tac_step_22) h_step_hyp_40588
  have hat := val_fld_302.trans convex_measure_le_lem_3234
  have h_step_hyp_25240 : Indep X₁ (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E Y) A) := (h_step_hyp_43428.convex_measure_eq_lem_18 hi).2
  obtain ⟨h_step_hyp_17554, iX⟩ := convex_measure_prop_of_zmod_lem_138 (V := fun ω => -(p * core_arithmetic_iff_lem_206 Y ω)) hX h_step_hyp_25240 (by tac_step_22)
  set X := mvpolyPolyDef_12 X₁ fun ω => -(p * core_arithmetic_iff_lem_206 Y ω) with h_step_hyp_53260
  have h_step_hyp_28780 : Indep Y A := convex_measure_eq_lem_5114 iY (inj_eq_lem_156 _ _)
  have h_step_hyp_142 : Indep E (mvpoly_poly_eq_lem_28 X₁ A) := convex_measure_eq_lem_6492 h_step_hyp_43428 (convex_measure_eq_lem_7102 _ _)
  obtain ⟨h_step_hyp_47654, -⟩ := convex_measure_prop_of_zmod_lem_138 hY h_step_hyp_28780 IsConvexMeasureExistsPred82
  obtain ⟨h_step_hyp_59038, -⟩ := convex_measure_prop_of_zmod_lem_138 hE (convex_measure_eq_lem_5114 h_step_hyp_142 (inj_eq_lem_156 _ _)) IsConvexMeasureExistsPred82
  have wrap := (convex_measure_ne_lem_50 hY (convex_measure_eq_lem_5114 h_step_hyp_28780 IsConvexMeasureExistsPred82) hm).trans matrix_linear_iff_lem_194
  obtain ⟨witt_subspace_le_lem_560, witt_subspace_eq_lem_3180⟩ := h.tendstoCardNcardDef 4
  obtain ⟨-, witt_subspace_eq_lem_2272⟩ := h.tendstoCardNcardDef 3
  have h_step_hyp_15394 : IsConvexMeasureEqPred184 (mvpolyPolyDef_12 Y Z) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E Y) A) := fun ω ω' e => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e
    simp only [mvpolyPolyDef_12, e.1.2, IsConvexMeasureExistsPred82 ω ω' e.2]
  have h_step_hyp_4578 : ConvexMeasureNs1482 s (mvpolyPolyDef_12 E Z) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 Y Z)) := by
    refine ⟨h_step_hyp_59038, (convex_measure_le_lem_1206 hat wrap fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)⟩
    simp only [matrixLinearDef_666, not_not] at h₁ h₂ ⊢
    rw [h₂, mvpolyPolyDef_12, h₁, Int.cast_add]
  have h_eq_hyp_8994 := hP X (mvpolyPolyDef_12 Y Z) (mvpolyPolyDef_12 E Z) (matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_17554 h_step_hyp_47654 (convex_measure_eq_lem_5114 iX h_step_hyp_15394)) h_step_hyp_4578
  have h_eq_hyp_5356 := hP X Y E (matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_17554 hY (convex_measure_eq_lem_5114 iX (by tac_step_22))) ⟨hE, hat.trans (by linarith)⟩
  have back : (mvpolyPolyDef_12 X fun ω => p * core_arithmetic_iff_lem_206 Y ω) = X₁ := funext fun ω => by simp [h_step_hyp_53260, mvpolyPolyDef_12]
  rw [back] at h_eq_hyp_5356
  refine ⟨X, E, h_step_hyp_17554, hE, convex_measure_eq_lem_5114 iX (by tac_step_22), h_step_hyp_142, ?_, h_eq_hyp_5356⟩
  have u₁ := (convex_measure_prop_of_zmod_lem_138 (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [IsConvexMeasureExistsPred82 ω ω' e]).1
  have tensorLiouvilleDef_56 := (convex_measure_prop_of_zmod_lem_138 (V := fun ω => p * core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 Y Z) ω) h_step_hyp_17554 iX fun ω ω' e => by
    simp only [core_arithmetic_iff_lem_206, h_step_hyp_15394 ω ω' e]).1
  have up := sum_ne_zero_of_abs_lem h.convex_measure_le_lem_854 hq hS.eqv hS.up u₁ tensorLiouvilleDef_56 ((convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem hw => coeff_ne_zero_of_val_lem (by
    simp only [mvpolyPolyDef_12, h_step_hyp_53260] at hw ⊢
    rw [hw]; push_cast; ring)).trans (wrap.trans (by linarith)))
  have := h.convex_measure_le_lem_1106 h.convex_measure_le_lem_3926.2
  have := core_arithmetic_ne_zero_lem_660 (yo (mvpolyPolyDef_12 X₁ fun ω => p * Z ω)) (yo (mvpolyPolyDef_12 X fun ω => p * core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 Y Z) ω))
    (convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • T.G j (mvpolyPolyDef_12 E Z))
  linarith [dist_triangle (yo (mvpolyPolyDef_12 X₁ fun ω => p * Z ω) ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • T.G j (mvpolyPolyDef_12 E Z))
    (yo (mvpolyPolyDef_12 X fun ω => p * core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 Y Z) ω) ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • T.G j (mvpolyPolyDef_12 E Z))
    (yo X ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • T.G j (mvpolyPolyDef_12 E Z))]
include hj
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_of_abs_zmod_lem_4 {m : ℝ} (matrix_linear_iff_lem_194 : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : towerBound → ZMod q} {V : towerBound → ℤ} (hX : MatrixLinearNs1134 X₁) (hi : Indep X₁ V)
    (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) : dist (yo (mvpolyPolyDef_12 X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have div : ∀ ω, (p : ℤ) * (V ω / p) = V ω := fun ω =>
    Int.mul_ediv_cancel' ((dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1)
  have small : ∀ ω, |((V ω / p : ℤ) : ℝ)| ≤ m := fun ω => by
    refine le_trans ?_ (hV ω).2
    exact_mod_cast Int.abs_ediv_le_abs _ _
  have h_step_hyp_7534 : IsConvexMeasureEqPred184 (fun ω => V ω / p) V := by tac_step_22
  obtain ⟨X, E, -, submoduleDef_44, -, h_step_hyp_43428, d₁, d₀⟩ := Arithmetic2.ConvexMeasureBoxNs.zmod_exists_of_abs_lem h hq hS hP submoduleDef_50 hX hi h_step_hyp_7534 small matrix_linear_iff_lem_194
  have statement_type_bridge : T.G j (mvpolyPolyDef_12 E fun ω => V ω / p) = T.G j E := by
    refine T.zmod_le_fld j hj.le _ _ (convex_measure_prop_of_zmod_lem_138 submoduleDef_44 (convex_measure_eq_lem_5114 h_step_hyp_43428 (inj_eq_lem_156 _ _)) h_step_hyp_7534).1 submoduleDef_44 fun ω => ?_
    have : (p : ℤ) ^ j ∣ V ω / p := by
      rw [← mul_dvd_mul_iff_left hp, div, ← pow_succ']
      exact (hV ω).1
    simpa [mvpolyPolyDef_12] using (Int.castRingHom (ZMod (p ^ n))).map_dvd this
  simp only [statement_type_bridge, div] at d₁
  have convex_measure_eq_lem_1910 := T.convex_measure_le_lem_3974 j hj.le
  have cancel := (convex_measure_eq_lem_3186 h_step_hyp_43428 ((convex_measure_eq_lem_1910.coreArithmeticDef_824 E submoduleDef_44).smul (convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam)) (convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv submoduleDef_44 (core_arithmetic_eq_lem_17244 _) _)
    ((hS.eqv.polynomial_rings_exists_lem (convex_measure_prop_of_zmod_lem_138 hX hi (core_arithmetic_eq_lem_17244 V)).1).mono (by tac_step_22)) ((hS.eqv.polynomial_rings_exists_lem hX).mono (convex_measure_eq_lem_7102 _ _))).1
  rw [← cancel, convex_measure_eq_lem_5090 _ (yo (mvpolyPolyDef_12 X₁ V)), convex_measure_eq_lem_5090 _ (yo X₁)]
  linarith [dist_triangle_right (yo (mvpolyPolyDef_12 X₁ V) ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • T.G j E) (yo X₁ ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • T.G j E)
    (yo X ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • T.G j E)]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_of_zmod_lem_158 (matrix_linear_iff_lem_194 : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : towerBound → ZMod q} {E' : towerBound → ZMod (p ^ n)}
    (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X₁ E')) : dist (yo (mvpolyPolyDef_12 X₁ fun ω => -(p * core_arithmetic_iff_lem_206 E' ω)) ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • T.G j E')
      (yo X₁ ⊞₂ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨hX, h_step_hyp_9118, hi⟩ := convex_measure_iff_lem_102.1 hu
  have h_step_hyp_7534 : IsConvexMeasureEqPred184 (fun ω => -core_arithmetic_iff_lem_206 E' ω) E' := by tac_step_22
  obtain ⟨X, E, h_step_hyp_17554, submoduleDef_44, iX, h_step_hyp_43428, d₁, d₀⟩ := Arithmetic2.ConvexMeasureBoxNs.zmod_exists_of_abs_lem h hq hS hP submoduleDef_50 hX hi h_step_hyp_7534
    (m := (p : ℝ) ^ n) (fun ω => by simpa using abs_zmod_le_lem_14 E' ω) matrix_linear_iff_lem_194
  simp only [mul_neg] at d₁
  set R := convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam
  have convex_measure_eq_lem_1910 := T.convex_measure_le_lem_3974 j hj.le
  have h_step_hyp_34392 : Indep E E' := convex_measure_eq_lem_5114 h_step_hyp_43428 (inj_eq_lem_156 _ _)
  obtain ⟨uD, tensorLiouvilleDef_188⟩ := convex_measure_prop_of_zmod_lem_138 submoduleDef_44 h_step_hyp_34392 h_step_hyp_7534
  have h_le_hyp_672 : ∀ {L}, MatrixLinearNs1134 L → ConvexMeasureConeNs14 (R • T.G j L) := fun hL => (convex_measure_eq_lem_1910.coreArithmeticDef_824 _ hL).smul R
  have mvpolyPolyAbsDef_50 : ∀ {L}, MatrixLinearNs1134 L → ConvexMeasureConeNs2 L (R • T.G j L) := fun hL => convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv hL (core_arithmetic_eq_lem_17244 _) R
  have flat : R • T.G j (mvpolyPolyDef_12 E fun ω => -core_arithmetic_iff_lem_206 E' ω) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ R • T.G j E' := by
    have := T.prop_fld_906 j hj.le _ _ (matrix_linear_prop_of_lin_indep_zmod_lem_2 uD h_step_hyp_9118 tensorLiouvilleDef_188)
    rw [show (fun ω => mvpolyPolyDef_12 E (fun ω => -core_arithmetic_iff_lem_206 E' ω) ω + E' ω) = E from funext fun ω => by simp [mvpolyPolyDef_12, zmod_le_lem_2]] at this
    rw [← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, this]
  have move : ∀ {X₂ : towerBound → ZMod q}, MatrixLinearNs1134 X₂ → Indep E (mvpoly_poly_eq_lem_28 X₂ E') →
      (yo X₂ ⊞₂ R • T.G j (mvpolyPolyDef_12 E fun ω => -core_arithmetic_iff_lem_206 E' ω)) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') ∧
      (yo X₂ ⊞₂ R • T.G j E) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') := fun {X₂} tensorLiouvilleDef_56 i₂ => by
    have polynomial_rings_eq_lem_7266 := (hS.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56).mono (convex_measure_eq_lem_7102 X₂ E')
    have fb := (mvpolyPolyAbsDef_50 h_step_hyp_9118).mono (inj_eq_lem_156 X₂ E')
    have i₃ := (convex_measure_prop_of_zmod_lem_138 submoduleDef_44 i₂ (convex_measure_eq_lem_1398 h_step_hyp_7534 (inj_eq_lem_156 _ _))).2
    constructor
    · rw [convex_measure_eq_lem_5090 (yo X₂), ← (convex_measure_eq_lem_3186 i₃ (h_le_hyp_672 uD) (mvpolyPolyAbsDef_50 uD) polynomial_rings_eq_lem_7266 fb).2, convex_measure_eq_lem_6716 i₃ (h_le_hyp_672 uD) (mvpolyPolyAbsDef_50 uD) polynomial_rings_eq_lem_7266 fb, flat,
        convex_measure_eq_lem_6716 i₂ (h_le_hyp_672 submoduleDef_44) (mvpolyPolyAbsDef_50 submoduleDef_44) polynomial_rings_eq_lem_7266 fb]
    · rw [convex_measure_eq_lem_5090 (yo X₂), ← (convex_measure_eq_lem_3186 i₂ (h_le_hyp_672 submoduleDef_44) (mvpolyPolyAbsDef_50 submoduleDef_44) polynomial_rings_eq_lem_7266 fb).2]
  have u₁ := (convex_measure_prop_of_zmod_lem_138 (V := fun ω => -(p * core_arithmetic_iff_lem_206 E' ω)) hX hi (by tac_step_22)).1
  have i₁ : Indep E (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_12 X₁ fun ω => -(p * core_arithmetic_iff_lem_206 E' ω)) E') := convex_measure_eq_lem_5114 h_step_hyp_43428 (by tac_step_22)
  have h_step_hyp_32772 : Indep E (mvpoly_poly_eq_lem_28 X E') := (iX.convex_measure_eq_lem_18 h_step_hyp_34392).2
  have e₁ := (core_arithmetic_ne_zero_lem_660 _ _ (R • T.G j E')).trans d₁
  have e₀ := (core_arithmetic_ne_zero_lem_660 _ _ (R • T.G j E')).trans d₀
  rw [(move u₁ i₁).1, (move h_step_hyp_17554 h_step_hyp_32772).1] at e₁
  rw [(move hX h_step_hyp_43428).2, (move h_step_hyp_17554 h_step_hyp_32772).2] at e₀
  have fb := (mvpolyPolyAbsDef_50 h_step_hyp_9118).mono (inj_eq_lem_156 X₁ E')
  rw [← (convex_measure_eq_lem_3186 h_step_hyp_43428 (h_le_hyp_672 submoduleDef_44) (mvpolyPolyAbsDef_50 submoduleDef_44) (convex_measure_eq_lem_178 ((hS.eqv.polynomial_rings_exists_lem u₁).mono (by tac_step_22)) fb)
    (convex_measure_eq_lem_178 ((hS.eqv.polynomial_rings_exists_lem hX).mono (convex_measure_eq_lem_7102 _ _)) fb)).1]
  exact (dist_triangle_right _ _ _).trans ((add_le_add e₁ e₀).trans_eq (by ring))
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
