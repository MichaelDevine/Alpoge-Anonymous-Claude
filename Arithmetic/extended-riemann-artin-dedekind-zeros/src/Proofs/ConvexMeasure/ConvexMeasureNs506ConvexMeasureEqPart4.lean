module

public import Proofs.ConvexMeasure.ConvexMeasureNs506CombinatoricsGraphNsPart5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
open CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : CombinatoricsGraphNs s n C₀ p) {T : TowerConstants W n s.lam s.IsConvexMeasureLePred} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q]
  [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (towerBound → ZMod q) → W.M.F}
  (hS : PolynomialRingsNs1658 T j δ yo) (hP : ConvexMeasureNs2114 T s j δ q' yo)
  (submoduleDef_50 : ∀ Y : towerBound → ZMod q', MatrixLinearNs1134 Y →
    ∃ E : towerBound → ZMod (p ^ n), MatrixLinearNs1134 E ∧ card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 Y) ω) ≤ 2 * s.J⁻¹ ^ 5)

omit [NeZero p] in
private theorem convex_measure_eq_lem_6520 {Γ Δ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ} (hi : Indep Z Z') {x y y' : W.M.F}
    (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z' y) (hy' : ConvexMeasureConeNs2 Z' y') :
    (y ⊞₂ x) ⊞₂ y' = y ⊞₂ (x ⊞₂ y') := by
  rw [convex_measure_eq_lem_5090 y x, ← (convex_measure_eq_lem_3186 hi hN hx hy hy').2, convex_measure_eq_lem_6716 hi hN hx hy hy']

include h hq hS hP submoduleDef_50
theorem zmod_exists_of_abs_lem {Δ : Type} {X₁ : towerBound → ZMod q} {A : towerBound → Δ} {Z : towerBound → ℤ} (hX : MatrixLinearNs1134 X₁)
    (hi : Indep X₁ A) (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m)
    (matrix_linear_iff_lem_194 : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : towerBound → ZMod q) (E : towerBound → ZMod (p ^ n)), MatrixLinearNs1134 X ∧ MatrixLinearNs1134 E ∧ Indep X (mvpoly_poly_eq_lem_28 E A) ∧
      Indep E (mvpoly_poly_eq_lem_28 X₁ A) ∧
      dist (yo (mvpolyPolyDef_12 X₁ fun ω => p * Z ω) ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j (mvpolyPolyDef_12 E Z))
        (yo X ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j (mvpolyPolyDef_12 E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j E) (yo X ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j E) ≤ δ := by
  obtain ⟨⟨s0, witt_subspace_le_lem_560⟩, ⟨-, witt_subspace_eq_lem_3180⟩, ⟨-, witt_subspace_eq_lem_2272⟩⟩ := And.intro (h.tendstoCardNcardDef 4) (And.intro (h.tendstoCardNcardDef 3) (h.tendstoCardNcardDef 2))
  obtain ⟨Y, h_step_hyp_18576, iY⟩ := sum_eq_zero_of_submodule_card_lem (ZMod q') (hi.1.mvpoly_poly_eq_lem_28 hi.2.1)
  obtain ⟨E₀, h_step_hyp_30172, h_step_hyp_40588⟩ := submoduleDef_50 Y h_step_hyp_18576
  obtain ⟨E, submoduleDef_44, h_step_hyp_2724, hE⟩ := convex_measure_ne_lem_66 iY (V := matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 Y)) (by tac_step_22) h_step_hyp_30172
  have h_step_hyp_28780 : Indep Y A := convex_measure_eq_lem_6492 (convex_measure_eq_lem_5114 h_step_hyp_2724 (inj_eq_lem_156 X₁ A)) (inj_eq_lem_156 E Y)
  have h_step_hyp_142 : Indep E (mvpoly_poly_eq_lem_28 X₁ A) := convex_measure_eq_lem_6492 h_step_hyp_2724 (convex_measure_eq_lem_7102 E Y)
  have artinGaloisDef_670 : IsConvexMeasureEqPred184 (mvpolyPolyDef_12 Y Z) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E Y) A) := fun ω ω' e => by
    have e1 : Y ω = Y ω' := congrArg (fun x => x.1.2) e
    simp only [mvpolyPolyDef_12, e1, IsConvexMeasureExistsPred82 ω ω' (congrArg Prod.snd e)]
  set X := mvpolyPolyDef_12 X₁ fun ω => -(p * core_arithmetic_iff_lem_206 Y ω) with hX'
  obtain ⟨h_step_hyp_17554, iX⟩ := convex_measure_prop_of_zmod_lem_138 (V := fun ω => -(p * core_arithmetic_iff_lem_206 Y ω)) hX
    (convex_measure_prop_lem_478 (convex_measure_eq_lem_5114 h_step_hyp_2724 (core_arithmetic_eq_lem_21136 (inj_eq_lem_156 _ _) (convex_measure_eq_lem_7102 _ _))) hi.symm) (by tac_step_22)
  have wrap := convex_measure_ne_lem_50 h_step_hyp_18576 (convex_measure_eq_lem_5114 h_step_hyp_28780 IsConvexMeasureExistsPred82) hm
  have h_step_hyp_47218 : ConvexMeasureNs1482 s (mvpolyPolyDef_12 E Z) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 Y Z)) := by
    refine ⟨(convex_measure_prop_of_zmod_lem_138 submoduleDef_44 (convex_measure_eq_lem_5114 h_step_hyp_142 (inj_eq_lem_156 X₁ A)) IsConvexMeasureExistsPred82).1,
      (convex_measure_le_lem_1206 (hE.trans h_step_hyp_40588) wrap fun ω hB hC => ?_).trans (by linarith)⟩
    simp only [not_not] at hB hC ⊢
    rw [show mvpolyPolyDef_12 E Z ω = E ω + (Z ω : ZMod (p ^ n)) from rfl, hB,
      show matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 Y Z)) ω = ((core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 Y Z) ω : ℤ) : ZMod (p ^ n)) from rfl, hC]
    simp [matrixLinearDef_666]
  have u1 := (convex_measure_prop_of_zmod_lem_138 (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [IsConvexMeasureExistsPred82 ω ω' e]).1
  have core_arithmetic_eq_lem_20322 := (convex_measure_prop_of_zmod_lem_138 (V := fun ω => p * core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 Y Z) ω) h_step_hyp_17554 (convex_measure_eq_lem_5114 iX artinGaloisDef_670)
    fun ω ω' e => by simp only [core_arithmetic_iff_lem_206, e]).1
  have norm_sum_eq_lem_28 := sum_ne_zero_of_abs_lem h.convex_measure_le_lem_854 hq hS.eqv hS.up u1 core_arithmetic_eq_lem_20322 <| (convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem hC => coeff_ne_zero_of_val_lem (by
    simp only [mvpolyPolyDef_12]; rw [hC]; push_cast; ring)).trans (wrap.trans (by linarith))
  refine ⟨X, E, h_step_hyp_17554, submoduleDef_44, convex_measure_eq_lem_5114 iX (core_arithmetic_eq_lem_21136 (convex_measure_eq_lem_1398 (convex_measure_eq_lem_7102 E Y) (convex_measure_eq_lem_7102 _ A))
    (inj_eq_lem_156 _ A)), h_step_hyp_142, ((dist_triangle _ _ _).trans
    (add_le_add ((core_arithmetic_ne_zero_lem_660 _ _ _).trans norm_sum_eq_lem_28)
    (hP X _ _ (matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_17554 (convex_measure_prop_of_zmod_lem_138 h_step_hyp_18576 h_step_hyp_28780 IsConvexMeasureExistsPred82).1 (convex_measure_eq_lem_5114 iX artinGaloisDef_670)) h_step_hyp_47218))).trans ?_, ?_⟩
  · linarith [h.convex_measure_le_lem_1106 h.convex_measure_le_lem_3926.2]
  · have k := hP X Y E (matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_17554 h_step_hyp_18576 (convex_measure_eq_lem_5114 iX (convex_measure_eq_lem_1398 (inj_eq_lem_156 E Y)
      (convex_measure_eq_lem_7102 _ A)))) ⟨submoduleDef_44, (hE.trans h_step_hyp_40588).trans (by linarith)⟩
    rwa [show (mvpolyPolyDef_12 X fun ω => p * core_arithmetic_iff_lem_206 Y ω) = X₁ by
      funext ω; simp only [hX', mvpolyPolyDef_12]; push_cast; ring] at k

include hj
theorem convex_measure_le_of_abs_zmod_lem_4 {m : ℝ} (matrix_linear_iff_lem_194 : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : towerBound → ZMod q} {V : towerBound → ℤ}
    (hX : MatrixLinearNs1134 X₁) (hi : Indep X₁ V) (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) :
    dist (yo (mvpolyPolyDef_12 X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : ∀ ω, (p : ℤ) ∣ V ω := fun ω => (dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1
  obtain ⟨X, E, h_step_hyp_17554, submoduleDef_44, -, h_step_hyp_43428, h1, h2⟩ := zmod_exists_of_abs_lem h hq hS hP submoduleDef_50 (Z := fun ω => V ω / p) hX hi
    (fun ω ω' e => by simp only [e])
    (fun ω => le_trans (by exact_mod_cast Int.abs_ediv_le_abs _ _) (hV ω).2) matrix_linear_iff_lem_194
  have h_step_hyp_9118 := (convex_measure_prop_of_zmod_lem_138 (V := fun ω => V ω / p) submoduleDef_44 (convex_measure_eq_lem_5114 h_step_hyp_43428 (inj_eq_lem_156 X₁ V))
    fun ω ω' e => by simp only [e]).1
  have h_le_hyp_10430 : T.G j (mvpolyPolyDef_12 E fun ω => V ω / p) = T.G j E := T.zmod_le_fld j hj.le _ _ h_step_hyp_9118 submoduleDef_44 fun ω => by
    obtain ⟨k, hk⟩ := (hV ω).1
    refine ⟨(k : ZMod (p ^ n)), ?_⟩
    rw [show mvpolyPolyDef_12 E (fun ω => V ω / p) ω - E ω = ((V ω / p : ℤ) : ZMod (p ^ n)) by simp [mvpolyPolyDef_12], hk,
      show (p : ℤ) ^ (j + 1) * k = p * (p ^ j * k) by ring,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne p)]
    push_cast
    ring
  rw [congrArg (mvpolyPolyDef_12 X₁) (funext fun ω => Int.mul_ediv_cancel' (hp ω)), h_le_hyp_10430] at h1
  have convex_measure_eq_lem_1910 := T.convex_measure_le_lem_3974 j hj.le
  rw [← (convex_measure_eq_lem_3186 h_step_hyp_43428 ((convex_measure_eq_lem_1910.coreArithmeticDef_824 E submoduleDef_44).smul _) (convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv submoduleDef_44 (core_arithmetic_eq_lem_17244 _) _)
    ((hS.eqv.polynomial_rings_exists_lem (convex_measure_prop_of_zmod_lem_138 hX hi (core_arithmetic_eq_lem_17244 V)).1).mono (by tac_step_22))
    ((hS.eqv.polynomial_rings_exists_lem hX).mono (convex_measure_eq_lem_7102 _ _))).1, convex_measure_eq_lem_5090 _ (yo (mvpolyPolyDef_12 X₁ V)), convex_measure_eq_lem_5090 _ (yo X₁)]
  exact ((dist_triangle_right _ _ _).trans (add_le_add h1 h2)).trans (by linarith)

theorem convex_measure_le_of_zmod_lem_158 (matrix_linear_iff_lem_194 : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : towerBound → ZMod q}
    {E' : towerBound → ZMod (p ^ n)} (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X₁ E')) :
    dist (yo (mvpolyPolyDef_12 X₁ fun ω => -(p * core_arithmetic_iff_lem_206 E' ω)) ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j E')
      (yo X₁ ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨h_step_hyp_37522, h_step_hyp_9118, h_step_hyp_25240⟩ := convex_measure_iff_lem_102.1 hu
  obtain ⟨X, E, h_step_hyp_17554, submoduleDef_44, iX, h_step_hyp_43428, h1, h2⟩ := zmod_exists_of_abs_lem h hq hS hP submoduleDef_50 (Z := fun ω => -core_arithmetic_iff_lem_206 E' ω) h_step_hyp_37522
    h_step_hyp_25240 (by tac_step_22) (fun ω => by simpa using abs_zmod_le_lem_14 E' ω) matrix_linear_iff_lem_194
  simp only [mul_neg] at h1
  set D := mvpolyPolyDef_12 E fun ω => -core_arithmetic_iff_lem_206 E' ω with hD
  have convex_measure_eq_lem_1910 := T.convex_measure_le_lem_3974 j hj.le
  have tensorLiouvilleDef_188 := convex_measure_prop_of_zmod_lem_138 (V := fun ω => -core_arithmetic_iff_lem_206 E' ω) submoduleDef_44 h_step_hyp_43428 (by tac_step_22)
  have h_step_hyp_28924 : Indep D (mvpoly_poly_eq_lem_28 X E') :=
    convex_measure_prop_lem_478 (convex_measure_eq_lem_5114 iX (by rw [hD]; tac_step_22)) (convex_measure_eq_lem_5114 tensorLiouvilleDef_188.2 (inj_eq_lem_156 _ _)).symm
  have h_step_hyp_6218 : Indep E (mvpoly_poly_eq_lem_28 X E') :=
    convex_measure_prop_lem_478 (convex_measure_eq_lem_5114 iX (by tac_step_22)) (convex_measure_eq_lem_5114 h_step_hyp_43428 (inj_eq_lem_156 X₁ E')).symm
  have coreArithmeticDef_1968 := (convex_measure_eq_lem_1910.coreArithmeticDef_824 E submoduleDef_44).smul (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam)
  have polynomialRingsDef_480 := (convex_measure_eq_lem_1910.coreArithmeticDef_824 D tensorLiouvilleDef_188.1).smul (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam)
  have artinGaloisDef_1418 := convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv submoduleDef_44 (core_arithmetic_eq_lem_17244 _) (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam)
  have mvpolyPolyDerivDef_68 := convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv tensorLiouvilleDef_188.1 (core_arithmetic_eq_lem_17244 _) (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam)
  have f1 := (convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv h_step_hyp_9118 (core_arithmetic_eq_lem_17244 _) (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam)).mono (inj_eq_lem_156 X₁ E')
  have f2 := (convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv h_step_hyp_9118 (core_arithmetic_eq_lem_17244 _) (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam)).mono (inj_eq_lem_156 X E')
  have fa := (hS.eqv.polynomial_rings_exists_lem (convex_measure_prop_of_zmod_lem_138 (V := fun ω => -(p * core_arithmetic_iff_lem_206 E' ω)) h_step_hyp_37522 h_step_hyp_25240 (by tac_step_22)).1).mono
    (by tac_step_22 : IsConvexMeasureEqPred184 (mvpolyPolyDef_12 X₁ fun ω => -(p * core_arithmetic_iff_lem_206 E' ω)) (mvpoly_poly_eq_lem_28 X₁ E'))
  have fb := (hS.eqv.polynomial_rings_exists_lem h_step_hyp_17554).mono (convex_measure_eq_lem_7102 X E')
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 := (hS.eqv.polynomial_rings_exists_lem h_step_hyp_37522).mono (convex_measure_eq_lem_7102 X₁ E')
  have fl : convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j D ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j E' =
      convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j E ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j E' := by
    rw [← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054,
      ← T.prop_fld_906 j hj.le D E' (matrix_linear_prop_of_lin_indep_zmod_lem_2 tensorLiouvilleDef_188.1 h_step_hyp_9118 (convex_measure_eq_lem_5114 tensorLiouvilleDef_188.2 (inj_eq_lem_156 _ _)))]
    congr 3
    funext ω
    simp [hD, mvpolyPolyDef_12, zmod_le_lem_2]
  have linear_recurrence_eq_lem_486 := core_arithmetic_ne_zero_lem_660 (yo (mvpolyPolyDef_12 X₁ fun ω => -(p * core_arithmetic_iff_lem_206 E' ω)) ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j D)
    (yo X ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j D) (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j E')
  rw [convex_measure_eq_lem_6520 tensorLiouvilleDef_188.2 polynomialRingsDef_480 mvpolyPolyDerivDef_68 fa f1, convex_measure_eq_lem_6520 h_step_hyp_28924 polynomialRingsDef_480 mvpolyPolyDerivDef_68 fb f2, fl] at linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_500 := core_arithmetic_ne_zero_lem_660 (yo X₁ ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j E)
    (yo X ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j E) (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j E')
  rw [convex_measure_eq_lem_6520 h_step_hyp_43428 coreArithmeticDef_1968 artinGaloisDef_1418 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 f1, convex_measure_eq_lem_6520 h_step_hyp_6218 coreArithmeticDef_1968 artinGaloisDef_1418 fb f2] at linear_recurrence_eq_lem_500
  rw [← (convex_measure_eq_lem_3186 h_step_hyp_43428 coreArithmeticDef_1968 artinGaloisDef_1418 (convex_measure_eq_lem_178 fa f1) (convex_measure_eq_lem_178 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 f1)).1, convex_measure_eq_lem_6716 h_step_hyp_43428 coreArithmeticDef_1968 artinGaloisDef_1418 fa f1,
    convex_measure_eq_lem_6716 h_step_hyp_43428 coreArithmeticDef_1968 artinGaloisDef_1418 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 f1]
  exact ((dist_triangle_right _ _ _).trans (add_le_add (linear_recurrence_eq_lem_486.trans h1) (linear_recurrence_eq_lem_500.trans h2))).trans
    (by linarith)

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
