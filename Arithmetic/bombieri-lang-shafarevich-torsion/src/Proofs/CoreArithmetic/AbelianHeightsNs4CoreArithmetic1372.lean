import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.ComplexAnalytic.KAnalyticEqDiff

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix PolynomialRingsNs1366

namespace ConvexMeasureNs1498

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {Y : PolynomialRingsNs1366 g' k' Γ}
  {φ : Hom Y X}

theorem core_arithmetic_prop_lem_1372 (hφ : φ.CoreArithmeticNs222) {q : ℕ} {F : V (Fin g) → ℂ}
    (hF : MatrixLinearNs1424 X.Ω X.lattice q F) : MatrixLinearNs1424 Y.Ω Y.lattice q (F ∘ φ.real) := by
  obtain ⟨N, hN⟩ := φ.linear
  refine ⟨?_, fun l hl => funext fun a => ?_⟩
  · have h := ComplexAnalyticNs154.sum_prod_mem_of_mvpoly_poly_lem Y.absDef_314 (α := Unit) (W := fun _ => X.Ω) (fun _ => X.absDef_314) (l := fun _ => (q : ℝ))
      (G := fun _ => F) (fun _ => hF.1) (fun _ => φ.real) (fun _ => N) (fun _ a => hN a) (k := (q : ℝ))
      (fun a b => by simp [hφ.isometry a b])
    convert h using 1
    funext a
    simp
  · have e := congrFun (hF.2 _ (φ.lattice l hl)) (φ.real a)
    simp only [mvpoly_poly_eq_lem_4, Function.comp_apply, map_add] at e ⊢
    rw [← hφ.isometry (linear_recurrence_eq_of_computable_lem l) a, φ.prop_fld_2090]
    exact e

theorem core_arithmetic_prop_lem_2634 {σ : Γ} {n : ℕ} {a a' : PolynomialRingsStruct384 (Fin g')} (h : ConvexMeasureNs1152 (Y.action σ) n a a') :
    ConvexMeasureNs1152 (X.action σ) n (φ.nat_deg_ne_zero_of_coeff_lem a) (φ.nat_deg_ne_zero_of_coeff_lem a') := by
  unfold ConvexMeasureNs1152
  rw [← map_smul, ← map_smul]
  exact φ.action σ _ _ h

theorem core_arithmetic_prop_lem_3444 {σ : Γ} {F F' : V (Fin g) → ℂ} (h : CoreArithmeticNs1308 σ.1 (X.action σ) F F') :
    CoreArithmeticNs1308 σ.1 (Y.action σ) (F ∘ φ.real) (F' ∘ φ.real) := by
  intro a
  obtain ⟨n, n₀, hn⟩ := h (φ.nat_deg_ne_zero_of_coeff_lem a)
  refine ⟨n, n₀, fun a' m => ?_⟩
  simp only [Function.comp_apply, φ.prop_fld_2090]
  exact hn _ (core_arithmetic_prop_lem_2634 m)

theorem polynomial_rings_eq_lem_6800 (hφ : φ.CoreArithmeticNs222) {σ : Γ} {b b' : V (Fin g')} (h : Y.IsArtinGaloisExistsPred326 σ b b') :
    X.IsArtinGaloisExistsPred326 σ (φ.real b) (φ.real b') := by
  intro r r₀ hr
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := h r r₀ hr
  exact ⟨κ, inf_place_fld_8, fun F F' hF hF' c =>
    hκ _ _ (core_arithmetic_prop_lem_1372 hφ hF) (core_arithmetic_prop_lem_1372 hφ hF') (core_arithmetic_prop_lem_3444 c)⟩

private theorem core_arithmetic_eq_lem_4496 (x : V (Fin g')) (i : Fin g') :
    sym (linear_recurrence_eq_of_computable_lem ((Pi.single i 1, 0) : PolynomialRingsStruct384 (Fin g'))) x = x.2 i := by
  simp [sym, linear_recurrence_eq_of_computable_lem, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

private theorem core_arithmetic_eq_lem_6480 (x : V (Fin g')) (i : Fin g') :
    sym (linear_recurrence_eq_of_computable_lem ((0, Pi.single i 1) : PolynomialRingsStruct384 (Fin g'))) x = -x.1 i := by
  simp [sym, linear_recurrence_eq_of_computable_lem, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

theorem core_arithmetic_mem_lem_122 (hφ : φ.CoreArithmeticNs222) {x : V (Fin g')} (h : φ.real x ∈ X.matrixMatrixDef_12) :
    x ∈ Y.matrixMatrixDef_12 := by
  obtain ⟨l, hl, e⟩ := (PolynomialRingsNs1366.matrix_iff_lem_8 (X := X)).1 h
  have key (a : PolynomialRingsStruct384 (Fin g')) : sym (linear_recurrence_eq_of_computable_lem a) x = IsMatrixSumEqPred2 (φ.nat_deg_ne_zero_of_coeff_lem a) l := by
    rw [← hφ.isometry, φ.prop_fld_2090, ← e, core_arithmetic_eq_lem_15624]
  obtain ⟨m, hm⟩ : ∃ m : PolynomialRingsStruct384 (Fin g'), linear_recurrence_eq_of_computable_lem m = x := by
    refine ⟨(fun i => -IsMatrixSumEqPred2 (φ.nat_deg_ne_zero_of_coeff_lem (0, Pi.single i 1)) l, fun i => IsMatrixSumEqPred2 (φ.nat_deg_ne_zero_of_coeff_lem (Pi.single i 1, 0)) l), ?_⟩
    ext i
    · simp only [linear_recurrence_eq_of_computable_lem, Rat.cast_neg]
      rw [← key, core_arithmetic_eq_lem_6480, neg_neg]
    · simp only [linear_recurrence_eq_of_computable_lem]
      rw [← key, core_arithmetic_eq_lem_4496]
  refine (PolynomialRingsNs1366.matrix_iff_lem_8 (X := Y)).2 ⟨m, hφ.reflects m ?_, hm⟩
  have : linear_recurrence_eq_of_computable_lem (φ.nat_deg_ne_zero_of_coeff_lem m) = linear_recurrence_eq_of_computable_lem l := by rw [← φ.prop_fld_2090, hm, e]
  rw [inj_eq_lem_148 this]
  exact hl

theorem core_arithmetic_iff_lem_322 (ex : PolynomialRingsNs180) (un : MatrixLinearNs1326) (hφ : φ.CoreArithmeticNs222) {b : V (Fin g')} :
    X.ConvexMeasureFixedNs (φ.real b) ↔ Y.ConvexMeasureFixedNs b := by
  refine ⟨fun h σ => ?_, fun h σ => polynomial_rings_eq_lem_6800 hφ (h σ)⟩
  obtain ⟨b', hb'⟩ := ex _ _ _ Y σ b
  have hX : φ.real b - φ.real b' ∈ X.matrixMatrixDef_12 :=
    ((un _ _ _ X σ).1 _ _ _ _ (polynomial_rings_eq_lem_6800 hφ hb') (by rw [sub_self]; exact zero_mem _)).1 (h σ)
  have hY : b - b' ∈ Y.matrixMatrixDef_12 := core_arithmetic_mem_lem_122 hφ (by rwa [map_sub])
  exact ((un _ _ _ Y σ).1 _ _ _ _ hb' (by rw [sub_self]; exact zero_mem _)).2 hY

theorem core_arithmetic_eq_lem_19622 (hφ : φ.CoreArithmeticNs222) {r : ℕ} {ι : Type} {F : ι → V (Fin g) → ℂ}
    (h : X.MatrixLinearNs2140 r F) : Y.MatrixLinearNs2140 r fun l => F l ∘ φ.real := by
  obtain ⟨r₀, coreArithmeticDef_1504, form, H, hH, polynomial_rings_prop_lem_2038⟩ := h
  refine ⟨r₀, coreArithmeticDef_1504, fun l => core_arithmetic_prop_lem_1372 hφ (form l), ⟨H, hH, fun σ hσ => ?_⟩⟩
  obtain ⟨d, d₀, hd⟩ := polynomial_rings_prop_lem_2038 σ hσ
  exact ⟨d, d₀, fun l => core_arithmetic_prop_lem_3444 (hd l)⟩

theorem core_arithmetic_iff_lem_616 {ι : Type} {F : ι → V (Fin g) → ℂ} {b : V (Fin g')} {η : ℝ} :
    IsLogHeightFinrankMatrixEventuallyPred (fun l => F l ∘ φ.real) b η ↔ IsLogHeightFinrankMatrixEventuallyPred F (φ.real b) η := by
  simp only [IsLogHeightFinrankMatrixEventuallyPred, Function.comp_apply, map_nsmul]

theorem core_arithmetic_iff_lem_856 (mvpoly_poly_le_of_submodule_lem : CoreArithmeticNs3852) (finrank_exists_lem_34 : AbelianHeightsNs248) (hφ : φ.CoreArithmeticNs222) (i₀ : Γ.index ≠ 0)
    {b : V (Fin g')} (hb : Y.ConvexMeasureFixedNs b) (η : ℝ) : X.AbelianHeightsNs536 (φ.real b) η ↔ Y.AbelianHeightsNs536 b η := by
  refine ⟨fun h => ?_, fun h => ⟨h.1, fun r ι _ F hF => core_arithmetic_iff_lem_616.1 (h.2 r ι _ (core_arithmetic_eq_lem_19622 hφ hF))⟩⟩
  obtain ⟨rat, zero, -⟩ := mvpoly_poly_le_of_submodule_lem _ _ _ X 2 two_ne_zero even_two
  refine (finrank_exists_lem_34 _ _ _ Y b η hb).1 2 (MatrixLinearNs1568 (Fin g) 2) (fun l => matrixDef_834 2 X.Ω l ∘ φ.real) i₀
    (core_arithmetic_eq_lem_19622 hφ rat) (fun x => zero (φ.real x)) ?_
  exact core_arithmetic_iff_lem_616.2 (h.2 2 _ _ rat)

end ConvexMeasureNs1498

theorem abelian_heights_exists_lem_2 : PolynomialRingsNs180 → MatrixLinearNs1326 → CoreArithmeticNs3852 → AbelianHeightsNs248 → ConvexMeasureNs1498 := by
  intro ex un mvpoly_poly_le_of_submodule_lem finrank_exists_lem_34 g k Γ X g' k' Y φ b hφ
  exact ⟨ConvexMeasureNs1498.core_arithmetic_iff_lem_322 ex un hφ, fun i₀ hb η => ConvexMeasureNs1498.core_arithmetic_iff_lem_856 mvpoly_poly_le_of_submodule_lem finrank_exists_lem_34 hφ i₀ hb η⟩

end CoreArithmeticNs2522.AbelianHeightsNs4
