module
public import Proofs.PolynomialRings.PolynomialRingsNs806PolynomialRings614

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs806

open MvPolynomial MatrixLinearNs24 Matrix Arithmetic2.MatrixLinearNs88 CoreArithmeticNs758

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : MatrixLinearNs1642 R K g}
  {k : Type} [Field k] {ρ : F.MatrixLinearNs112 k}

theorem polynomial_rings_prop_of_prod_lem_10 [CharZero K] [Fintype (MatrixLinearNs738 ρ)] (h₁ : InjStruct24)
    (h₂ : IsSubmoduleExistsPred74) (h₃ : PolynomialRingsStruct238) (h₄ : PolynomialRingsStruct106) (h₅ : PolynomialRingsStruct52)
    (h₆ : PolynomialRingsStruct76) (hg : 0 < g)
    (G : MatrixLinearNs2852 ρ (∏ a : MatrixLinearNs738 ρ, a.matrixLinearDef_1130) (FractionRing ρ.Red))
    (h0 : ∏ a : MatrixLinearNs738 ρ, a.matrixLinearDef_1130 ≠ 0) : ∃ Γ : G.convexMeasureDef_26.schemesCurvesDef_320.DegDegStruct,
      (letI := G.algebra; IsDegIffPred4 (𝒟 := G.schemesCurvesDef_320) Γ) ∧
      (∀ f i, algebraMap R (matrixLinearDef_4 K _) (F.frame f i) ∈ Γ.val_fld_1308 1) ∧
        ∀ t, Nonempty (G.convexMeasureDef_26.MatrixLinearNs2736 Γ t) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, F.scale (algebraMap R K (∏ a : MatrixLinearNs738 ρ, a.matrixLinearDef_1130)) =
      2 ^ e * algebraMap R K (∏ a : MatrixLinearNs738 ρ, a.matrixLinearDef_1130) := by
    refine Finset.prod_induction _ (fun r => ∃ e : ℕ,
      F.scale (algebraMap R K r) = 2 ^ e * algebraMap R K r) ?_ ⟨0, by simp⟩ fun a _ => ?_
    · rintro a b ⟨d, hd⟩ ⟨e, he⟩
      exact ⟨d + e, by rw [map_mul, map_mul, hd, he]; ring⟩
    · obtain ⟨d, hd⟩ := F.prop_fld_80 a.1.1
      refine ⟨d + (F.val_fld_3212 + g * F.val_fld_4926), ?_⟩
      rw [MatrixLinearNs738.matrixLinearDef_1130, map_mul, map_mul, hd, (h₆ R K g F _ G.patch).1]
      ring
  let := G.algebra
  have := (h₁ R K F.injective _ h0).1
  obtain ⟨Γ, hΓ⟩ := h₅ R K g F _ _ G.patch G.schemesCurvesDef_320 _ e he G.standard
  exact ⟨Γ, hΓ, fun f i => (hΓ.1 1 _).2 (by rw [zpow_one]; exact F.prop_fld_1590 f i),
    matrix_linear_prop_lem_140 h₁ h₂ h₃ h₄ hg G h0 Γ hΓ⟩

theorem polynomial_rings_prop_lem_1026 (h₁ : InjStruct24) (h₂ : InjStruct22) (h₃ : PolynomialRingsStruct88)
    (h₄ : PolynomialRingsStruct230) (h₅ : PolynomialRingsStruct98) (h₆ : IsSubmoduleExistsPred74)
    (h₇ : PolynomialRingsStruct238) (h₈ : PolynomialRingsStruct106) (h₉ : IdealStruct22) (h₁₀ : MatrixLinearStruct248)
    (h₁₁ : MatrixLinearStruct134) (h₁₂ : MatrixLinearStruct272) (h₁₃ : PolynomialRingsStruct52) (h_step_hyp_2970 : PolynomialRingsStruct76)
    (c₁ : IsPolynomialRingsExistsPred258) (c₂ : IsPolynomialRingsEqPred804) (c₃ : IsPolynomialRingsEqPred1196) :
    MatrixLinearNs2836.PolynomialRingsNs806 := by
  intro R K E Θ _ _ _ _ _ _ g hg F ι Λ k _ ρ ⟨i₀⟩ h_step_hyp_50852
  classical
  obtain ⟨E₀, h_step_hyp_40588⟩ := matrix_det_ne_zero_of_lin_indep_lem_8 h₉ ρ.red i₀ (ρ.prop_fld_1772 i₀)
  let H : R := ∏ a : MatrixLinearNs738 ρ, a.matrixLinearDef_1130
  have hH : ρ.red H ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => a.matrix_linear_exists_lem_250
  have h_ne_zero_hyp_280 : H ≠ 0 := fun h => hH (by rw [h, map_zero])
  have hunit : ∀ w : ρ.Red, w ≠ 0 → IsUnit (algebraMap ρ.Red (FractionRing ρ.Red) w) :=
    fun w hw => IsUnit.mk0 _ (by simpa using hw)
  have hdvd : ∀ a : MatrixLinearNs738 ρ, a.matrixLinearDef_1130 ∣ H :=
    fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  obtain ⟨G⟩ := h₂ R K g F k ρ i₀ E₀ H (FractionRing ρ.Red) (AlgHom.id _ _) Function.injective_id
    (hdvd ⟨(i₀, E₀), h_step_hyp_40588⟩) (hunit _ hH)
  obtain ⟨Loc, _, _, _, _, _⟩ : ∃ (Loc : MatrixLinearNs738 ρ → Type) (_ : ∀ a, CommRing (Loc a))
      (_ : ∀ a, Algebra ρ.Red (Loc a)) (_ : ∀ a, Algebra k (Loc a))
      (_ : ∀ a, IsScalarTower k ρ.Red (Loc a)),
      ∀ a, IsLocalization.Away (ρ.red a.matrixLinearDef_1130) (Loc a) :=
    ⟨fun a => Localization.Away (ρ.red a.matrixLinearDef_1130), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  let j : ∀ a : MatrixLinearNs738 ρ, Loc a →ₐ[ρ.Red] FractionRing ρ.Red :=
    fun a => ⟨IsLocalization.Away.lift (ρ.red a.matrixLinearDef_1130) (hunit _ a.matrix_linear_exists_lem_250),
      IsLocalization.Away.lift_eq _ _⟩
  have hj : ∀ a, Function.Injective (j a) := fun a =>
    (IsLocalization.lift_injective_iff _).2 fun x y => by
      rw [(IsFractionRing.injective ρ.Red (FractionRing ρ.Red)).eq_iff,
        (IsLocalization.injective (Loc a)
          (powers_le_nonZeroDivisors_of_noZeroDivisors a.matrix_linear_exists_lem_250)).eq_iff]
  have hP := fun a : MatrixLinearNs738 ρ => h₂ R K g F k ρ a.1.1 a.1.2 a.matrixLinearDef_1130 _ (j a) (hj a) dvd_rfl
    (IsLocalization.Away.algebraMap_isUnit (ρ.red a.matrixLinearDef_1130))
  have P := fun a => (hP a).some
  choose res hres using fun a => matrix_linear_eq_of_inj_lem_22 h₁ h₃ h₄ h₅ hg (P a) G (j a) (hj a) h_ne_zero_hyp_280
    (hdvd a)
  obtain ⟨Γ, h_step_hyp_44854, hΓ, hs⟩ := polynomial_rings_prop_of_prod_lem_10 h₁ h₆ h₇ h₈ h₁₃ h_step_hyp_2970 hg G h_ne_zero_hyp_280
  have h_exists_hyp_150 : ∃ o, F.den o ∣ H := ⟨i₀, (dvd_mul_right _ _).trans (hdvd ⟨(i₀, E₀), h_step_hyp_40588⟩)⟩
  have h_step_hyp_12694 : ∀ a : MatrixLinearNs738 ρ, ∃ o, F.den o ∣ a.matrixLinearDef_1130 := fun a => ⟨a.1.1, dvd_mul_right _ _⟩
  have h_eq_hyp_1090 : ∀ a : MatrixLinearNs738 ρ, a.matrixLinearDef_1130 ≠ 0 := fun a h => a.matrix_linear_exists_lem_250 (by rw [h, map_zero])
  obtain ⟨cG, polyCoeffSumDef_2⟩ := c₁ R K E Θ g F ι Λ k ρ H _ G hg h_ne_zero_hyp_280 h_exists_hyp_150 h_step_hyp_50852
  choose mvpoly_poly_eq_lem_1628 h_step_hyp_54798 using fun a => c₁ R K E Θ g F ι Λ k ρ a.matrixLinearDef_1130 _ (P a) hg (h_eq_hyp_1090 a) (h_step_hyp_12694 a) h_step_hyp_50852
  have hex : ∀ z : FractionRing ρ.Red, (∀ a, ∃ w, (res a).mvpolyPolySuppDef_80 w = z) →
      ∃ w, G.convexMeasureDef_26.coord w = z := fun z hz => h₁₀ R K g F k ρ _ z fun i E hE => by
    obtain ⟨w, rfl⟩ := hz ⟨(i, E), hE⟩
    obtain ⟨n, v, core_arithmetic_eq_lem_15176⟩ := IsLocalization.Away.surj (ρ.red (MatrixLinearNs738.matrixLinearDef_1130 ⟨(i, E), hE⟩)) w
    refine ⟨n, v, ?_⟩
    have := congrArg (j ⟨(i, E), hE⟩) core_arithmetic_eq_lem_15176
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, mul_comm] at this
    rw [hres]
    exact this
  let 𝒜 : MatrixLinearNs52 (F.matrixLinearDef_604 ρ) := {
    Gen := FractionRing ρ.Red
    Index := MatrixLinearNs738 ρ
    Loc := Loc
    gen := G.convexMeasureDef_26
    loc := fun a => (P a).convexMeasureDef_26
    res := res
    inj_prop_lem_228 := IsFractionRing.injective ρ.Red _
    convex_measure_eq_lem_4896 := hex
    prop_fld_2212 := fun f => hunit _ (ρ.prop_fld_944 f)
    split := fun a => (P a).split h₁₁
    schemesCurvesDef_280 := Γ
    prop_fld_64 := hΓ
    matrixLinearDef_136 := fun t => (hs t).some }
  have hcov : WittSubspaceStruct260 𝒜 Λ := {
    gen := cG
    loc := mvpoly_poly_eq_lem_1628
    res := fun a e => by
      change (res a).matrix *ᵥ _ = _
      rw [polyCoeffSumDef_2, h_step_hyp_54798 a]
      exact c₂ R K E g F ι k ρ _ _ _ _ (P a) G (res a) e
    matrixLinearDef_136 := fun t e => by
      change ((hs t).some).matrix *ᵥ _ = _
      rw [polyCoeffSumDef_2]
      exact c₃ R K E g F ι k ρ H G Γ h_step_hyp_44854 h_step_hyp_50852.1 t (hs t).some e }
  refine ⟨𝒜, ⟨hcov⟩, ?_, ?_⟩
  · intro A _ x i E hx hE
    refine ⟨Set.univ, Ideal.span_univ, fun c _ => ?_⟩
    let a : MatrixLinearNs738 ρ := ⟨(i, E), hE⟩
    have ha : IsUnit (x (ρ.red a.matrixLinearDef_1130)) := hx
    obtain ⟨y, hy⟩ := matrix_linear_eq_lem_12788 (Loc a) ((algebraMap A (Localization.Away c)).comp x)
      (ρ.red a.matrixLinearDef_1130) (by rw [RingHom.comp_apply]; exact ha.map _)
    exact ⟨a, y, hy⟩
  · intro A _ x i hx
    obtain ⟨E, hE⟩ := matrix_det_ne_zero_of_lin_indep_lem_8 h₉ (x.comp ρ.red) i hx
    let a : MatrixLinearNs738 ρ := ⟨(i, E), fun h => hE (by rw [RingHom.comp_apply, h, map_zero])⟩
    have ha : IsUnit (x (ρ.red a.matrixLinearDef_1130)) := IsUnit.mk0 _ (by
      rw [MatrixLinearNs738.matrixLinearDef_1130, map_mul, map_mul]
      exact mul_ne_zero hx hE)
    obtain ⟨y, hy⟩ := matrix_linear_eq_lem_12788 (Loc a) x _ ha
    exact ⟨a, y, hy, (P a).lin_indep_eq_lem h₁₂ y⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs806
