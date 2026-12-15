module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinGaloisNs1858AbsLe1150
public import Proofs.ArtinGalois.ArtinGaloisNs150ArtinGalois244
public import Proofs.ArtinGalois.ArtinGaloisNs1858Matrix10
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois232

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArtinGaloisNs1672.artin_galois_prop_lem_562 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∃ v : R.supp → Fin ArtinGaloisNs846.I → SchemesCurvesNs564.ConvexMeasureNs1294 L, (∀ p b, (R.L' p).IsArtinGaloisExistsPred552 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.card_le_lem_296 p.1) (v p b)) ∧
    ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
      ∀ p ∈ R.card_le_of_mvpoly_poly_lem_20,
        ∑ b, (((R.L' p).A : ℝ) * sumDef_566 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ((R.L' p).convex_measure_ne_zero_lem_166 (v p b)) + (R.L' p).CoreArithmeticNs30 (R.sumDef_126 p.1 p.2 b)) -
            (ArtinGaloisNs846.I + 1) * ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) ≤
          (R.prop_fld_288 p.1).b (R.IsZmodZmodExistsPred8 X) ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨k', mvpoly_poly_eq_lem_1628, hP⟩ := SchemesCurvesNs564.artin_galois_prop_lem_232 hH 3 2
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs1858.artin_galois_le_lem_276 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs1858.matrixLinearDef_20 hH k' β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := ArtinGaloisNs1858.matrixDef_10 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ c₂) (max c₃ mvpoly_poly_eq_lem_1628), fun h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_le_hyp_6298 (le_trans (by omega) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_le_hyp_6298 (le_trans (by omega) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₃, hx₃⟩ := h₃ h_le_hyp_6298 (le_trans (by omega) hc) convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun ArtinGaloisNs846 R hx => ?_⟩
  have hx1 : x₁ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_le_hyp_7894 : (1 : ℝ) ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hT := hx₂ ArtinGaloisNs846 R hx2
  have hT' : ∀ (p : R.supp) (b : Fin ArtinGaloisNs846.I), _ := fun p b => (hT p).2 b
  choose v core_arithmetic_eq_lem_15176 using hT'
  refine ⟨v, fun p b => (core_arithmetic_eq_lem_15176 p b).1, fun X artinGaloisDef_1172 h_ideal_le_hyp_2 p hp => ?_⟩
  haveI := ArtinGaloisNs846.val_fld_724
  obtain ⟨h_step_hyp_39358, hS, hS', hr, hsA, hβ, h_step_hyp_47216, h_eq_hyp_4822⟩ := hx₃ ArtinGaloisNs846 R hx3 p
  have hB := hx₁ ArtinGaloisNs846 R hx1 p hp (v p) (fun b => (core_arithmetic_eq_lem_15176 p b).1) X artinGaloisDef_1172 h_ideal_le_hyp_2
  have h_step_hyp_2238 : (R.L' p).ConvexMeasureSitesNs2 mvpoly_poly_eq_lem_1628 := SchemesCurvesNs564.ConvexMeasureSitesNs2.mono (le_trans (by omega) hc) (R.prop_fld_1178 p.1 p.2)
  have hPc : ∀ k : R.ArtinGaloisNs1844,
      (R.prop_fld_288 p.1).b (R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k))
          ((R.prop_fld_288 p.1).nu_2 ((R.L' p).A • R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).convex_measure_ne_zero_lem_166 (v p (R.absDef_362 k))) ArtinGaloisNs846.q (X k))) -
          (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ ≤
        (R.prop_fld_288 p.1).b (R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k))
          ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)) := fun k =>
    hP (R.L' p) h_step_hyp_2238 R.absDef_362 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q R.q' X artinGaloisDef_1172 (h_step_hyp_39358 X artinGaloisDef_1172 h_ideal_le_hyp_2) (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2)
      (fun b => (R.L' p).convex_measure_ne_zero_lem_166 (v p b)) (ArtinGaloisNs846.card_le_lem_296 p.1) (fun b => (core_arithmetic_eq_lem_15176 p b).1.2.2.2.1) (fun b => (core_arithmetic_eq_lem_15176 p b).2.1)
      hS hS' hr (fun b => (core_arithmetic_eq_lem_15176 p b).2.2.1) hsA hβ _ k ((hT p).1 k)
  have h_coeff_nat_deg_eq_hyp_2 : ∀ b, _ := fun b => (core_arithmetic_eq_lem_15176 p b).2.2.2 X artinGaloisDef_1172 h_ideal_le_hyp_2
  have e1 := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => h_coeff_nat_deg_eq_hyp_2 b)
  have e2 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hPc k)
  have matrix_linear_eq_lem_9940 : ∀ T : Fin ArtinGaloisNs846.I → R.ArtinGaloisNs1844 → ℝ,
      (∑ b, ∑ k ∈ Finset.univ.filter (fun k => R.absDef_362 k = b), T b k) = ∑ k, T (R.absDef_362 k) k := by
    intro T
    rw [← Finset.sum_fiberwise Finset.univ R.absDef_362 (fun k => T (R.absDef_362 k) k)]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun k hk => ?_))
    rw [(Finset.mem_filter.1 hk).2]
  replace e1 := le_trans e1 (le_of_eq (matrix_linear_eq_lem_9940 _))
  beta_reduce at e1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e1 e2
  have h_le_hyp_6580 : 0 ≤ ArtinGaloisNs846.x ^ (-8 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hI : (0 : ℝ) ≤ ArtinGaloisNs846.I := Nat.cast_nonneg _
  have hP0 : 0 ≤ ArtinGaloisNs846.I * (ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ)) := mul_nonneg hI (mul_nonneg h_eq_hyp_4822 h_le_hyp_6580)
  nlinarith [hB, e1, e2, h_step_hyp_47216, hP0, mul_nonneg h_eq_hyp_4822 h_le_hyp_6580]

end ArtinDedekindLSeries
