module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart90
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLePart10
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart38
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart67
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsLePred52
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsLe86

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_1630 (hH : IsExpGaloisExistsPred L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ h_le_hyp_11838 : ℕ, c₂ ≤ h_le_hyp_11838 ∧ ∀ cF : ℕ, h_le_hyp_11838 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
    ∀ sc₂ : CoreArithmeticNs3364, IsArtinGaloisLePred184 w sc sc₂ g c₂ cF →
      Nonempty (ArtinGaloisStruct322 w c sc sc₂ g σ iA artinGaloisDef_970 S q J X V Ps) := by
  obtain ⟨cH, h_le_hyp_11060, h_eq_hyp_6892⟩ := artin_galois_le_lem_2174 hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF => ?_⟩
  obtain ⟨linearRecurrenceDef_38, h_step_hyp_17692⟩ := h_eq_hyp_6892 cF hcF
  obtain ⟨cS, h_mem_hyp_1054⟩ := WittSubspaceNs138.artin_galois_le_lem_1086 (L := L)
  obtain ⟨artinGaloisDef_1328, prop_fld_2202⟩ := WittSubspaceNs138.artin_galois_le_lem_1286 (L := L) cH c₂ cF
  obtain ⟨coreArithmeticDef_2748, h_step_hyp_61688⟩ := WittSubspaceNs138.card_eq_zero_lem_48 (L := L) cH c₂
  obtain ⟨mvpoly_poly_coeff_le_lem_92, h_eq_zero_hyp_128⟩ := WittSubspaceNs138.artin_galois_le_lem_3370 (L := L)
  refine ⟨max (max linearRecurrenceDef_38 cS) (max artinGaloisDef_1328 (max coreArithmeticDef_2748 mvpoly_poly_coeff_le_lem_92)), ?_⟩
  intro c hc w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s hyp sc₂ core_arithmetic_prop_lem_2620
  classical
  obtain ⟨sc₁, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_5496⟩ :=
    h_step_hyp_17692 c (by omega) w sc sc₂ g hyp.exp_eventually_lem_18 hyp.eta core_arithmetic_prop_lem_2620
  have coeff_ne_zero_of_val_lem := h_mem_hyp_1054 c (by omega) w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp
  haveI h_step_hyp_28710 : ∀ γ : ArtinGaloisStruct538 κ Ps sc.n, NeZero (absDef_88 (Ps := Ps) g sc.T sc.n q γ) := fun γ => ⟨coeff_ne_zero_of_val_lem γ⟩
  obtain ⟨witt_fld, h_step_hyp_16390, h_tot_deg_le_hyp_18, Z, prop_fld_274, hu, hinl, h_eq_hyp_9734, h_poly_hyp_12⟩ :=
    WittSubspaceNs138.artin_galois_prop_lem_200 w g sc.T sc.n Ps q X V hyp.deriv_norm_eventually_lem
  obtain ⟨ArtinGaloisNs1316, h_step_hyp_40686, h_eq_hyp_1210, h_step_hyp_11278⟩ :=
    prop_fld_2202 c (by omega) w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp sc₂ core_arithmetic_prop_lem_2620 sc₁ h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_5496 h_step_hyp_28710
  have h_step_hyp_25760 : MatrixLinearNs1134 (fun t γ => prop_fld_274 γ t) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_poly_hyp_12
  have hunif : ∀ γ, MatrixLinearNs1134 (prop_fld_274 γ) := (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316.mp h_step_hyp_25760).1
  obtain ⟨hsplit, h_step_hyp_29020, h_step_hyp_55430, -⟩ := WittSubspaceNs138.ConvexMeasureNs1988.artin_galois_eq_lem_5960 ArtinGaloisNs1316 prop_fld_274 h_step_hyp_25760
  have hfix := WittSubspaceNs138.ConvexMeasureNs1988.artin_galois_prop_lem_2048 ArtinGaloisNs1316 prop_fld_274 h_step_hyp_25760 Z h_eq_hyp_9734
  choose y hy hy' using fun x => h_step_hyp_11278 x (prop_fld_274 (Sum.inr x)) (hunif (Sum.inr x))
  have h_mem_hyp_4102 : (core_arithmetic_prop_lem_1546 Finset.univ fun i => ArtinGaloisNs1316.part (Sum.inr i) (prop_fld_274 (Sum.inr i))) =
      core_arithmetic_prop_lem_1546 Finset.univ fun i => core_arithmetic_prop_lem_1546 Finset.univ (y i) := by
    congr 1
    funext i
    exact hy i
  obtain ⟨hcard, h_step_hyp_3898⟩ := h_eq_zero_hyp_128 c (by omega) w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp
  have h_step_hyp_1224 := h_step_hyp_61688 c (by omega) w sc sc₂ g cF y hyp.exp_eventually_lem_18 core_arithmetic_prop_lem_2620 hcard (fun i τ' => by
    rcases hy' i τ' with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h4 ▸ h.2⟩)
  have h_eq_hyp_5332 : (core_arithmetic_prop_lem_1546 Finset.univ fun α => ArtinGaloisNs1316.part (Sum.inl α) (prop_fld_274 (Sum.inl α))) = w.artinGaloisDef_958 J X := by
    unfold CombinatoricsGraphNs232.artinGaloisDef_958
    congr 1
    funext α
    rw [hinl α]
    exact h_step_hyp_40686 α (X α)
  have hsq : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun i => ArtinGaloisNs1316.part (Sum.inr i) (prop_fld_274 (Sum.inr i))) ^ 2 ≤ (sc.T ^ 4) ^ 2 := by
    rw [h_step_hyp_55430]
    calc ∑ i, norm_integral_eq_of_measurable_lem (ArtinGaloisNs1316.part (Sum.inr i) (prop_fld_274 (Sum.inr i))) ^ 2
        ≤ ∑ _i : Ps × κ × Fin (2 * sc.n + 1),
            (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) := by
          apply Finset.sum_le_sum
          intro i _
          have := ArtinGaloisNs1316.finrank_abs_zmod_eq_lem (Sum.inr i) (prop_fld_274 (Sum.inr i)) (hunif (Sum.inr i))
          rwa [core_arithmetic_prop_lem_2620.1.2.1, core_arithmetic_prop_lem_2620.1.2.2.2.1] at this
      _ = (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) *
            (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 8 := h_step_hyp_3898
      _ = (sc.T ^ 4) ^ 2 := by ring
  have val_fld_1524 : 0 ≤ sc.T ^ 4 := by have := sc.artin_galois_le_lem_1846; positivity
  refine ⟨{
    witt_fld := witt_fld
    Z := Z
    deriv_norm_eventually_lem := hu
    MatrixLinearNs1282 := (core_arithmetic_prop_lem_1546 Finset.univ fun i => ArtinGaloisNs1316.part (Sum.inr i) (prop_fld_274 (Sum.inr i)))
    coreArithmeticDef_824 := h_step_hyp_29020
    fix := hfix
    abs_le_lem_2132 := ?_
    approx := h_mem_hyp_4102 ▸ h_step_hyp_1224
    prop_fld_274 := prop_fld_274
    prop_fld_1042 := hinl
    h_exists_hyp_306 := h_eq_hyp_9734
    val_fld_5478 := h_poly_hyp_12
    Λ := ArtinGaloisNs1316
    witt_eq_of_prime_lem_20 := ?_
    artin_galois_le_lem_314 := h_eq_hyp_1210 }⟩
  · by_contra hlt
    push_neg at hlt
    nlinarith [hsq, hlt, val_fld_1524]
  · rw [hsplit, h_eq_hyp_5332]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
