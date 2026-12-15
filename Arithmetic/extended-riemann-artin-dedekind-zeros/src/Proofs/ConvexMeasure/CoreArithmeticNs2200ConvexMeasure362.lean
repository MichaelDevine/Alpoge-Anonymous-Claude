module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs1482LogCardZmod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

private def convexMeasureDef_362 (f : ℝ≥0 → ℝ≥0) (P : AbelianHeightsNs136) : AbelianHeightsNs136 := fun j k => f (P j k)

private theorem convex_measure_eq_lem_3464 {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) (P : AbelianHeightsNs136) (h η : ℝ) :
    (convexMeasureDef_362 f P).convex_measure_eq_lem_2594 h η = fun j μ => f (P.convex_measure_eq_lem_2594 h η j μ) := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, convexMeasureDef_362]; split_ifs <;> simp [hf]

private def convexMeasureDef_706 {σ : Type} (κ : ℝ≥0) (P : σ → AbelianHeightsNs136) (α : σ) : AbelianHeightsNs136 :=
  convexMeasureDef_362 (fun x => (1 / 2 : ℝ≥0) * (x + κ * x)) (P α)

private theorem convex_measure_eq_lem_6216 {σ : Type} (κ : ℝ≥0) (P : σ → AbelianHeightsNs136) (α : σ) (h η : ℝ) :
    (convexMeasureDef_692 κ P α).convex_measure_eq_lem_2594 h η = κ • (P α).convex_measure_eq_lem_2594 h η := by
  have e := convex_measure_eq_lem_3464 (f := fun x => κ * x) (by simp) (P α) h η
  funext j μ
  show (convexMeasureDef_362 (fun x => κ * x) (P α)).convex_measure_eq_lem_2594 h η j μ = κ * (P α).convex_measure_eq_lem_2594 h η j μ
  rw [e]

private theorem convex_measure_eq_lem_3332 {σ : Type} (κ : ℝ≥0) (P : σ → AbelianHeightsNs136) (α : σ) (h η : ℝ) :
    (convexMeasureDef_706 κ P α).convex_measure_eq_lem_2594 h η = (1 / 2 : ℝ≥0) • ((P α).convex_measure_eq_lem_2594 h η + (convexMeasureDef_692 κ P α).convex_measure_eq_lem_2594 h η) := by
  rw [convex_measure_eq_lem_6216]
  funext j μ
  simp only [convexMeasureDef_706, convexMeasureDef_362, AbelianHeightsNs136.convex_measure_eq_lem_2594, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem convex_measure_prop_lem_1682 {σ : Type} {κ : ℝ≥0} {P : σ → AbelianHeightsNs136} {α : σ} {m : ℕ} {k₀ k₁ : ℤ}
    (hP : (P α).ConvexMeasureSitesNs2 m k₀ k₁) (hκ : (convexMeasureDef_692 κ P α).ConvexMeasureSitesNs2 m k₀ k₁) : (convexMeasureDef_706 κ P α).ConvexMeasureSitesNs2 m k₀ k₁ := by
  obtain ⟨ha, hl, hz, hs⟩ := hP
  obtain ⟨ha', hl', -, -⟩ := hκ
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => hs j k fun h0 => coeff_ne_zero_of_val_lem ?_⟩
  · simp only [convexMeasureDef_706, convexMeasureDef_362]
    exact mul_le_mul_of_nonneg_left (add_le_add (ha k hab) (ha' k hab)) zero_le
  · simp only [convexMeasureDef_706, convexMeasureDef_362]
    calc (1 / 2 : ℝ≥0) * (P α j k + κ * P α j k) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add (hl j k) (hl' j k)) zero_le
      _ = 1 := by norm_num
  · simp [convexMeasureDef_706, convexMeasureDef_362, hz j k hj]
  · simp [convexMeasureDef_706, convexMeasureDef_362, h0]

private theorem convex_measure_prop_of_log_lem_54 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q Q : ℕ} [NeZero q] [NeZero Q]
    {a b mm : ℕ → ℝ → ℝ≥0} {c : ℝ≥0} (hb : b = c • a) (hm : mm = (1 / 2 : ℝ≥0) • (a + b))
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc)
    (CoreArithmeticNs896 : w.ConvexMeasureNs1206 sc Q a) (IsAnalyticDetDerivLePred : w.ConvexMeasureNs1206 sc Q b) (MatrixLinearNs1444 : w.ConvexMeasureNs1206 sc Q mm) {h_step_hyp_55514 : ZmodLogZmodStruct w sc q mm}
    (h_step_hyp_7920 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_55514) {h_step_hyp_52278 : ZmodLogZmodStruct w sc q a} {h_step_hyp_9794 : ZmodLogZmodStruct w sc q b} (ha : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_52278)
    (hb' : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_9794) : MatrixLinearExpansionNs (ConvexMeasureNs1988.smul c h_step_hyp_52278.toConvexMeasureNs1988) h_step_hyp_9794.toConvexMeasureNs1988 ((1 + c) * ConvexMeasureNs1482.tendstoDef sc 2) := by
  subst hm; subst hb
  exact ArtinDedekindLSeries.ConvexMeasureNs1482.convex_measure_prop_of_log_lem_18 c hQ h_step_hyp_55370 hT CoreArithmeticNs896 IsAnalyticDetDerivLePred MatrixLinearNs1444 h_step_hyp_7920 ha hb'

private theorem convex_measure_le_lem_3712 {sc : CoreArithmeticNs3364} {κ : ℝ≥0} (hT : 1 ≤ sc.T)
    (hκ : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ)) {k : ℕ} (hk : k ≤ 2) :
    (1 + (κ : ℝ)) * ConvexMeasureNs1482.tendstoDef sc k ≤ o₁ sc := by
  have val_fld_2864 : 0 < sc.T := by linarith
  have he : 0 ≤ ConvexMeasureNs1482.tendstoDef sc k := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have hp : (1 / 3 : ℝ) ^ 2 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h2 : (1 / 3 : ℝ) ^ 2 = 1 / 9 := by norm_num
  have h5 : (1 / 3 : ℝ) ^ 5 = 1 / 243 := by norm_num
  calc (1 + (κ : ℝ)) * ConvexMeasureNs1482.tendstoDef sc k ≤ sc.T ^ (1 / 100 : ℝ) * ConvexMeasureNs1482.tendstoDef sc k :=
        mul_le_mul_of_nonneg_right hκ he
    _ = sc.T ^ ((1 / 100 : ℝ) + -((1 / 3 : ℝ) ^ k)) := by unfold ConvexMeasureNs1482.tendstoDef; rw [Real.rpow_add val_fld_2864]
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
    _ = o₁ sc := rfl

private def IsExpLtPred8 (x : ℝ) : ℕ := ⌈Real.exp x⌉₊

private theorem log_exp_le_lem_4 (x : ℝ) : 0 < IsExpLtPred8 x := Nat.ceil_pos.mpr (Real.exp_pos x)

private theorem log_le_lem_78 (x : ℝ) : x ≤ Real.log (IsExpLtPred8 x) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast log_exp_le_lem_4 x)]
  exact Nat.le_ceil _

private theorem log_exp_le_lem_56 {x : ℝ} (hx : 0 ≤ x) : Real.log (IsExpLtPred8 x) ≤ x + 1 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast log_exp_le_lem_4 x), Real.exp_add]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : ((IsExpLtPred8 x : ℕ) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

theorem convex_measure_eq_lem_5404 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → AbelianHeightsNs136} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_hyp_30626 : ℝ}
    (κ : ℝ≥0),
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, (convexMeasureDef_692 κ P α).ConvexMeasureSitesNs2 m k₀ k₁) → (κ : ℝ) ≤ S₁ → 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → 1 ≤ Fintype.card σ →
    ∀ s : AbelianHeightsNs16 w sc h η P q D R o ε,
      ∃ s' : AbelianHeightsNs16 w sc h η (convexMeasureDef_692 κ P) q (κ * D + S₁ ^ 6 * Real.log S) (κ * R + h_step_hyp_30626) (κ * o + h_step_hyp_30626)
          (κ * ε + o₁ sc),
        s'.y = s.y.smul κ ∧ ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) s.y lo U δ →
          ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 κ P)) s'.y lo (U - 10 * Real.log sc.T) (κ * δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_hyp_30626 κ hT _ hS hP deriv_card_coeff_prop_lem hz matrix_linear_eq_lem_13028 hcz hr hR h_le_hyp_8990 hD h_mem_hyp_3974
    hlo _ h_lt_hyp_20 h_step_hyp_54572 h_step_hyp_47196 h_le_hyp_8556 _ s
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_log_height_hyp_12 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le val_fld_2864]
    have h3 : (3 : ℝ) ≤ 10 ^ 5000 :=
      le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h_eq_hyp_9622 : (3 : ℝ) ≤ sc.T := h3.trans hT.1
    linarith [Real.exp_one_lt_d9]
  have polynomial_rings_eq_lem_774 : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have h_log_hyp_70 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_mem_hyp_3974 α]
  have h_step_hyp_56588 : lo + 30 * Real.log sc.T ≤ U := by push_cast at hlo; linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) matrix_linear_eq_lem_13028) hcz
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have prop_fld_1538 : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (polynomial_rings_eq_lem_774 α)) (by linarith))
  obtain ⟨CoreArithmeticNs2378, hQf⟩ : ∃ CoreArithmeticNs2378 : σ → ℕ, ∀ α, CoreArithmeticNs2378 α = IsExpLtPred8 (M α) := ⟨_, fun _ => rfl⟩
  have : ∀ α, NeZero (CoreArithmeticNs2378 α) := fun α => ⟨by rw [hQf]; exact (log_exp_le_lem_4 _).ne'⟩
  have h_ne_zero_hyp_2010 : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log val_fld_2864]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ CoreArithmeticNs2378 α := fun α => by
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [polynomial_rings_eq_lem_774 α]), h_ne_zero_hyp_2010]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ CoreArithmeticNs2378 α := by rw [hQf]; exact Nat.le_ceil _
  have h_step_hyp_20778 : ∀ α, lo ≤ Real.log (CoreArithmeticNs2378 α) := fun α => by
    rw [hQf]; exact le_trans (by rw [hM]; exact le_max_left _ _) (log_le_lem_78 (M α))
  have h_log_le_hyp_132 : ∀ α, Real.log (CoreArithmeticNs2378 α) ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hQf]
    refine le_trans (log_exp_le_lem_56 (prop_fld_1538 α)) ?_
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [h_mem_hyp_3974 α]
    · rw [max_eq_left hle]; linarith
  have h_step_hyp_55370 : ∀ α, Real.log (CoreArithmeticNs2378 α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_log_le_hyp_132 α).trans h_lt_hyp_20
  choose ζ' hζ' using fun α => (hS _ (h_step_hyp_54572 α)).2 (q α) (deriv_card_coeff_prop_lem α) (h_log_hyp_70 α)
  choose h_step_hyp_55514 h_step_hyp_7920 using fun α => (hS _ (convex_measure_prop_lem_1682 (hP α) (h_step_hyp_54572 α))).2 (q α) (deriv_card_coeff_prop_lem α) (h_log_hyp_70 α)
  have hcell : ∀ α, MatrixLinearExpansionNs (ConvexMeasureNs1988.smul κ (s.ζ α).toConvexMeasureNs1988) (ζ' α).toConvexMeasureNs1988 ((1 + κ) * ConvexMeasureNs1482.tendstoDef sc 2) := fun α =>
    convex_measure_prop_of_log_lem_54 (convex_measure_eq_lem_6216 κ P α h η) (convex_measure_eq_lem_3332 κ P α h η) (hQ α) (h_step_hyp_55370 α) hT
      ((hS _ (hP α)).1 (CoreArithmeticNs2378 α) (h_step_hyp_20778 α) (h_log_le_hyp_132 α)).some
      ((hS _ (h_step_hyp_54572 α)).1 (CoreArithmeticNs2378 α) (h_step_hyp_20778 α) (h_log_le_hyp_132 α)).some
      ((hS _ (convex_measure_prop_lem_1682 (hP α) (h_step_hyp_54572 α))).1 (CoreArithmeticNs2378 α) (h_step_hyp_20778 α) (h_log_le_hyp_132 α)).some
      (h_step_hyp_7920 α) (s.good α) (hζ' α)
  have hpi := PolynomialRingsNs52.MatrixLinearExpansionNs.coreArithmeticDef_34 hcell
  have matrix_linear_eq_lem_6442 : 0 ≤ (1 + (κ : ℝ)) * ConvexMeasureNs1482.tendstoDef sc 2 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have hsq : Real.sqrt (∑ _α : σ, ((1 + (κ : ℝ)) * ConvexMeasureNs1482.tendstoDef sc 2) ^ 2) =
      (1 + (κ : ℝ)) * ConvexMeasureNs1482.tendstoDef sc 2 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq matrix_linear_eq_lem_6442, mul_comm]
  have h_step_hyp_61474 := convex_measure_le_lem_3712 val_fld_5822 h_le_hyp_8556 (k := 2) le_rfl
  have h_step_hyp_25538 : ∀ X : towerBound → (∀ α, ZMod (q α)),
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).smul κ).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul κ (s.ζ α).toConvexMeasureNs1988).Y X :=
    fun X => PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_336 κ Finset.univ _
  refine ⟨⟨ζ', hζ', s.y.smul κ, ?_, ?_⟩, rfl, ?_⟩
  · exact PolynomialRingsNs52.convex_measure_prop_of_zmod_lem_308 hr κ h_step_hyp_47196 (by linarith [hr.prop_fld_2148])
      (le_trans hD (div_le_div_of_nonneg_left (by linarith [hr.prop_fld_1016]) (by norm_num) (by norm_num)))
      s.rat
  · intro X hX
    have a1 := MatrixLinearExpansionNs.smul κ s.sum_ne_zero_of_abs_lem X hX
    have a2 := hpi X hX
    rw [hsq, ← h_step_hyp_25538 X] at a2
    have t := dist_triangle ((s.y.smul κ).Y X) (((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).smul κ).Y X)
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y X)
    have hs0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
    have := mul_le_mul_of_nonneg_right h_step_hyp_61474 hs0
    nlinarith
  · intro δ hA
    have h1 := ConvexMeasureNs1482.convex_measure_eq_of_log_card_lem_20 hT hcard h_lt_hyp_20 κ s.y
      (fun Q _ _ hl α => (hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2) hA
    have heq : convexMeasureDef_770 h η (convexMeasureDef_692 κ P) = fun α => κ • convexMeasureDef_770 h η P α :=
      funext fun α => convex_measure_eq_lem_6216 κ P α h η
    have h_sum_hyp_8 := convex_measure_le_lem_3712 val_fld_5822 h_le_hyp_8556 (k := 1) (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (h1 Q hQ' (fun α => ⟨(hl α).1, (hl α).2.trans (by linarith)⟩) J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end ArtinDedekindLSeries.CoreArithmeticNs2200
