module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart5
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs180

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_prop_lem_74 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y y' : ConvexMeasureNs1988 w Δ}
    {δ : ℝ} (h : Le act ξ y δ) (hy : y.Y = y'.Y) : Le act ξ y' δ :=
  ⟨h.1, fun A X h_log_hyp_334 => by rw [← hy]; exact h.2 A X h_log_hyp_334⟩

theorem zmod_eq_lem_1146 {σ : Type} {P q Q : ℕ} [NeZero q] [NeZero Q] (a : σ → ZMod P) (X : σ → ZMod q)
    (B : σ → ZMod Q) (h_step_hyp_4534 : q ≤ Q) (h : ∀ α, (B α).val + (X α).val < Q) :
    (fun α => IsZmodZmodEqPred20 a (IsZmodZmodEqPred20 B X) α - (((B α).val : ℕ) : ZMod P)) = IsZmodZmodEqPred20 a X := by
  funext α
  have hX : (X α).val < Q := lt_of_lt_of_le (ZMod.val_lt (X α)) h_step_hyp_4534
  have core_arithmetic_eq_lem_15176 : ((((X α).val : ℕ) : ZMod Q)).val = (X α).val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hX]
  have hsum : (B α + (((X α).val : ℕ) : ZMod Q)).val = (B α).val + (X α).val := by
    rw [ZMod.val_add_of_lt (by rw [core_arithmetic_eq_lem_15176]; exact h α), core_arithmetic_eq_lem_15176]
  simp only [IsZmodZmodEqPred20]
  rw [hsum]
  push_cast
  ring

theorem zmod_eq_lem_946 {σ : Type} [Fintype σ] [DecidableEq σ] {q Q : ℕ} [NeZero q] [NeZero Q] :
    CoreArithmeticNs118 (fun V : (σ → ZMod q) × (σ → ZMod Q) => (IsZmodZmodEqPred20 V.2 V.1 : σ → ZMod Q)) := by
  intro c
  let e : {V : (σ → ZMod q) × (σ → ZMod Q) // IsZmodZmodEqPred20 V.2 V.1 = c} ≃ (σ → ZMod q) :=
    { toFun := fun V => V.1.1
      invFun := fun X => ⟨(X, fun α => c α - (((X α).val : ℕ) : ZMod Q)), by
        funext α
        simp [IsZmodZmodEqPred20]⟩
      left_inv := by
        rintro ⟨⟨X, B⟩, hV⟩
        subst hV
        exact Subtype.ext (Prod.ext rfl (funext fun α => by simp [IsZmodZmodEqPred20]))
      right_inv := fun X => rfl }
  have hc : Nat.card {V : (σ → ZMod q) × (σ → ZMod Q) // IsZmodZmodEqPred20 V.2 V.1 = c} = Fintype.card (σ → ZMod q) :=
    (Nat.card_congr e).trans Nat.card_eq_fintype_card
  rw [hc, Fintype.card_prod]

theorem card_zmod_mem_lem_2 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : ℕ} [NeZero Q] (α : σ)
    (T : Finset (ZMod Q)) :
    (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q = T.card * Fintype.card (σ → ZMod Q) := by
  have h_closed_hyp_32 : (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T) =
      Fintype.piFinset (fun β => if β = α then T else Finset.univ) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hB β
      split_ifs with hβ
      · subst hβ
        exact hB
      · exact Finset.mem_univ _
    · intro hB
      simpa using hB α
  rw [h_closed_hyp_32, Fintype.card_piFinset, Fintype.card_pi,
    Fintype.prod_eq_mul_prod_compl α, Fintype.prod_eq_mul_prod_compl α]
  have h1 : ∏ x ∈ ({α}ᶜ : Finset σ), (if x = α then T else Finset.univ).card =
      ∏ x ∈ ({α}ᶜ : Finset σ), Fintype.card (ZMod Q) := by
    refine Finset.prod_congr rfl fun β hβ => ?_
    have hβα : β ≠ α := by simpa using hβ
    simp [hβα]
  rw [h1]
  simp only [ZMod.card, eq_self_iff_true, ↓reduceIte]
  ring

theorem card_le_lem_938 {Q q : ℕ} [NeZero Q] (h_step_hyp_4534 : q ≤ Q) :
    (Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).card ≤ q := by
  calc (Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).card
      = ((Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).image ZMod.val).card :=
        (Finset.card_image_of_injective _ (ZMod.val_injective Q)).symm
    _ ≤ (Finset.Ico (Q - q) Q).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨b, hb, rfl⟩ := hx
        exact Finset.mem_Ico.2 ⟨hb, ZMod.val_lt b⟩
    _ = q := by
        rw [Nat.card_Ico]
        omega

theorem card_abs_zmod_ne_lem {σ : Type} [Fintype σ] [DecidableEq σ] {q Q : ℕ} [NeZero q] [NeZero Q] (h_step_hyp_4534 : q ≤ Q) :
    (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val).card * Q ≤
      Fintype.card σ * q * Fintype.card ((σ → ZMod q) × (σ → ZMod Q)) := by
  set T : Finset (ZMod Q) := Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val with hT
  have hsub : (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val) ⊆
      Finset.univ.biUnion fun α => (Finset.univ : Finset (σ → ZMod q)) ×ˢ
        (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T) := by
    intro V hV
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
    obtain ⟨α, hα⟩ := hV
    have hlt := ZMod.val_lt (V.1 α)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter, hT]
    exact ⟨α, by omega⟩
  have hcard : (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val).card ≤
      ∑ α : σ, Fintype.card (σ → ZMod q) * (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.card_product, Finset.card_univ]
  have key : ∀ α, (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q ≤ q * Fintype.card (σ → ZMod Q) := by
    intro α
    rw [card_zmod_mem_lem_2]
    exact Nat.mul_le_mul_right _ (card_le_lem_938 h_step_hyp_4534)
  calc _ ≤ (∑ α : σ, Fintype.card (σ → ZMod q) * (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card) * Q :=
        Nat.mul_le_mul_right _ hcard
    _ = ∑ α : σ, Fintype.card (σ → ZMod q) * ((Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ ≤ ∑ _α : σ, Fintype.card (σ → ZMod q) * (q * Fintype.card (σ → ZMod Q)) :=
        Finset.sum_le_sum fun α _ => Nat.mul_le_mul_left _ (key α)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
        ring

open Classical in
theorem card_ne_lem_18 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act act' : Γ → Δ → Γ) (schemes_curves_prop_lem_1272 : Finset Δ)
    (h : ∀ a d, d ∉ schemes_curves_prop_lem_1272 → act' a d = act a d) :
    (Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card ≤ Fintype.card Γ * schemes_curves_prop_lem_1272.card := by
  calc (Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card
      ≤ ((Finset.univ : Finset Γ) ×ˢ schemes_curves_prop_lem_1272).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_univ, true_and]
        by_contra hd
        exact hp (h p.1 p.2 hd)
    _ = Fintype.card Γ * schemes_curves_prop_lem_1272.card := by rw [Finset.card_product, Finset.card_univ]

theorem convex_measure_le_lem_1210 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) : 2 * ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have hsplit : ConvexMeasureNs1482.tendstoDef sc 5 = sc.T ^ ((80 : ℝ) / 243) * ConvexMeasureNs1482.tendstoDef sc 1 := by
    simp only [ConvexMeasureNs1482.tendstoDef]
    rw [← Real.rpow_add val_fld_2864]
    congr 1
    norm_num
  have h2 : (2 : ℝ) ≤ sc.T ^ ((80 : ℝ) / 243) := by
    have deriv_coeff_nat_deg_le_lem_6 : (sc.T ^ ((80 : ℝ) / 243)) ^ (243 : ℕ) = sc.T ^ (80 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le, ← Real.rpow_natCast]
      norm_num
    have h_eq_hyp_6070 : (2 : ℝ) ^ (243 : ℕ) ≤ sc.T ^ (80 : ℕ) :=
      le_trans (le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 243)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 243 ≤ 5000))) hT.1) (le_self_pow₀ val_fld_5822 (by norm_num))
    rw [← deriv_coeff_nat_deg_le_lem_6] at h_eq_hyp_6070
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h_eq_hyp_6070
  have he : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by
    simp only [ConvexMeasureNs1482.tendstoDef]
    positivity
  rw [hsplit]
  nlinarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs180

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

def IsCardExistsPred88 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η Θ : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ} {σ : Type}
    [Fintype σ] [DecidableEq σ] {Q Q₂ q₂ : ℕ} [NeZero Q] [NeZero Q₂] [NeZero q₂] {g : σ → AbelianHeightsNs136}
    {ξ : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : σ => Q)} {δ δ' S Λ e : ℝ},
    CoreArithmeticNs2200.ConvexMeasureNs1330 c Θ sc h η (Fintype.card σ) → CoreArithmeticNs2200.ConvexMeasureNs848 w sc h η m k₀ k₁ lo U zc → (∀ α, (g α).ConvexMeasureSitesNs2 m k₀ k₁) →
    zc ≤ Real.log q₂ → (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ → lo ≤ Real.log Q₂ → Real.log Q₂ ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) → 0 ≤ e → 0 ≤ Λ →
    (∀ J : ∀ α, w.ConvexMeasureNs1206 sc Q₂ ((g α).convex_measure_eq_lem_2594 h η), Le IsZmodZmodEqPred20 ξ (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) δ) →
    Le (fun a d => IsZmodZmodEqPred20 a (-d)) ξ (ConvexMeasureNs1988.coreArithmeticDef_2316 1 : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : σ => Q₂)) δ' → TensorLiouvilleNs16 ξ S Λ e →
    ∀ ζ : ∀ α, ZmodLogZmodStruct w sc q₂ ((g α).convex_measure_eq_lem_2594 h η), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      Le IsZmodZmodEqPred20 ξ (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
        (δ + δ' + C * (e + Λ * AnalyticZeroFree.artinGaloisDef_72 (Fintype.card σ * sc.T ^ (-10 : ℝ)) S) +
          C * ConvexMeasureNs1482.tendstoDef sc 5 * Real.sqrt (Fintype.card σ))

theorem convex_measure_eq_lem_4180 : IsCardExistsPred88 := by
  refine ⟨0, 1, ?_⟩
  intro w sc h η Θ m k₀ k₁ lo U zc σ _ _ Q Q₂ q₂ _ _ _ g ξ δ δ' S Λ e h_le_hyp_8786 hSup hg _ h_step_hyp_4534 hlo hLU hUT _ _ matrix_eq_zero_lem_168 hP
    hM ζ hζ
  have hT := h_le_hyp_8786.polynomial_rings_exists_lem_300
  have hσ := h_le_hyp_8786.prop_fld_500
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have h_step_hyp_35930 : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg val_fld_2864.le]
    norm_cast
  have norm_le_lem_540 : q₂ ≤ Q₂ := by
    have hle : (q₂ : ℝ) ≤ Q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_hyp_2010) h_step_hyp_4534
    exact_mod_cast hle
  have h_step_hyp_55370 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := hLU.trans hUT
  let J : ∀ α, w.ConvexMeasureNs1206 sc Q₂ ((g α).convex_measure_eq_lem_2594 h η) := fun α =>
    Classical.choice ((hSup (g α) (hg α)).1 Q₂ hlo hLU)
  let R := IsZmodZmodPropPred32 1 (fun _ : σ => q₂) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)
  have hf : CoreArithmeticNs118 (fun V : (CoreArithmeticNs2200.Box fun _ : σ => q₂) × (CoreArithmeticNs2200.Box fun _ : σ => Q₂) =>
      (IsZmodZmodEqPred20 V.2 V.1 : CoreArithmeticNs2200.Box fun _ : σ => Q₂)) := ConvexMeasureNs180.zmod_eq_lem_946
  have h1 := ConvexMeasureNs180.convex_measure_prop_lem_74 (y' := R)
    (convex_measure_prop_lem_6 (convex_measure_eq_lem_6596 (matrix_eq_zero_lem_168 J) hf)
      (PolynomialRingsNs52.tensorLiouvilleDef_10 Prod.snd PolynomialRingsNs52.matrix_linear_eq_lem_9380 (ConvexMeasureNs1988.coreArithmeticDef_2316 1 : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : σ => Q₂)))) rfl
  have h_step_hyp_45158 : ∀ Z : towerBound → CoreArithmeticNs2200.Box (fun _ : σ => Q₂),
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (Equiv.neg (CoreArithmeticNs2200.Box fun _ : σ => Q₂)) (Z o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z := by
    intro Z
    refine convex_measure_eq_lem_5488 (fun o o' h_supp_eq_hyp_58 => ?_) (fun o o' h_supp_eq_hyp_58 => ?_)
    · rw [h_supp_eq_hyp_58]
    · exact (Equiv.neg (CoreArithmeticNs2200.Box fun _ : σ => Q₂)).injective h_supp_eq_hyp_58
  have h2 := ConvexMeasureNs180.convex_measure_prop_lem_74 (y' := R)
    (convex_measure_prop_lem_6 (convex_measure_eq_lem_6596 (convex_measure_eq_lem_6596 hP (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.neg (CoreArithmeticNs2200.Box fun _ : σ => Q₂))))
      (PolynomialRingsNs52.matrix_linear_eq_lem_9380 (Φ := CoreArithmeticNs2200.Box fun _ : σ => q₂)))
      (PolynomialRingsNs52.tensorLiouvilleDef_10 _ hf (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988))) (by
        funext V
        simp only [R, PolynomialRingsNs52.add, ConvexMeasureNs1988.convexMeasureDef_800, PolynomialRingsNs52.tensorLiouvilleDef_10, ConvexMeasureNs1988.tensorLiouvilleDef_10, ConvexMeasureNs1988.coreArithmeticDef_2316, IsZmodZmodPropPred32, h_step_hyp_45158]
        exact CoreArithmeticNs3666.convex_measure_eq_lem_5090 _ _)
  let back : (CoreArithmeticNs2200.Box fun _ : σ => Q) → (CoreArithmeticNs2200.Box fun _ : σ => q₂) × (CoreArithmeticNs2200.Box fun _ : σ => Q₂) →
      CoreArithmeticNs2200.Box fun _ : σ => Q := fun a V α => a α - (((V.2 α).val : ℕ) : ZMod Q)
  have h2' := convex_measure_prop_lem_1534 (act' := back) h2
    (fun a V => by funext α; simp [back, IsZmodZmodEqPred20])
    (fun a V => by funext α; simp [back, IsZmodZmodEqPred20])
  have h3 := combinatorics_graph_eq_lem_1052 h1 h2'
  set schemes_curves_prop_lem_1272 : Finset ((σ → ZMod q₂) × (σ → ZMod Q₂)) :=
    Finset.univ.filter fun V => ∃ α, Q₂ ≤ (V.2 α).val + (V.1 α).val with h_step_hyp_23802
  have h_card_hyp_132 := ConvexMeasureNs180.card_ne_lem_18 (Γ := CoreArithmeticNs2200.Box fun _ : σ => Q)
    (fun a V => back (IsZmodZmodEqPred20 a (IsZmodZmodEqPred20 V.2 V.1)) V) (fun a V => IsZmodZmodEqPred20 a V.1) schemes_curves_prop_lem_1272
    (fun a V hV => by
      simp only [h_step_hyp_23802, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_le] at hV
      exact (ConvexMeasureNs180.zmod_eq_lem_1146 a V.1 V.2 norm_le_lem_540 hV).symm)
  have hM' : (Fintype.card σ : ℝ) ≤ sc.T ^ 10 := by
    calc (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hσ
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
      _ ≤ sc.T ^ 10 := le_self_pow₀ val_fld_5822 (by norm_num)
  have hτ1 : (Fintype.card σ : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
    rw [h_step_hyp_35930, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hM'
  have h_eq_hyp_636 := ConvexMeasureNs180.card_abs_zmod_ne_lem (σ := σ) norm_le_lem_540
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q₂ := by exact_mod_cast NeZero.pos Q₂
  have h_le_hyp_12590 : (q₂ : ℝ) ≤ sc.T ^ (-10 : ℝ) * Q₂ := by
    rw [h_step_hyp_35930, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h_step_hyp_4534
  have h_le_hyp_10304 : (schemes_curves_prop_lem_1272.card : ℝ) ≤
      Fintype.card σ * sc.T ^ (-10 : ℝ) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
    have hw : (schemes_curves_prop_lem_1272.card : ℝ) * Q₂ ≤ Fintype.card σ * q₂ * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
      exact_mod_cast h_eq_hyp_636
    refine le_of_mul_le_mul_right (hw.trans ?_) h_ne_zero_hyp_604
    calc (Fintype.card σ : ℝ) * q₂ * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂))
        ≤ Fintype.card σ * (sc.T ^ (-10 : ℝ) * Q₂) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
          gcongr
      _ = _ := by ring
  have h4 := convex_measure_prop_of_bij_card_lem_4 h3 (act' := fun (a : CoreArithmeticNs2200.Box fun _ : σ => Q)
      (V : (CoreArithmeticNs2200.Box fun _ : σ => q₂) × (CoreArithmeticNs2200.Box fun _ : σ => Q₂)) => IsZmodZmodEqPred20 a V.1)
    (τ := (Fintype.card σ : ℝ) * sc.T ^ (-10 : ℝ))
    (fun V => ⟨fun a b hab => funext fun α => by simpa [IsZmodZmodEqPred20] using congrFun hab α,
      fun b => ⟨fun α => b α - (((V.1 α).val : ℕ) : ZMod Q), funext fun α => by simp [IsZmodZmodEqPred20]⟩⟩)
    (by positivity) hτ1 (by
      refine le_trans (Nat.cast_le.2 h_card_hyp_132) ?_
      rw [Nat.cast_mul]
      calc (Fintype.card (CoreArithmeticNs2200.Box fun _ : σ => Q) : ℝ) * schemes_curves_prop_lem_1272.card
          ≤ Fintype.card (CoreArithmeticNs2200.Box fun _ : σ => Q) *
              (Fintype.card σ * sc.T ^ (-10 : ℝ) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂))) := by
            gcongr
        _ = _ := by ring) hM
  have h5 := convex_measure_prop_lem_1648 (h_step_hyp_41042 := IsZmodZmodEqPred20) (fun a p => rfl) h4
  have core_arithmetic_eq_lem_23628 := convex_measure_prop_lem_1752 h5 (ConvexMeasureNs1482.convex_measure_eq_of_log_card_lem_4 (qs := fun _ : σ => q₂) (Qs := fun _ : σ => Q₂)
    (as := fun α => (g α).convex_measure_eq_lem_2594 h η) (fun _ => h_step_hyp_4534) (fun _ => h_step_hyp_55370) hT hσ J hζ)
  refine polynomial_rings_prop_lem_1776 core_arithmetic_eq_lem_23628 ?_
  have h_sum_hyp_8 := mul_le_mul_of_nonneg_right (ConvexMeasureNs180.convex_measure_le_lem_1210 hT)
    (Real.sqrt_nonneg (Fintype.card σ : ℝ))
  linarith

end ArtinDedekindLSeries.CutOutInWeight
