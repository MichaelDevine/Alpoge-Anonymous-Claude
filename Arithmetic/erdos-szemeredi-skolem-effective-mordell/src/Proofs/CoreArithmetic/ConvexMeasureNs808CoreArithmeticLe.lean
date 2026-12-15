module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs434SumLePred46

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.ConvexMeasureNs808
open Finset Real CoreArithmeticNs1374 CoreArithmeticNs944 CombinatoricsGraphNs434
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

private theorem core_arithmetic_le_lem_990 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (E : Ω → Prop) : 0 ≤ μ.normDef_24 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem core_arithmetic_le_lem_6330 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.normDef_24 E ≤ μ.normDef_24 F := by
  unfold CoreArithmeticNs1810.normDef_24
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private theorem core_arithmetic_eq_lem_17540 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) : μ.normDef_24 (fun _ => True) = 1 := by
  unfold CoreArithmeticNs1810.normDef_24
  simpa using hμ.2

private theorem core_arithmetic_eq_lem_4096 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) : μ.supp.Nonempty :=
  Finset.nonempty_of_sum_ne_zero (by rw [hμ.2]; exact one_ne_zero)

theorem core_arithmetic_eq_lem_13736 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (E : Ω₁ → Prop) (F : Ω₂ → Prop) :
    (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => E ω.1 ∧ F ω.2) = μ₁.normDef_24 E * μ₂.normDef_24 F := by
  simp only [CoreArithmeticNs1810.normDef_24, CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem]
  rw [Finset.filter_product, Finset.sum_product, Finset.sum_mul_sum]

theorem core_arithmetic_eq_lem_6750 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (h₂ : μ₂.IsSumLePred20) (E : Ω₁ → Prop) :
    (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => E ω.1) = μ₁.normDef_24 E := by
  have h := core_arithmetic_eq_lem_13736 μ₁ μ₂ E (fun _ => True)
  simp only [and_true] at h
  rw [h, core_arithmetic_eq_lem_17540 μ₂ h₂, mul_one]

theorem core_arithmetic_eq_lem_1618 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (h₁ : μ₁.IsSumLePred20) (F : Ω₂ → Prop) :
    (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => F ω.2) = μ₂.normDef_24 F := by
  have h := core_arithmetic_eq_lem_13736 μ₁ μ₂ (fun _ => True) F
  simp only [true_and] at h
  rw [h, core_arithmetic_eq_lem_17540 μ₁ h₁, one_mul]

theorem core_arithmetic_eq_lem_16108 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (h₁ : μ₁.IsSumLePred20) (h₂ : μ₂.IsSumLePred20) : (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsSumLePred20 := by
  refine ⟨fun ω => mul_nonneg (h₁.1 ω.1) (h₂.1 ω.2), ?_⟩
  simp only [CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem]
  rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]

private theorem core_arithmetic_eq_lem_19442 {δ : Type} (s : Finset Ω₁) (t : Finset Ω₂) (ht : t.Nonempty) (h : Ω₁ → δ) :
    (s ×ˢ t).image (fun ω => h ω.1) = s.image h := by
  ext x
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, -⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := ht
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

private theorem core_arithmetic_eq_lem_15156 {δ : Type} (s : Finset Ω₁) (t : Finset Ω₂) (hs : s.Nonempty) (h : Ω₂ → δ) :
    (s ×ˢ t).image (fun ω => h ω.2) = t.image h := by
  ext x
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, hb⟩, rfl⟩
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := hs
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

private theorem core_arithmetic_eq_lem_1898 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (h₂ : μ₂.IsSumLePred20) {δ : Type} (h : Ω₁ → δ) :
    (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).artinGaloisDef_934 (fun ω => h ω.1) = μ₁.artinGaloisDef_934 h := by
  have hsupp : (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  simp only [CoreArithmeticNs1810.artinGaloisDef_934]
  rw [hsupp, core_arithmetic_eq_lem_19442 _ _ (core_arithmetic_eq_lem_4096 μ₂ h₂)]
  exact Finset.sum_congr rfl fun x _ => congrArg negMulLog (core_arithmetic_eq_lem_6750 μ₁ μ₂ h₂ (fun a => h a = x))

private theorem core_arithmetic_eq_lem_6938 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (h₁ : μ₁.IsSumLePred20) {δ : Type} (h : Ω₂ → δ) :
    (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).artinGaloisDef_934 (fun ω => h ω.2) = μ₂.artinGaloisDef_934 h := by
  have hsupp : (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  simp only [CoreArithmeticNs1810.artinGaloisDef_934]
  rw [hsupp, core_arithmetic_eq_lem_15156 _ _ (core_arithmetic_eq_lem_4096 μ₁ h₁)]
  exact Finset.sum_congr rfl fun x _ => congrArg negMulLog (core_arithmetic_eq_lem_1618 μ₁ μ₂ h₁ (fun a => h a = x))

theorem core_arithmetic_eq_lem_24278 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (h₂ : μ₂.IsSumLePred20) (f : Ω₁ → α) (g : Ω₁ → β) :
    (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => f ω.1) (fun ω => g ω.1) = μ₁.abelianHeightsDef_846 f g := by
  unfold CoreArithmeticNs1810.abelianHeightsDef_846
  exact congrArg₂ (· - ·) (core_arithmetic_eq_lem_1898 μ₁ μ₂ h₂ (fun x => (f x, g x))) (core_arithmetic_eq_lem_1898 μ₁ μ₂ h₂ g)

theorem core_arithmetic_eq_lem_1658 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (h₁ : μ₁.IsSumLePred20) (f : Ω₂ → α) (g : Ω₂ → β) :
    (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => f ω.2) (fun ω => g ω.2) = μ₂.abelianHeightsDef_846 f g := by
  unfold CoreArithmeticNs1810.abelianHeightsDef_846
  exact congrArg₂ (· - ·) (core_arithmetic_eq_lem_6938 μ₁ μ₂ h₁ (fun x => (f x, g x))) (core_arithmetic_eq_lem_6938 μ₁ μ₂ h₁ g)

theorem core_arithmetic_eq_lem_6100 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (h₂ : μ₂.IsSumLePred20) (Z : Ω₁ → ℤ) (lam : Ω₁ → α)
    (t : ℝ) : IsSumLePred46 (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂) (fun ω => Z ω.1) (fun ω => lam ω.1) t = IsSumLePred46 μ₁ Z lam t := by
  have hsupp : (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  unfold IsSumLePred46
  rw [hsupp, core_arithmetic_eq_lem_19442 _ _ (core_arithmetic_eq_lem_4096 μ₂ h₂)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show ((μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 fun ω => lam ω.1 = l) = μ₁.normDef_24 fun ω => lam ω = l from
      core_arithmetic_eq_lem_6750 μ₁ μ₂ h₂ (fun a => lam a = l),
    show ((μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 fun ω => lam ω.1 = l ∧ t < (Z ω.1 : ℝ)) = μ₁.normDef_24 fun ω => lam ω = l ∧ t < (Z ω : ℝ)
      from core_arithmetic_eq_lem_6750 μ₁ μ₂ h₂ (fun a => lam a = l ∧ t < (Z a : ℝ))]

theorem core_arithmetic_eq_lem_9558 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (h₁ : μ₁.IsSumLePred20) (Z : Ω₂ → ℤ) (lam : Ω₂ → α)
    (t : ℝ) : IsSumLePred46 (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂) (fun ω => Z ω.2) (fun ω => lam ω.2) t = IsSumLePred46 μ₂ Z lam t := by
  have hsupp : (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  unfold IsSumLePred46
  rw [hsupp, core_arithmetic_eq_lem_15156 _ _ (core_arithmetic_eq_lem_4096 μ₁ h₁)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show ((μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 fun ω => lam ω.2 = l) = μ₂.normDef_24 fun ω => lam ω = l from
      core_arithmetic_eq_lem_1618 μ₁ μ₂ h₁ (fun a => lam a = l),
    show ((μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 fun ω => lam ω.2 = l ∧ t < (Z ω.2 : ℝ)) = μ₂.normDef_24 fun ω => lam ω = l ∧ t < (Z ω : ℝ)
      from core_arithmetic_eq_lem_1618 μ₁ μ₂ h₁ (fun a => lam a = l ∧ t < (Z a : ℝ))]

private theorem core_arithmetic_le_lem_3776 {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    a ≤ m * logDef_64 (a / m) := by
  rcases eq_or_lt_of_le (ha.trans ham) with hm | hm
  · have : a = 0 := le_antisymm (hm ▸ ham) ha
    rw [this, ← hm]
    simp
  · have h1 : a / m ≤ 1 := (div_le_one hm).mpr ham
    have h2 := CoreArithmeticNs2244.core_arithmetic_le_lem_128 (div_nonneg ha hm.le) h1
    calc a = m * (a / m) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hm.le

theorem core_arithmetic_le_lem_6294 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    μ.normDef_24 (fun ω => t < (Z ω : ℝ)) ≤ IsSumLePred46 μ Z lam t := by
  unfold IsSumLePred46
  calc μ.normDef_24 (fun ω => t < (Z ω : ℝ))
      = ∑ l ∈ μ.supp.image lam, μ.normDef_24 (fun ω => lam ω = l ∧ t < (Z ω : ℝ)) := by
        rw [← CoreArithmeticNs2244.sum_mem_lem_1624 μ (fun ω => t < (Z ω : ℝ)) lam]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        funext ω
        exact propext and_comm
    _ ≤ _ := Finset.sum_le_sum fun l _ =>
        core_arithmetic_le_lem_3776 (core_arithmetic_le_lem_990 μ hμ _) (core_arithmetic_le_lem_6330 μ hμ fun ω h => h.1)

theorem core_arithmetic_le_lem_6028 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (Z : Ω → ℤ) (lam : Ω → α) {t t' : ℝ} (h : t ≤ t') :
    IsSumLePred46 μ Z lam t' ≤ IsSumLePred46 μ Z lam t := by
  unfold IsSumLePred46
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (core_arithmetic_le_lem_990 μ hμ _)
  have hm := core_arithmetic_le_lem_990 μ hμ (fun ω => lam ω = l)
  exact CoreArithmeticNs2244.core_arithmetic_le_lem_3826 (div_nonneg (core_arithmetic_le_lem_990 μ hμ _) hm)
    (div_le_div_of_nonneg_right (core_arithmetic_le_lem_6330 μ hμ fun ω hω => ⟨hω.1, lt_of_le_of_lt h hω.2⟩) hm)
    (div_le_one_of_le₀ (core_arithmetic_le_lem_6330 μ hμ fun ω hω => hω.1) hm)

theorem sqrt_le_lem_102 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    logDef_64 x ≤ 3 * Real.sqrt x := by
  rcases eq_or_lt_of_le h0 with hx0 | hxpos
  · rw [← hx0]
    simp [logDef_64]
  have hsq := Real.sqrt_pos.mpr hxpos
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt h0
  have h_val_hyp_138 : Real.sqrt x ≤ 1 := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at this
  have diff_on_diff_exists_lem_8 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt h0
  have h_eq_hyp_322 : Real.sqrt x * (-Real.log (Real.sqrt x)) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq)
    rw [Real.log_inv] at h
    have e : Real.sqrt x * (Real.sqrt x)⁻¹ = 1 := mul_inv_cancel₀ hsq.ne'
    nlinarith
  have hneg : -(x * Real.log x) ≤ 2 * Real.sqrt x := by
    have e : -(x * Real.log x) = 2 * Real.sqrt x * (Real.sqrt x * (-Real.log (Real.sqrt x))) := by
      rw [diff_on_diff_exists_lem_8]
      calc -(x * Real.log x) = -((Real.sqrt x * Real.sqrt x) * Real.log x) := by rw [hss]
        _ = _ := by ring
    rw [e]
    nlinarith
  have hxs : x ≤ Real.sqrt x := by nlinarith
  unfold logDef_64
  linarith

theorem log_le_lem_626 {ε : ℝ} (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) : ∃ θ : ℝ, IsLogExistsPred54 ε θ := by
  have h_le_hyp_4022 : 0 ≤ Real.log (256 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set τ := Real.exp (-(256 / ε) * Real.log (256 / ε)) with hτ
  have h_le_hyp_8702 : 0 < τ := Real.exp_pos _
  have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ 256 / ε by positivity])
  set c := (ε / 9216) ^ 2 / 3 with hc
  have hc0 : 0 < c := by positivity
  have h_step_hyp_19020 : 3 * c = (ε / 9216) ^ 2 := by rw [hc]; ring
  have hε' : ε / 9216 ≤ 1 / 9216 := by linarith
  have hc1 : 3 * c ≤ 1 / 1000 := by
    rw [h_step_hyp_19020]
    have : 0 ≤ ε / 9216 := by positivity
    nlinarith
  have hφ : logDef_64 (3 * c) ≤ ε / 3072 := by
    calc logDef_64 (3 * c) ≤ 3 * Real.sqrt (3 * c) :=
          sqrt_le_lem_102 (by positivity) (by linarith)
      _ = ε / 3072 := by rw [h_step_hyp_19020, Real.sqrt_sq (by positivity)]; ring
  have hmono : ∀ y, 0 ≤ y → y ≤ 3 * c → logDef_64 y ≤ ε / 3072 := fun y hy h =>
    (CoreArithmeticNs2244.core_arithmetic_le_lem_3826 hy h (by linarith)).trans hφ
  have log_height_le_lem_26 : τ * c / τ = c := by field_simp
  refine ⟨τ * c, ?_⟩
  unfold IsLogExistsPred54
  refine ⟨by positivity, by nlinarith, ?_, τ, h_le_hyp_8702, hτ1, ?_, ?_, ?_⟩
  · have := hmono (2 * (τ * c)) (by positivity) (by nlinarith)
    linarith
  · rw [one_div, Real.log_inv, hτ, Real.log_exp]
    apply le_of_eq
    field_simp
  · rw [log_height_le_lem_26]
    nlinarith
  · rw [log_height_le_lem_26]
    have := hmono (c + 2 * (τ * c)) (by positivity) (by nlinarith)
    linarith

end Corollaries.SumProduct.ConvexMeasureNs808
