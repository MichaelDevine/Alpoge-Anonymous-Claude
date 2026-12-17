module
public import Proofs.Finset.FinsetCardSum49

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.AuxNs2568
open Finset Real LogFinsetNs3 LogFinsetNs2 FinsetCardNs7
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

private theorem aux_le_lem_1402 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (E : Ω → Prop) : 0 ≤ μ.aux_sym_10912 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem aux_le_lem_9927 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.aux_sym_10912 E ≤ μ.aux_sym_10912 F := by
  unfold aux_sym_4778.aux_sym_10912
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private theorem aux_eq_lem_11299 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) : μ.aux_sym_10912 (fun _ => True) = 1 := by
  unfold aux_sym_4778.aux_sym_10912
  simpa using hμ.2

private theorem aux_nonempty_lem_12 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) : μ.supp.Nonempty :=
  Finset.nonempty_of_sum_ne_zero (by rw [hμ.2]; exact one_ne_zero)

theorem aux_eq_lem_8834 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (E : Ω₁ → Prop) (F : Ω₂ → Prop) :
    (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => E ω.1 ∧ F ω.2) = μ₁.aux_sym_10912 E * μ₂.aux_sym_10912 F := by
  simp only [aux_sym_4778.aux_sym_10912, aux_sym_4778.aux_decl_100]
  rw [Finset.filter_product, Finset.sum_product, Finset.sum_mul_sum]

theorem aux_eq_lem_4416 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (h₂ : μ₂.sumDef_69) (E : Ω₁ → Prop) :
    (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => E ω.1) = μ₁.aux_sym_10912 E := by
  have h := aux_eq_lem_8834 μ₁ μ₂ E (fun _ => True)
  simp only [and_true] at h
  rw [h, aux_eq_lem_11299 μ₂ h₂, mul_one]

theorem aux_eq_lem_1157 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (h₁ : μ₁.sumDef_69) (F : Ω₂ → Prop) :
    (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => F ω.2) = μ₂.aux_sym_10912 F := by
  have h := aux_eq_lem_8834 μ₁ μ₂ (fun _ => True) F
  simp only [true_and] at h
  rw [h, aux_eq_lem_11299 μ₁ h₁, one_mul]

theorem aux_lem_20878 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (h₁ : μ₁.sumDef_69) (h₂ : μ₂.sumDef_69) : (μ₁.aux_decl_100 μ₂).sumDef_69 := by
  refine ⟨fun ω => mul_nonneg (h₁.1 ω.1) (h₂.1 ω.2), ?_⟩
  simp only [aux_sym_4778.aux_decl_100]
  rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]

private theorem eq_of_finset_lem_326 {δ : Type} (s : Finset Ω₁) (t : Finset Ω₂) (ht : t.Nonempty) (h : Ω₁ → δ) :
    (s ×ˢ t).image (fun ω => h ω.1) = s.image h := by
  ext x
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, -⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := ht
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

private theorem eq_of_finset_lem_247 {δ : Type} (s : Finset Ω₁) (t : Finset Ω₂) (hs : s.Nonempty) (h : Ω₂ → δ) :
    (s ×ˢ t).image (fun ω => h ω.2) = t.image h := by
  ext x
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, hb⟩, rfl⟩
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := hs
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

private theorem aux_eq_lem_1353 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (h₂ : μ₂.sumDef_69) {δ : Type} (h : Ω₁ → δ) :
    (μ₁.aux_decl_100 μ₂).aux_sym_6188 (fun ω => h ω.1) = μ₁.aux_sym_6188 h := by
  have hsupp : (μ₁.aux_decl_100 μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  simp only [aux_sym_4778.aux_sym_6188]
  rw [hsupp, eq_of_finset_lem_326 _ _ (aux_nonempty_lem_12 μ₂ h₂)]
  exact Finset.sum_congr rfl fun x _ => congrArg negMulLog (aux_eq_lem_4416 μ₁ μ₂ h₂ (fun a => h a = x))

private theorem aux_eq_lem_4510 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (h₁ : μ₁.sumDef_69) {δ : Type} (h : Ω₂ → δ) :
    (μ₁.aux_decl_100 μ₂).aux_sym_6188 (fun ω => h ω.2) = μ₂.aux_sym_6188 h := by
  have hsupp : (μ₁.aux_decl_100 μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  simp only [aux_sym_4778.aux_sym_6188]
  rw [hsupp, eq_of_finset_lem_247 _ _ (aux_nonempty_lem_12 μ₁ h₁)]
  exact Finset.sum_congr rfl fun x _ => congrArg negMulLog (aux_eq_lem_1157 μ₁ μ₂ h₁ (fun a => h a = x))

theorem aux_eq_lem_15631 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (h₂ : μ₂.sumDef_69) (f : Ω₁ → α) (g : Ω₁ → β) :
    (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => f ω.1) (fun ω => g ω.1) = μ₁.auxDef_13926 f g := by
  unfold aux_sym_4778.auxDef_13926
  exact congrArg₂ (· - ·) (aux_eq_lem_1353 μ₁ μ₂ h₂ (fun x => (f x, g x))) (aux_eq_lem_1353 μ₁ μ₂ h₂ g)

theorem aux_eq_lem_1186 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (h₁ : μ₁.sumDef_69) (f : Ω₂ → α) (g : Ω₂ → β) :
    (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => f ω.2) (fun ω => g ω.2) = μ₂.auxDef_13926 f g := by
  unfold aux_sym_4778.auxDef_13926
  exact congrArg₂ (· - ·) (aux_eq_lem_4510 μ₁ μ₂ h₁ (fun x => (f x, g x))) (aux_eq_lem_4510 μ₁ μ₂ h₁ g)

theorem aux_eq_lem_4008 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (h₂ : μ₂.sumDef_69) (Z : Ω₁ → ℤ) (lam : Ω₁ → α)
    (t : ℝ) : sumDef_116 (μ₁.aux_decl_100 μ₂) (fun ω => Z ω.1) (fun ω => lam ω.1) t = sumDef_116 μ₁ Z lam t := by
  have hsupp : (μ₁.aux_decl_100 μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  unfold sumDef_116
  rw [hsupp, eq_of_finset_lem_326 _ _ (aux_nonempty_lem_12 μ₂ h₂)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show ((μ₁.aux_decl_100 μ₂).aux_sym_10912 fun ω => lam ω.1 = l) = μ₁.aux_sym_10912 fun ω => lam ω = l from
      aux_eq_lem_4416 μ₁ μ₂ h₂ (fun a => lam a = l),
    show ((μ₁.aux_decl_100 μ₂).aux_sym_10912 fun ω => lam ω.1 = l ∧ t < (Z ω.1 : ℝ)) = μ₁.aux_sym_10912 fun ω => lam ω = l ∧ t < (Z ω : ℝ)
      from aux_eq_lem_4416 μ₁ μ₂ h₂ (fun a => lam a = l ∧ t < (Z a : ℝ))]

theorem aux_eq_lem_6154 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (h₁ : μ₁.sumDef_69) (Z : Ω₂ → ℤ) (lam : Ω₂ → α)
    (t : ℝ) : sumDef_116 (μ₁.aux_decl_100 μ₂) (fun ω => Z ω.2) (fun ω => lam ω.2) t = sumDef_116 μ₂ Z lam t := by
  have hsupp : (μ₁.aux_decl_100 μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  unfold sumDef_116
  rw [hsupp, eq_of_finset_lem_247 _ _ (aux_nonempty_lem_12 μ₁ h₁)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show ((μ₁.aux_decl_100 μ₂).aux_sym_10912 fun ω => lam ω.2 = l) = μ₂.aux_sym_10912 fun ω => lam ω = l from
      aux_eq_lem_1157 μ₁ μ₂ h₁ (fun a => lam a = l),
    show ((μ₁.aux_decl_100 μ₂).aux_sym_10912 fun ω => lam ω.2 = l ∧ t < (Z ω.2 : ℝ)) = μ₂.aux_sym_10912 fun ω => lam ω = l ∧ t < (Z ω : ℝ)
      from aux_eq_lem_1157 μ₁ μ₂ h₁ (fun a => lam a = l ∧ t < (Z a : ℝ))]

private theorem aux_le_lem_5755 {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    a ≤ m * logDef_113 (a / m) := by
  rcases eq_or_lt_of_le (ha.trans ham) with hm | hm
  · have : a = 0 := le_antisymm (hm ▸ ham) ha
    rw [this, ← hm]
    simp
  · have h1 : a / m ≤ 1 := (div_le_one hm).mpr ham
    have h2 := ConvexLogNs.aux_le_lem_142 (div_nonneg ha hm.le) h1
    calc a = m * (a / m) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hm.le

theorem aux_le_lem_9876 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    μ.aux_sym_10912 (fun ω => t < (Z ω : ℝ)) ≤ sumDef_116 μ Z lam t := by
  unfold sumDef_116
  calc μ.aux_sym_10912 (fun ω => t < (Z ω : ℝ))
      = ∑ l ∈ μ.supp.image lam, μ.aux_sym_10912 (fun ω => lam ω = l ∧ t < (Z ω : ℝ)) := by
        rw [← ConvexLogNs.sum_eq_lem_695 μ (fun ω => t < (Z ω : ℝ)) lam]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        funext ω
        exact propext and_comm
    _ ≤ _ := Finset.sum_le_sum fun l _ =>
        aux_le_lem_5755 (aux_le_lem_1402 μ hμ _) (aux_le_lem_9927 μ hμ fun ω h => h.1)

theorem aux_le_lem_9511 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (Z : Ω → ℤ) (lam : Ω → α) {t t' : ℝ} (h : t ≤ t') :
    sumDef_116 μ Z lam t' ≤ sumDef_116 μ Z lam t := by
  unfold sumDef_116
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (aux_le_lem_1402 μ hμ _)
  have hm := aux_le_lem_1402 μ hμ (fun ω => lam ω = l)
  exact ConvexLogNs.aux_le_lem_5835 (div_nonneg (aux_le_lem_1402 μ hμ _) hm)
    (div_le_div_of_nonneg_right (aux_le_lem_9927 μ hμ fun ω hω => ⟨hω.1, lt_of_le_of_lt h hω.2⟩) hm)
    (div_le_one_of_le₀ (aux_le_lem_9927 μ hμ fun ω hω => hω.1) hm)

theorem sqrt_le_lem_50 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    logDef_113 x ≤ 3 * Real.sqrt x := by
  rcases eq_or_lt_of_le h0 with hx0 | hxpos
  · rw [← hx0]
    simp [logDef_113]
  have hsq := Real.sqrt_pos.mpr hxpos
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt h0
  have h_step_22516 : Real.sqrt x ≤ 1 := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at this
  have aux_sym_5417 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt h0
  have h_step_2030 : Real.sqrt x * (-Real.log (Real.sqrt x)) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq)
    rw [Real.log_inv] at h
    have e : Real.sqrt x * (Real.sqrt x)⁻¹ = 1 := mul_inv_cancel₀ hsq.ne'
    nlinarith
  have hneg : -(x * Real.log x) ≤ 2 * Real.sqrt x := by
    have e : -(x * Real.log x) = 2 * Real.sqrt x * (Real.sqrt x * (-Real.log (Real.sqrt x))) := by
      rw [aux_sym_5417]
      calc -(x * Real.log x) = -((Real.sqrt x * Real.sqrt x) * Real.log x) := by rw [hss]
        _ = _ := by ring
    rw [e]
    nlinarith
  have hxs : x ≤ Real.sqrt x := by nlinarith
  unfold logDef_113
  linarith

theorem aux_exists_lem_214 {ε : ℝ} (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1) : ∃ θ : ℝ, logDef_126 ε θ := by
  have h_step_14704 : 0 ≤ Real.log (256 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set τ := Real.exp (-(256 / ε) * Real.log (256 / ε)) with hτ
  have h_step_31128 : 0 < τ := Real.exp_pos _
  have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ 256 / ε by positivity])
  set c := (ε / 9216) ^ 2 / 3 with hc
  have hc0 : 0 < c := by positivity
  have h_step_16821 : 3 * c = (ε / 9216) ^ 2 := by rw [hc]; ring
  have hε' : ε / 9216 ≤ 1 / 9216 := by linarith
  have hc1 : 3 * c ≤ 1 / 1000 := by
    rw [h_step_16821]
    have : 0 ≤ ε / 9216 := by positivity
    nlinarith
  have hφ : logDef_113 (3 * c) ≤ ε / 3072 := by
    calc logDef_113 (3 * c) ≤ 3 * Real.sqrt (3 * c) :=
          sqrt_le_lem_50 (by positivity) (by linarith)
      _ = ε / 3072 := by rw [h_step_16821, Real.sqrt_sq (by positivity)]; ring
  have hmono : ∀ y, 0 ≤ y → y ≤ 3 * c → logDef_113 y ≤ ε / 3072 := fun y hy h =>
    (ConvexLogNs.aux_le_lem_5835 hy h (by linarith)).trans hφ
  have aux_sym_2075 : τ * c / τ = c := by field_simp
  refine ⟨τ * c, ?_⟩
  unfold logDef_126
  refine ⟨by positivity, by nlinarith, ?_, τ, h_step_31128, hτ1, ?_, ?_, ?_⟩
  · have := hmono (2 * (τ * c)) (by positivity) (by nlinarith)
    linarith
  · rw [one_div, Real.log_inv, hτ, Real.log_exp]
    apply le_of_eq
    field_simp
  · rw [aux_sym_2075]
    nlinarith
  · rw [aux_sym_2075]
    have := hmono (c + 2 * (τ * c)) (by positivity) (by nlinarith)
    linarith

end AuxNs3019.AuxNs6261.AuxNs2568
