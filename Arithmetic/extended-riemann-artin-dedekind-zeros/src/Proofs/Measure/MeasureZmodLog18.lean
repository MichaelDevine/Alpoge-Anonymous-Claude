module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodDist50
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureZmodNs7

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_lem_1631 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y y' : AuxStruct302 w Δ}
    {δ : ℝ} (h : Le act ξ y δ) (hy : y.Y = y'.Y) : Le act ξ y' δ :=
  ⟨h.1, fun A X h_step_34477 => by rw [← hy]; exact h.2 A X h_step_34477⟩

theorem zmod_eq_lem_256 {σ : Type} {P q Q : ℕ} [NeZero q] [NeZero Q] (a : σ → ZMod P) (X : σ → ZMod q)
    (B : σ → ZMod Q) (h_step_3981 : q ≤ Q) (h : ∀ α, (B α).val + (X α).val < Q) :
    (fun α => zmodDef_292 a (zmodDef_292 B X) α - (((B α).val : ℕ) : ZMod P)) = zmodDef_292 a X := by
  funext α
  have hX : (X α).val < Q := lt_of_lt_of_le (ZMod.val_lt (X α)) h_step_3981
  have aux_sym_6589 : ((((X α).val : ℕ) : ZMod Q)).val = (X α).val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hX]
  have hsum : (B α + (((X α).val : ℕ) : ZMod Q)).val = (B α).val + (X α).val := by
    rw [ZMod.val_add_of_lt (by rw [aux_sym_6589]; exact h α), aux_sym_6589]
  simp only [zmodDef_292]
  rw [hsum]
  push_cast
  ring

theorem zmod_lem_135 {σ : Type} [Fintype σ] [DecidableEq σ] {q Q : ℕ} [NeZero q] [NeZero Q] :
    AuxNs234 (fun V : (σ → ZMod q) × (σ → ZMod Q) => (zmodDef_292 V.2 V.1 : σ → ZMod Q)) := by
  intro c
  let e : {V : (σ → ZMod q) × (σ → ZMod Q) // zmodDef_292 V.2 V.1 = c} ≃ (σ → ZMod q) :=
    { toFun := fun V => V.1.1
      invFun := fun X => ⟨(X, fun α => c α - (((X α).val : ℕ) : ZMod Q)), by
        funext α
        simp [zmodDef_292]⟩
      left_inv := by
        rintro ⟨⟨X, B⟩, hV⟩
        subst hV
        exact Subtype.ext (Prod.ext rfl (funext fun α => by simp [zmodDef_292]))
      right_inv := fun X => rfl }
  have hc : Nat.card {V : (σ → ZMod q) × (σ → ZMod Q) // zmodDef_292 V.2 V.1 = c} = Fintype.card (σ → ZMod q) :=
    (Nat.card_congr e).trans Nat.card_eq_fintype_card
  rw [hc, Fintype.card_prod]

theorem zmod_finset_eq_lem_4 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : ℕ} [NeZero Q] (α : σ)
    (T : Finset (ZMod Q)) :
    (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q = T.card * Fintype.card (σ → ZMod Q) := by
  have h_step_10179 : (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T) =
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
  rw [h_step_10179, Fintype.card_piFinset, Fintype.card_pi,
    Fintype.prod_eq_mul_prod_compl α, Fintype.prod_eq_mul_prod_compl α]
  have h1 : ∏ x ∈ ({α}ᶜ : Finset σ), (if x = α then T else Finset.univ).card =
      ∏ x ∈ ({α}ᶜ : Finset σ), Fintype.card (ZMod Q) := by
    refine Finset.prod_congr rfl fun β hβ => ?_
    have hβα : β ≠ α := by simpa using hβ
    simp [hβα]
  rw [h1]
  simp only [ZMod.card, eq_self_iff_true, ↓reduceIte]
  ring

theorem card_le_lem_326 {Q q : ℕ} [NeZero Q] (h_step_3981 : q ≤ Q) :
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

theorem card_lem_12 {σ : Type} [Fintype σ] [DecidableEq σ] {q Q : ℕ} [NeZero q] [NeZero Q] (h_step_3981 : q ≤ Q) :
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
    rw [zmod_finset_eq_lem_4]
    exact Nat.mul_le_mul_right _ (card_le_lem_326 h_step_3981)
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
theorem finset_card_le_lem_39 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act act' : Γ → Δ → Γ) (aux_sym_8494 : Finset Δ)
    (h : ∀ a d, d ∉ aux_sym_8494 → act' a d = act a d) :
    (Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card ≤ Fintype.card Γ * aux_sym_8494.card := by
  calc (Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card
      ≤ ((Finset.univ : Finset Γ) ×ˢ aux_sym_8494).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_univ, true_and]
        by_contra hd
        exact hp (h p.1 p.2 hd)
    _ = Fintype.card Γ * aux_sym_8494.card := by rw [Finset.card_product, Finset.card_univ]

theorem aux_le_lem_2950 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) : 2 * aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have hsplit : aux_sym_7357.aux_decl_302 sc 5 = sc.T ^ ((80 : ℝ) / 243) * aux_sym_7357.aux_decl_302 sc 1 := by
    simp only [aux_sym_7357.aux_decl_302]
    rw [← Real.rpow_add aux_sym_4786]
    congr 1
    norm_num
  have h2 : (2 : ℝ) ≤ sc.T ^ ((80 : ℝ) / 243) := by
    have aux_sym_5406 : (sc.T ^ ((80 : ℝ) / 243)) ^ (243 : ℕ) = sc.T ^ (80 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le, ← Real.rpow_natCast]
      norm_num
    have h_step_34892 : (2 : ℝ) ^ (243 : ℕ) ≤ sc.T ^ (80 : ℕ) :=
      le_trans (le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 243)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 243 ≤ 5000))) hT.1) (le_self_pow₀ aux_sym_9572 (by norm_num))
    rw [← aux_sym_5406] at h_step_34892
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h_step_34892
  have he : 0 ≤ aux_sym_7357.aux_decl_302 sc 1 := by
    simp only [aux_sym_7357.aux_decl_302]
    positivity
  rw [hsplit]
  nlinarith

end aux_sym_10207.AuxNs200.MeasureZmodNs7

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

def logSqrtCardDef_12 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η Θ : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ} {σ : Type}
    [Fintype σ] [DecidableEq σ] {Q Q₂ q₂ : ℕ} [NeZero Q] [NeZero Q₂] [NeZero q₂] {g : σ → aux_sym_2427}
    {ξ : AuxStruct302 w (aux_sym_5838.Box fun _ : σ => Q)} {δ δ' S Λ e : ℝ},
    aux_sym_5838.aux_sym_6649 c Θ sc h η (Fintype.card σ) → aux_sym_5838.AuxNs2680 w sc h η m k₀ k₁ lo U zc → (∀ α, (g α).AuxNs149 m k₀ k₁) →
    zc ≤ Real.log q₂ → (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ → lo ≤ Real.log Q₂ → Real.log Q₂ ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) → 0 ≤ e → 0 ≤ Λ →
    (∀ J : ∀ α, w.AuxNs3805 sc Q₂ ((g α).aux_sym_3831 h η), Le zmodDef_292 ξ (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) δ) →
    Le (fun a d => zmodDef_292 a (-d)) ξ (AuxStruct302.aux_sym_8746 1 : AuxStruct302 w (aux_sym_5838.Box fun _ : σ => Q₂)) δ' → AuxNs462 ξ S Λ e →
    ∀ ζ : ∀ α, ZmodDistLogStruct2 w sc q₂ ((g α).aux_sym_3831 h η), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le zmodDef_292 ξ (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
        (δ + δ' + C * (e + Λ * aux_sym_9833.aux_sym_406 (Fintype.card σ * sc.T ^ (-10 : ℝ)) S) +
          C * aux_sym_7357.aux_decl_302 sc 5 * Real.sqrt (Fintype.card σ))

theorem aux_lem_18475 : logSqrtCardDef_12 := by
  refine ⟨0, 1, ?_⟩
  intro w sc h η Θ m k₀ k₁ lo U zc σ _ _ Q Q₂ q₂ _ _ _ g ξ δ δ' S Λ e h_step_31412 hSup hg _ h_step_3981 hlo hLU hUT _ _ aux_sym_5952 hP
    hM ζ hζ
  have hT := h_step_31412.aux_sym_4140
  have hσ := h_step_31412.aux_sym_2731
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have h_step_31699 : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg aux_sym_4786.le]
    norm_cast
  have aux_sym_5010 : q₂ ≤ Q₂ := by
    have hle : (q₂ : ℝ) ≤ Q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901) h_step_3981
    exact_mod_cast hle
  have h_step_49029 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := hLU.trans hUT
  let J : ∀ α, w.AuxNs3805 sc Q₂ ((g α).aux_sym_3831 h η) := fun α =>
    Classical.choice ((hSup (g α) (hg α)).1 Q₂ hlo hLU)
  let R := zmodNnrealDef_24 1 (fun _ : σ => q₂) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)
  have hf : AuxNs234 (fun V : (aux_sym_5838.Box fun _ : σ => q₂) × (aux_sym_5838.Box fun _ : σ => Q₂) =>
      (zmodDef_292 V.2 V.1 : aux_sym_5838.Box fun _ : σ => Q₂)) := MeasureZmodNs7.zmod_lem_135
  have h1 := MeasureZmodNs7.aux_lem_1631 (y' := R)
    (aux_lem_278 (aux_lem_28672 (aux_sym_5952 J) hf)
      (AuxNs207.aux_sym_254 Prod.snd AuxNs207.aux_lem_22134 (AuxStruct302.aux_sym_8746 1 : AuxStruct302 w (aux_sym_5838.Box fun _ : σ => Q₂)))) rfl
  have h_step_39879 : ∀ Z : aux_sym_1797 → aux_sym_5838.Box (fun _ : σ => Q₂),
      aux_sym_9505 w.A.toAuxStruct53 (fun o => (Equiv.neg (aux_sym_5838.Box fun _ : σ => Q₂)) (Z o)) = aux_sym_9505 w.A.toAuxStruct53 Z := by
    intro Z
    refine aux_eq_lem_12077 (fun o o' h_step_49727 => ?_) (fun o o' h_step_49727 => ?_)
    · rw [h_step_49727]
    · exact (Equiv.neg (aux_sym_5838.Box fun _ : σ => Q₂)).injective h_step_49727
  have h2 := MeasureZmodNs7.aux_lem_1631 (y' := R)
    (aux_lem_278 (aux_lem_28672 (aux_lem_28672 hP (AuxNs207.aux_lem_18682 (Equiv.neg (aux_sym_5838.Box fun _ : σ => Q₂))))
      (AuxNs207.aux_lem_22134 (Φ := aux_sym_5838.Box fun _ : σ => q₂)))
      (AuxNs207.aux_sym_254 _ hf (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302))) (by
        funext V
        simp only [R, AuxNs207.add, AuxStruct302.auxDef_12680, AuxNs207.aux_sym_254, AuxStruct302.aux_sym_254, AuxStruct302.aux_sym_8746, zmodNnrealDef_24, h_step_39879]
        exact aux_sym_10020.aux_sym_7494 _ _)
  let back : (aux_sym_5838.Box fun _ : σ => Q) → (aux_sym_5838.Box fun _ : σ => q₂) × (aux_sym_5838.Box fun _ : σ => Q₂) →
      aux_sym_5838.Box fun _ : σ => Q := fun a V α => a α - (((V.2 α).val : ℕ) : ZMod Q)
  have h2' := aux_lem_28291 (act' := back) h2
    (fun a V => by funext α; simp [back, zmodDef_292])
    (fun a V => by funext α; simp [back, zmodDef_292])
  have h3 := aux_lem_6171 h1 h2'
  set aux_sym_8494 : Finset ((σ → ZMod q₂) × (σ → ZMod Q₂)) :=
    Finset.univ.filter fun V => ∃ α, Q₂ ≤ (V.2 α).val + (V.1 α).val with h_step_21078
  have h_step_40890 := MeasureZmodNs7.finset_card_le_lem_39 (Γ := aux_sym_5838.Box fun _ : σ => Q)
    (fun a V => back (zmodDef_292 a (zmodDef_292 V.2 V.1)) V) (fun a V => zmodDef_292 a V.1) aux_sym_8494
    (fun a V hV => by
      simp only [h_step_21078, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_le] at hV
      exact (MeasureZmodNs7.zmod_eq_lem_256 a V.1 V.2 aux_sym_5010 hV).symm)
  have hM' : (Fintype.card σ : ℝ) ≤ sc.T ^ 10 := by
    calc (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hσ
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
      _ ≤ sc.T ^ 10 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have hτ1 : (Fintype.card σ : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
    rw [h_step_31699, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hM'
  have h_step_3873 := MeasureZmodNs7.card_lem_12 (σ := σ) aux_sym_5010
  have h_step_17208 : (0 : ℝ) < Q₂ := by exact_mod_cast NeZero.pos Q₂
  have h_step_45152 : (q₂ : ℝ) ≤ sc.T ^ (-10 : ℝ) * Q₂ := by
    rw [h_step_31699, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h_step_3981
  have h_step_36730 : (aux_sym_8494.card : ℝ) ≤
      Fintype.card σ * sc.T ^ (-10 : ℝ) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
    have hw : (aux_sym_8494.card : ℝ) * Q₂ ≤ Fintype.card σ * q₂ * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
      exact_mod_cast h_step_3873
    refine le_of_mul_le_mul_right (hw.trans ?_) h_step_17208
    calc (Fintype.card σ : ℝ) * q₂ * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂))
        ≤ Fintype.card σ * (sc.T ^ (-10 : ℝ) * Q₂) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
          gcongr
      _ = _ := by ring
  have h4 := of_finset_card_lem_15 h3 (act' := fun (a : aux_sym_5838.Box fun _ : σ => Q)
      (V : (aux_sym_5838.Box fun _ : σ => q₂) × (aux_sym_5838.Box fun _ : σ => Q₂)) => zmodDef_292 a V.1)
    (τ := (Fintype.card σ : ℝ) * sc.T ^ (-10 : ℝ))
    (fun V => ⟨fun a b hab => funext fun α => by simpa [zmodDef_292] using congrFun hab α,
      fun b => ⟨fun α => b α - (((V.1 α).val : ℕ) : ZMod Q), funext fun α => by simp [zmodDef_292]⟩⟩)
    (by positivity) hτ1 (by
      refine le_trans (Nat.cast_le.2 h_step_40890) ?_
      rw [Nat.cast_mul]
      calc (Fintype.card (aux_sym_5838.Box fun _ : σ => Q) : ℝ) * aux_sym_8494.card
          ≤ Fintype.card (aux_sym_5838.Box fun _ : σ => Q) *
              (Fintype.card σ * sc.T ^ (-10 : ℝ) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂))) := by
            gcongr
        _ = _ := by ring) hM
  have h5 := aux_lem_29895 (h_step_36240 := zmodDef_292) (fun a p => rfl) h4
  have aux_sym_10106 := aux_lem_32163 h5 (aux_sym_7357.card_of_log_nnreal_lem_5 (qs := fun _ : σ => q₂) (Qs := fun _ : σ => Q₂)
    (as := fun α => (g α).aux_sym_3831 h η) (fun _ => h_step_3981) (fun _ => h_step_49029) hT hσ J hζ)
  refine aux_lem_29511 aux_sym_10106 ?_
  have h_step_1806 := mul_le_mul_of_nonneg_right (MeasureZmodNs7.aux_le_lem_2950 hT)
    (Real.sqrt_nonneg (Fintype.card σ : ℝ))
  linarith

end aux_sym_10207.AuxNs200
