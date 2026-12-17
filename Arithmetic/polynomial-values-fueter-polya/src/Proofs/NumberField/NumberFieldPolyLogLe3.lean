module
public import Proofs.NumberField.NumberFieldPlacePolyEqZero

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_5167.V aux_sym_4157 AuxNs3019.AuxNs6255

private lemma aux_le_lem_3525 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

lemma aux_le_lem_8912 {F : Type} [Field F] (S : Set (F × F)) (f : F → F) (X : Set F) {v : F}
    (aux_sym_6589 : v ≠ 0) (hS : ∀ p ∈ S, p.2 ^ 2 = f p.1 ∧ v * p.1 ∈ X) : S.encard ≤ X.encard + X.encard := by
  let s : F → F := fun x => Classical.epsilon fun y => y ^ 2 = f x
  have hsub : S ⊆ (fun x => (v⁻¹ * x, s (v⁻¹ * x))) '' X ∪ (fun x => (v⁻¹ * x, -s (v⁻¹ * x))) '' X := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hy, hx⟩ : y ^ 2 = f x ∧ v * x ∈ X := hS _ hp
    have hs : s x ^ 2 = f x := Classical.epsilon_spec (p := fun y => y ^ 2 = f x) ⟨y, hy⟩
    have hvx : v⁻¹ * (v * x) = x := inv_mul_cancel_left₀ aux_sym_6589 x
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hy.trans hs.symm) with h | h
    · exact Or.inl ⟨v * x, hx, by dsimp only; rw [hvx, h]⟩
    · exact Or.inr ⟨v * x, hx, by dsimp only; rw [hvx, h]⟩
  calc S.encard ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ X.encard + X.encard := add_le_add (Set.encard_image_le _ _) (Set.encard_image_le _ _)

theorem aux_lem_20355 : numberFieldFinrankDef_16 := by
  intro aux_sym_6661 facts d sum F _ _ c hd hc
  obtain ⟨N₁, hN₁⟩ := number_field_finrank_ne_zero_of_sum_lem aux_sym_6661 sum 1 one_pos
  obtain ⟨C, C', h_step_6774⟩ := hN₁ d (Set.mem_singleton d)
  obtain ⟨N₂, hN₂⟩ := sum 1 one_pos
  obtain ⟨C₂, hsum⟩ := hN₂ d (Set.mem_singleton d)
  obtain ⟨AuxStruct76, h_step_24630, hh⟩ := aux_sym_6661
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log |(discr F : ℝ)| := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = ht c + max 0 (C * (1 + L)) + C' := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, B₁ = B₀ + ht c + max 0 (C₂ * (1 + L)) + N₂ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ := facts.2.1 d (AuxStruct76 * (1 + B₀ + B₁))
  refine ⟨max N₁ (N₂ + (B + B)), fun a b hΔ => ?_⟩
  by_cases h_step_41736 : (auxDef_13824 a b c).encard ≤ N₁
  · exact h_step_41736.trans (by exact_mod_cast le_max_left _ _)
  obtain ⟨u, hu, hab⟩ := h_step_6774 F a b c hd hc hΔ (not_le.1 h_step_41736)
  rw [← hL, one_mul] at hab
  have hab' : ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ B₀ := by rw [hB₀]; exact hab
  have h_step_40691 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have h_step_49070 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 ≠ 0 := by
    rw [h_step_40691]; exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have aux_sym_4717 : ∀ p ∈ auxDef_13824 a b c, (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) +
      u ^ 6 * b ∧ auxDef_8140 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * p.1) = auxDef_8140 a b p.1 := by
    intro p hp
    have h_step_25907 : (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) + u ^ 6 * b := by
      linear_combination u ^ 6 * hp.1
    exact ⟨h_step_25907, (hh F a b p.1 p.2 hp.1 hΔ).2.2.1 u hu⟩
  have hsplit : auxDef_13824 a b c ⊆ {p ∈ auxDef_13824 a b c | B₁ < auxDef_8140 a b p.1} ∪
      {p ∈ auxDef_13824 a b c | auxDef_8140 a b p.1 ≤ B₁} := fun p hp =>
    (lt_or_ge B₁ (auxDef_8140 a b p.1)).elim (fun h => Or.inl ⟨hp, h⟩) fun h => Or.inr ⟨hp, h⟩
  have hhi : {p ∈ auxDef_13824 a b c | B₁ < auxDef_8140 a b p.1}.encard ≤ N₂ := by
    by_contra hlt
    have hinj : Set.InjOn (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2))
        {p ∈ auxDef_13824 a b c | B₁ < auxDef_8140 a b p.1} := by
      rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [mul_left_cancel₀ (pow_ne_zero 2 hu) h.1, mul_left_cancel₀ (pow_ne_zero 3 hu) h.2]
    obtain ⟨p, hpT, hp⟩ := hsum F (u ^ 4 * a) (u ^ 6 * b) c
      ((fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) '' {p ∈ auxDef_13824 a b c | B₁ < auxDef_8140 a b p.1})
      hd hc h_step_49070 (by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨(aux_sym_4717 q hq.1).1, fun w aux_sym_10106 hc' ha hb hw => hq.1.2 w u aux_sym_10106 hc' ha hb ?_⟩
        rwa [← h_step_40691])
      (by rw [hinj.encard_image]; exact not_le.1 hlt)
    obtain ⟨q, hq, rfl⟩ := hpT
    rw [← hL, one_mul] at hp
    dsimp only at hp
    rw [(aux_sym_4717 q hq.1).2] at hp
    have := hq.2
    linarith
  have hlo : {p ∈ auxDef_13824 a b c | auxDef_8140 a b p.1 ≤ B₁}.encard ≤ B + B := by
    refine (aux_le_lem_8912 _ (fun x => x ^ 3 + a * x + b) {x : F | ht x ≤ AuxStruct76 * (1 + B₀ + B₁)}
      (pow_ne_zero 2 hu) fun p hp => ⟨hp.1.1, ?_⟩).trans (add_le_add (hB F hd.le) (hB F hd.le))
    obtain ⟨h_step_25907, hw⟩ := aux_sym_4717 p hp.1
    have h2 := ((hh F _ _ _ _ h_step_25907 h_step_49070).2.1)
    rw [hw] at h2
    have h3 : AuxStruct76 * (1 + ht (u ^ 4 * a) + ht (u ^ 6 * b) + auxDef_8140 a b p.1) ≤ AuxStruct76 * (1 + B₀ + B₁) :=
      mul_le_mul_of_nonneg_left (by linarith [hp.2]) h_step_24630
    have := aux_le_lem_3525 (u ^ 3 * p.2)
    show ht (u ^ 2 * p.1) ≤ AuxStruct76 * (1 + B₀ + B₁)
    linarith
  calc (auxDef_13824 a b c).encard
      ≤ {p ∈ auxDef_13824 a b c | B₁ < auxDef_8140 a b p.1}.encard +
        {p ∈ auxDef_13824 a b c | auxDef_8140 a b p.1 ≤ B₁}.encard :=
        (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ N₂ + (B + B) := add_le_add hhi hlo
    _ ≤ (max N₁ (N₂ + (B + B)) : ℕ) := by exact_mod_cast le_max_right _ _

end AuxNs3019.Integral
