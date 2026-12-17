import Mathlib

set_option autoImplicit false

namespace AuxNs604.aux_sym_956
open Finset

noncomputable def aux_sym_294 (t x : ℝ) : ℝ := if x ≤ t then 1 else 0

theorem aux_le_lem_4307 (t x : ℝ) : 0 ≤ aux_sym_294 t x := by unfold aux_sym_294; split_ifs <;> norm_num

theorem aux_le_lem_7151 (t x : ℝ) : aux_sym_294 t x ≤ 1 := by unfold aux_sym_294; split_ifs <;> norm_num

theorem aux_le_lem_799 (m : ℝ) (V : Finset ℝ) : (∀ x ∈ V, x ≤ m) →
    ∃ δ : ℝ → ℝ, (∀ t, 0 ≤ δ t) ∧ (∀ x ∈ V, x = m - ∑ t ∈ V, δ t * aux_sym_294 t x) ∧
      (∀ t ∈ V, t + δ t ≤ m ∧ ∀ x ∈ V, x ≤ t ∨ t + δ t ≤ x) ∧
      ∀ v, v ≤ m → (∀ x ∈ V, v ≤ x) → v ≤ m - ∑ t ∈ V, δ t := by
  classical
  induction V using Finset.induction_on_min with
  | empty => exact fun _ => ⟨fun _ => 0, fun _ => le_rfl, by simp, by simp, by simp⟩
  | insert a V ha ih =>
    intro hm
    obtain ⟨δ, h0, h1, h2, h3⟩ := ih fun x hx => hm x (mem_insert_of_mem hx)
    have h_step_34449 : a ∉ V := fun h => lt_irrefl _ (ha a h)
    have hμ := h3 a (hm a (mem_insert_self _ _)) fun x hx => (ha x hx).le
    have hs0 : 0 ≤ ∑ t ∈ V, δ t := sum_nonneg fun t _ => h0 t
    have hx' : ∀ x ∈ V, m - ∑ t ∈ V, δ t ≤ x := fun x hx => by
      have : ∑ t ∈ V, δ t * aux_sym_294 t x ≤ ∑ t ∈ V, δ t :=
        sum_le_sum fun t _ => mul_le_of_le_one_right (h0 t) (aux_le_lem_7151 t x)
      linarith [h1 x hx]
    have aux_sym_10764 : ∀ t ∈ V, Function.update δ a (m - ∑ t ∈ V, δ t - a) t = δ t := fun t ht =>
      Function.update_of_ne (ha t ht).ne' _ _
    refine ⟨Function.update δ a (m - ∑ t ∈ V, δ t - a), fun t => ?_, fun x hx => ?_, fun t ht => ?_, fun v _ aux_sym_6589 => ?_⟩
    · by_cases h : t = a
      · rw [h, Function.update_self]; linarith
      · rw [Function.update_of_ne h]; exact h0 t
    · have hc : ∑ t ∈ V, Function.update δ a (m - ∑ t ∈ V, δ t - a) t * aux_sym_294 t x = ∑ t ∈ V, δ t * aux_sym_294 t x :=
        sum_congr rfl fun t ht => by rw [aux_sym_10764 t ht]
      rw [sum_insert h_step_34449, Function.update_self, hc]
      rcases mem_insert.1 hx with rfl | hx
      · have : ∑ t ∈ V, δ t * aux_sym_294 t x = ∑ t ∈ V, δ t :=
          sum_congr rfl fun t ht => by rw [aux_sym_294, if_pos (ha t ht).le, mul_one]
        rw [this, aux_sym_294, if_pos le_rfl]; ring
      · rw [aux_sym_294, if_neg (not_le.2 (ha x hx))]; linarith [h1 x hx]
    · rcases mem_insert.1 ht with rfl | ht'
      · rw [Function.update_self]
        refine ⟨by linarith, fun x hx => ?_⟩
        rcases mem_insert.1 hx with rfl | hx
        · exact .inl le_rfl
        · exact .inr (by linarith [hx' x hx])
      · rw [aux_sym_10764 t ht']
        refine ⟨(h2 t ht').1, fun x hx => ?_⟩
        rcases mem_insert.1 hx with rfl | hx
        · exact .inl (ha t ht').le
        · exact (h2 t ht').2 x hx
    · rw [sum_insert h_step_34449, Function.update_self, sum_congr rfl aux_sym_10764]
      linarith [aux_sym_6589 a (mem_insert_self _ _)]

theorem aux_sym_8131 {α β : Type} [Fintype α] [Fintype β] (Ψ : (α → β → ℝ) →ₗ[ℝ] ℝ) (D : α → β → ℝ) {m κ W : ℝ}
    (hκ : 0 ≤ κ) (h_step_30850 : 0 ≤ W) (h1 : Ψ (fun _ _ => 1) = 0) (hm : ∀ a b, D a b ≤ m)
    (hW : ∀ t, Ψ (fun a b => aux_sym_294 t (D a b)) ≤ W)
    (h : ∀ t, t < m → (∃ a b, D a b ≤ t) → (∀ a b, D a b ≤ t ∨ t + κ < D a b) → Ψ (fun a b => aux_sym_294 t (D a b)) ≤ 0) :
    -(Fintype.card (α × β) * (κ * W)) ≤ Ψ D := by
  classical
  set V : Finset ℝ := univ.image fun p : α × β => D p.1 p.2 with hV
  have hmem : ∀ a b, D a b ∈ V := fun a b => mem_image.2 ⟨(a, b), mem_univ _, rfl⟩
  obtain ⟨δ, h0, hrep, aux_sym_3898, -⟩ := aux_le_lem_799 m V fun x hx => by
    obtain ⟨p, -, rfl⟩ := mem_image.1 hx
    exact hm _ _
  have hD : D = m • (fun _ _ => (1 : ℝ)) - ∑ t ∈ V, δ t • fun a b => aux_sym_294 t (D a b) := by
    funext a b
    simpa [Finset.sum_apply] using hrep _ (hmem a b)
  have hΨ : Ψ D = -∑ t ∈ V, δ t * Ψ fun a b => aux_sym_294 t (D a b) := by
    conv_lhs => rw [hD]
    simp only [map_sub, map_sum, map_smul, h1, smul_eq_mul, mul_zero, zero_sub]
  have h_step_12338 : ∀ t ∈ V, δ t * Ψ (fun a b => aux_sym_294 t (D a b)) ≤ κ * W := fun t ht => by
    by_cases hδ : δ t ≤ κ
    · exact (mul_le_mul_of_nonneg_left (hW t) (h0 t)).trans (mul_le_mul_of_nonneg_right hδ h_step_30850)
    · have aux_sym_5513 := not_le.1 hδ
      obtain ⟨p, -, hp⟩ := mem_image.1 ht
      have := h t (by linarith [(aux_sym_3898 t ht).1]) ⟨p.1, p.2, hp.le⟩ fun a b =>
        ((aux_sym_3898 t ht).2 _ (hmem a b)).imp_right fun h => by linarith
      exact (mul_nonpos_of_nonneg_of_nonpos (h0 t) this).trans (mul_nonneg hκ h_step_30850)
  have hsum := sum_le_card_nsmul V _ _ h_step_12338
  have hcard : (V.card : ℝ) ≤ Fintype.card (α × β) := by exact_mod_cast card_image_le
  rw [nsmul_eq_mul] at hsum
  rw [hΨ]
  nlinarith [mul_nonneg hκ h_step_30850]

end AuxNs604.aux_sym_956
