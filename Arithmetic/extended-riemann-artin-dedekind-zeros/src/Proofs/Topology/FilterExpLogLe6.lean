module
public import Proofs.Measure.MeasureFilterLog10

@[expose] public section

open scoped BigOperators

noncomputable section

namespace aux_sym_10207.Filter.aux_sym_2191

theorem exp_log_le_of_finset_lem_5 {Ω α : Type*} [Fintype Ω] [Nonempty Ω] (Y : Ω → α) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (Φ : α → ℝ) :
    aux_sym_4249.aux_sym_10343.H Y ≤ (∑ ω, Φ (Y ω)) / Fintype.card Ω + Real.log (∑ a ∈ s, Real.exp (-Φ a)) := by
  classical
  set N : ℝ := (Fintype.card Ω : ℝ) with hN
  have h_step_7190 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set I := Finset.univ.image Y with hI
  set Z : ℝ := ∑ a ∈ s, Real.exp (-Φ a) with aux_sym_5944
  have hIs : I ⊆ s := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp ha
    exact hs ω
  obtain ⟨h_step_36316⟩ := (inferInstance : Nonempty Ω)
  have h_step_13827 : 0 < Z := Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨Y h_step_36316, hs h_step_36316⟩
  have hpr : ∀ a, aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω => Y ω = a) = ((Finset.univ.filter fun ω => Y ω = a).card : ℝ) / N := by
    intro a
    unfold aux_sym_4249.aux_sym_10343.aux_sym_297
    congr 3
  have h_step_29241 : ∀ a ∈ I, 0 < aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω => Y ω = a) := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp ha
    rw [hpr]
    apply div_pos _ h_step_7190
    exact_mod_cast Finset.card_pos.mpr ⟨ω, by simp⟩
  have h_step_47938 : (∑ ω, Φ (Y ω)) / N = ∑ a ∈ I, aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω => Y ω = a) * Φ a := by
    rw [Finset.sum_comp, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hpr, nsmul_eq_mul]
    field_simp
  have aux_sym_3753 : ∑ a ∈ I, aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω => Y ω = a) = 1 := by
    have h := Finset.card_eq_sum_card_image Y (Finset.univ : Finset Ω)
    simp_rw [hpr, ← Finset.sum_div]
    rw [div_eq_one_iff_eq h_step_7190.ne', hN, Finset.card_univ.symm.trans h]
    push_cast
    rfl
  have aux_sym_2202 : ∀ a ∈ I, Real.negMulLog (aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω => Y ω = a)) ≤
      aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω => Y ω = a) * Φ a + aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω => Y ω = a) * Real.log Z
        + (Real.exp (-Φ a) / Z - aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω => Y ω = a)) := by
    intro a ha
    set p := aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω => Y ω = a)
    have hp : 0 < p := h_step_29241 a ha
    have hp' : p ≠ 0 := hp.ne'
    have hx : 0 < Real.exp (-Φ a) / (Z * p) := div_pos (Real.exp_pos _) (mul_pos h_step_13827 hp)
    have aux_sym_5417 := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div (Real.exp_pos _).ne' (mul_pos h_step_13827 hp).ne', Real.log_exp,
      Real.log_mul h_step_13827.ne' hp.ne'] at aux_sym_5417
    have h2 := mul_le_mul_of_nonneg_left aux_sym_5417 hp.le
    have h3 : p * (Real.exp (-Φ a) / (Z * p) - 1) = Real.exp (-Φ a) / Z - p := by
      field_simp
    rw [h3] at h2
    rw [Real.negMulLog]
    nlinarith [h2]
  have h_step_17336 : ∑ a ∈ I, Real.exp (-Φ a) ≤ Z :=
    Finset.sum_le_sum_of_subset_of_nonneg hIs (fun a _ _ => (Real.exp_pos _).le)
  have hH : aux_sym_4249.aux_sym_10343.H Y = ∑ a ∈ I, Real.negMulLog (aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω => Y ω = a)) := by
    unfold aux_sym_4249.aux_sym_10343.H
    rfl
  rw [hH, h_step_47938]
  calc ∑ a ∈ I, Real.negMulLog (aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω => Y ω = a))
      ≤ ∑ a ∈ I, (aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω => Y ω = a) * Φ a + aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω => Y ω = a) * Real.log Z
        + (Real.exp (-Φ a) / Z - aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω => Y ω = a))) := Finset.sum_le_sum aux_sym_2202
    _ = ∑ a ∈ I, aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω => Y ω = a) * Φ a + Real.log Z
        + ((∑ a ∈ I, Real.exp (-Φ a)) / Z - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        aux_sym_3753, ← Finset.sum_div, one_mul]
    _ ≤ ∑ a ∈ I, aux_sym_4249.aux_sym_10343.aux_sym_297 (fun ω => Y ω = a) * Φ a + Real.log Z := by
      have : (∑ a ∈ I, Real.exp (-Φ a)) / Z ≤ 1 := (div_le_one h_step_13827).mpr h_step_17336
      linarith

end aux_sym_10207.Filter.aux_sym_2191
