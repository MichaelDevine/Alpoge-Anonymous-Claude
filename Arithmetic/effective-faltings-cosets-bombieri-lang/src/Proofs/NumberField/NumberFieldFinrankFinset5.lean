module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank22

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 NumberField Height Module

private lemma aux_lem_2550 {F : Type} [Field F] {x : F} (hx : x ≠ 0) {i j : ℕ}
    (hij : i < j) (h : x ^ i = x ^ j) : IsOfFinOrder x := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
  have hxi : x ^ i ≠ 0 := pow_ne_zero i hx
  have hmul : x ^ i * x ^ (j - i) = x ^ i * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hij.le, mul_one, h]
  exact mul_left_cancel₀ hxi hmul

private lemma le_of_number_field_lem_49 {F : Type} [Field F] [NumberField F] {x : F} {M : ℕ}
    (hx : (M + 1 : ℝ) * logHeight₁ x < 1) {k : ℕ} (hk : k ≤ M) : logHeight₁ (x ^ k) ≤ 1 := by
  rw [logHeight₁_pow]
  have h0 := zero_le_logHeight₁ x
  have hk' : (k : ℝ) ≤ M := by exact_mod_cast hk
  nlinarith

private lemma of_number_field_lem_73 {F : Type} [Field F] [NumberField F]
    {M : ℕ} (hM : {t : F | logHeight₁ t ≤ 1}.encard ≤ M) {x : F} (hx0 : x ≠ 0)
    (hx : (M + 1 : ℝ) * logHeight₁ x < 1) : IsOfFinOrder x := by
  have hinj : ¬ Set.InjOn (fun k : ℕ => x ^ k) (Finset.range (M + 1) : Set ℕ) := by
    intro hinj
    have himage : (fun k : ℕ => x ^ k) '' (Finset.range (M + 1) : Set ℕ) ⊆
        {t : F | logHeight₁ t ≤ 1} := by
      rintro _ ⟨k, hk, rfl⟩
      exact le_of_number_field_lem_49 hx (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hcard := (Set.encard_le_encard himage).trans hM
    rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at hcard
    have hle : M + 1 ≤ M := by exact_mod_cast hcard
    omega
  simp only [Set.InjOn, not_forall] at hinj
  obtain ⟨i, -, j, -, hij, aux_sym_8036⟩ := hinj
  rcases lt_or_gt_of_ne aux_sym_8036 with h | h
  · exact aux_lem_2550 hx0 h hij
  · exact aux_lem_2550 hx0 h hij.symm

theorem aux_lem_30903 : auxDef_8138 := by
  intro B hB d F _ _ hF x hx0 hfin
  set M : ℕ := ∑ e ∈ Finset.range (d + 1), B e 1 with h_step_20107
  have hconst : (finsetSumDef_8 B d : ℝ) = ((d : ℝ) + 1) * ((M : ℝ) + 1) := by
    simp only [finsetSumDef_8, h_step_20107]
    push_cast
    ring
  rw [hconst]
  by_contra hlt
  rw [not_le] at hlt
  apply hfin
  have h_step_18645 : B (finrank ℚ F) 1 ≤ M :=
    Finset.single_le_sum (f := fun e => B e 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hF))
  have h_step_40890 : {t : F | logHeight₁ t ≤ 1}.encard ≤ B (finrank ℚ F) 1 := by
    have h := hB (finrank ℚ F) 1 F rfl
    simpa only [Nat.cast_one] using h
  have hM : {t : F | logHeight₁ t ≤ 1}.encard ≤ M :=
    h_step_40890.trans (by exact_mod_cast h_step_18645)
  refine of_number_field_lem_73 hM hx0 ?_
  have hn : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnd : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hF
  have hlh : logHeight₁ x < 1 / (((d : ℝ) + 1) * ((M : ℝ) + 1)) * finrank ℚ F := by
    rwa [ht, div_lt_iff₀ hn] at hlt
  have h_step_2030 : ((M : ℝ) + 1) * (1 / (((d : ℝ) + 1) * ((M : ℝ) + 1)) * finrank ℚ F) =
      finrank ℚ F / (d + 1) := by
    field_simp
  have h_step_13577 : (finrank ℚ F : ℝ) / (d + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  calc ((M : ℝ) + 1) * logHeight₁ x
      < ((M : ℝ) + 1) * (1 / (((d : ℝ) + 1) * ((M : ℝ) + 1)) * finrank ℚ F) := by
        gcongr
    _ = finrank ℚ F / (d + 1) := h_step_2030
    _ < 1 := h_step_13577

end AuxNs3019
