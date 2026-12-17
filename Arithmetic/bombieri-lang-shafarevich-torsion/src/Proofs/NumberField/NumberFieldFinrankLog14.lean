module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix12

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain Module Height AuxNs6654

theorem aux_lem_20842 : auxDef_10991 := by
  intro M₁ C₁ D aux_sym_2857 hT hA hB g n
  obtain ⟨hM₁, h_step_7668⟩ := hT (8 * g) n
  refine ⟨by positivity, dvd_mul_right 8 _, fun M hM hdvd d => ?_⟩
  have h_step_21241 : 8 ∣ M := (dvd_mul_right 8 _).trans hdvd
  have h1 : M₁ (8 * g) n ∣ M := (dvd_mul_left _ 8).trans hdvd
  intro K _ X S σ U t u hK hX h_step_52168 aux_sym_4200
  obtain ⟨L, _, i, τ, y, N, R, hKL, hτ, hy, h_step_6363, hfac, aux_sym_7472⟩ :=
    hA g M hM h_step_21241 d K X S σ U t u hK hX h_step_52168 aux_sym_4200
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, h_step_6363, hfac, ?_⟩
  have hθ := h_step_7668 M hM h1 (finrank ℚ L) τ hτ L i y rfl hy
  have hdisc := hB (D g M d) d K L hKL hK h_step_6363 S aux_sym_7472
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have aux_sym_3753 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  set aux_sym_9258 : ℕ → ℝ := fun k => (C₁ (8 * g) n M k : ℝ) with h_step_20556
  have h_step_47369 : aux_sym_9258 (finrank ℚ L) / finrank ℚ L ≤ ∑ k ∈ Finset.range (D g M d + 1), aux_sym_9258 k := by
    have b : aux_sym_9258 (finrank ℚ L) / finrank ℚ L ≤ aux_sym_9258 (finrank ℚ L) :=
      div_le_self (Nat.cast_nonneg _) aux_sym_3753
    have c : aux_sym_9258 (finrank ℚ L) ≤ ∑ k ∈ Finset.range (D g M d + 1), aux_sym_9258 k :=
      Finset.single_le_sum (f := aux_sym_9258) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le h_step_6363))
    linarith
  have aux_sym_1561 : (0 : ℝ) ≤ 8 * g + 1 / (n + 1 : ℝ) := by positivity
  have h_step_23956 : 2 * logHeight y / finrank ℚ L ≤
      (8 * g + 1 / (n + 1 : ℝ)) * (Real.log |(discr L : ℝ)| / finrank ℚ L) +
        aux_sym_9258 (finrank ℚ L) / finrank ℚ L := by
    rw [mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    push_cast at hθ
    simpa [h_step_20556] using hθ
  have hmul := mul_le_mul_of_nonneg_left hdisc aux_sym_1561
  unfold finsetSumDef_135
  simp only [h_step_20556] at h_step_47369 h_step_23956
  nlinarith

end aux_sym_5167.aux_sym_6953
