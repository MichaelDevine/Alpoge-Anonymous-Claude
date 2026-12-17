module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField10

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs791

open Polynomial Module

namespace AuxNs4168

theorem intermediate_field_poly_le_of_coeff_lem_2 (M : IntermediateField ℚ aux_sym_335) [FiniteDimensional ℚ M]
    (g : aux_sym_335[X]) (hg : g ≠ 0) (hc : ∀ i, g.coeff i ∈ M) (r : aux_sym_335) (hr : g.IsRoot r) :
    ∃ M' : IntermediateField ℚ aux_sym_335, M ≤ M' ∧ FiniteDimensional ℚ M' ∧
      finrank ℚ M' ≤ g.natDegree * finrank ℚ M ∧ r ∈ M' := by
  obtain ⟨g', hg'⟩ : g ∈ Polynomial.lifts (algebraMap M aux_sym_335) :=
    (Polynomial.lifts_iff_coeff_lifts g).2 fun n => ⟨⟨g.coeff n, hc n⟩, rfl⟩
  have aux_sym_5060 : map (algebraMap M aux_sym_335) g' = g := hg'
  have aux_sym_8921 : g'.natDegree = g.natDegree := by
    rw [← aux_sym_5060, natDegree_map_eq_of_injective (algebraMap M aux_sym_335).injective]
  have h_step_32055 : g' ≠ 0 := by rintro rfl; exact hg (by simp [← aux_sym_5060])
  have aux_sym_5102 : aeval r g' = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, aux_sym_5060]; exact hr
  have hint : IsIntegral M r := (show IsAlgebraic M r from ⟨g', h_step_32055, aux_sym_5102⟩).isIntegral
  set E := IntermediateField.adjoin M ({r} : Set aux_sym_335) with hE
  have h_step_37586 : FiniteDimensional M E := IntermediateField.adjoin.finiteDimensional hint
  have hfin : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ M E
  refine ⟨E.restrictScalars ℚ, fun x hx => ?_, hfin, ?_, ?_⟩
  · rw [IntermediateField.mem_restrictScalars]
    exact E.algebraMap_mem ⟨x, hx⟩
  · have h_step_31574 : Module.Free M E := Module.Free.of_divisionRing M E
    have hmul : finrank ℚ M * finrank M E = finrank ℚ E := Module.finrank_mul_finrank ℚ M E
    have hle : finrank M E ≤ g.natDegree := by
      rw [hE, IntermediateField.adjoin.finrank hint, ← aux_sym_8921]
      exact natDegree_le_of_dvd (minpoly.dvd M r aux_sym_5102) h_step_32055
    calc finrank ℚ (E.restrictScalars ℚ) = finrank ℚ E := rfl
      _ = finrank ℚ M * finrank M E := hmul.symm
      _ ≤ g.natDegree * finrank ℚ M := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hle
  · exact IntermediateField.mem_adjoin_simple_self M r

theorem intermediate_field_poly_ne_zero_lem (n : ℕ) : ∀ (M : IntermediateField ℚ aux_sym_335) [FiniteDimensional ℚ M]
    (f : aux_sym_335[X]), f ≠ 0 → f.natDegree ≤ n → (∀ i, f.coeff i ∈ M) →
    ∃ M' : IntermediateField ℚ aux_sym_335, M ≤ M' ∧ FiniteDimensional ℚ M' ∧
      finrank ℚ M' ≤ n.factorial * finrank ℚ M ∧ ∀ r, f.IsRoot r → r ∈ M' := by
  induction n with
  | zero =>
    intro M _ f hf hn _
    refine ⟨M, le_rfl, inferInstance, by simp, fun r hr => ?_⟩
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hn)] at hr hf
    exact absurd (by simpa using hr) (by simpa using hf)
  | succ n ih =>
    intro M _ f hf hn hc
    by_cases aux_sym_5102 : ∃ r, f.IsRoot r
    · obtain ⟨r, hr⟩ := aux_sym_5102
      obtain ⟨M₁, hM₁, h_step_31306, h_step_24199, hr₁⟩ := intermediate_field_poly_le_of_coeff_lem_2 M f hf hc r hr
      set q := f /ₘ (X - C r) with hq
      have hfq : (X - C r) * q = f := mul_divByMonic_eq_iff_isRoot.2 hr
      have aux_sym_2439 : q ≠ 0 := by rintro h; rw [h, mul_zero] at hfq; exact hf hfq.symm
      have h_step_32603 : q.natDegree ≤ n := by
        rw [hq, natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]; omega
      have hqc : ∀ i, q.coeff i ∈ M₁ := fun i => by
        rw [hq, coeff_divByMonic_X_sub_C]
        exact sum_mem fun j _ => mul_mem (pow_mem hr₁ _) (hM₁ (hc j))
      obtain ⟨M₂, hM₂, h_step_39470, h_step_28006, h_step_23139⟩ := ih M₁ q aux_sym_2439 h_step_32603 hqc
      refine ⟨M₂, hM₁.trans hM₂, h_step_39470, ?_, fun s hs => ?_⟩
      · calc finrank ℚ M₂ ≤ n.factorial * finrank ℚ M₁ := h_step_28006
          _ ≤ n.factorial * ((n + 1) * finrank ℚ M) :=
            Nat.mul_le_mul_left _ (h_step_24199.trans (Nat.mul_le_mul_right _ hn))
          _ = (n + 1).factorial * finrank ℚ M := by rw [Nat.factorial_succ]; ring
      · rw [← hfq, IsRoot, eval_mul, mul_eq_zero, eval_sub, eval_X, eval_C, sub_eq_zero] at hs
        rcases hs with rfl | hs
        · exact hM₂ hr₁
        · exact h_step_23139 s hs
    · push Not at aux_sym_5102
      exact ⟨M, le_rfl, inferInstance,
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _), fun r hr => absurd hr (aux_sym_5102 r)⟩

end AuxNs4168

open AuxNs4168 in
theorem aux_lem_25666 : AuxNs4168 := by
  intro K δ f _ hδ hf aux_sym_8921 hc
  have hg : (X ^ 12 - C (δ ^ 12) : aux_sym_335[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) _
  have aux_sym_8786 : ∀ i, (X ^ 12 - C (δ ^ 12) : aux_sym_335[X]).coeff i ∈ K := fun i => by
    rw [coeff_sub, coeff_X_pow, coeff_C]
    split_ifs <;> simp [hδ, sub_mem, one_mem, zero_mem]
  have hgr : (X ^ 12 - C (δ ^ 12) : aux_sym_335[X]).IsRoot δ := by simp
  obtain ⟨K₁, hK₁, h_step_31306, h_step_24199, hδ₁⟩ := intermediate_field_poly_le_of_coeff_lem_2 K _ hg aux_sym_8786 δ hgr
  rw [natDegree_X_pow_sub_C] at h_step_24199
  obtain ⟨L, hL, h_step_25778, h_step_13698, hroots⟩ := intermediate_field_poly_ne_zero_lem 3 K₁ f hf aux_sym_8921 fun i => hK₁ (hc i)
  refine ⟨L, hK₁.trans hL, h_step_25778, ?_, hL hδ₁, hroots⟩
  calc finrank ℚ L ≤ Nat.factorial 3 * finrank ℚ K₁ := h_step_13698
    _ ≤ 6 * (12 * finrank ℚ K) := Nat.mul_le_mul (by decide) h_step_24199
    _ = 72 * finrank ℚ K := by ring

end AuxNs3019.AuxNs6114.AuxNs791
