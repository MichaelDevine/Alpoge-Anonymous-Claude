module
public import Proofs.Topology.PrimeTendstoNhds3

@[expose] public section

namespace aux_sym_5167.AuxNs3164

namespace AuxNs5697

private lemma aux_le_lem_8522 {J i y : ℕ} (aux_sym_5952 : 0 < J) (hi : 1 ≤ i) (h : (i - 1) / J = y) :
    y * J < i ∧ i ≤ y * J + J := by
  subst h
  have h1 := Nat.div_mul_le_self (i - 1) J
  have h2 := Nat.lt_div_mul_add (a := i - 1) aux_sym_5952
  omega

private lemma card_le_of_finset_lem_56 {J t : ℕ} (aux_sym_5952 : 0 < J) (S : Finset ℕ)
    (hS : ∀ i ∈ S, 1 ≤ i ∧ i ≤ t) :
    S.card < (S.filter (fun i => i ≤ t / J * J)).card + J := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun i => i ≤ t / J * J)
  have hsub : S.filter (fun i => ¬ i ≤ t / J * J) ⊆ Finset.Ioc (t / J * J) t := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Ioc]
    exact ⟨by omega, (hS i hi.1).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  have h2 := Nat.lt_div_mul_add (a := t) aux_sym_5952
  omega

end AuxNs5697

open AuxNs5697 in
theorem aux_lem_5053 : AuxNs5697 := by
  intro J t S aux_sym_5952 hJt hS hcard
  have h_step_35628 : 0 < J := aux_sym_5952
  set B := t / J with h_step_18648
  have hJB : J ≤ B := by
    rw [h_step_18648, Nat.le_div_iff_mul_le h_step_35628]
    nlinarith
  have hB0 : 0 < B := lt_of_lt_of_le h_step_35628 hJB
  have h_step_29197 : B * J ≤ t := Nat.div_mul_le_self t J
  set S' := S.filter (fun i => i ≤ B * J) with h_step_9936
  have hlt : S.card < S'.card + J := card_le_of_finset_lem_56 h_step_35628 S hS
  have hmaps : ∀ i ∈ S', (i - 1) / J ∈ Finset.range B := by
    intro i hi
    rw [h_step_9936, Finset.mem_filter] at hi
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul h_step_35628]
    have := (hS i hi.1).1
    omega
  have aux_sym_8036 : (Finset.range B).Nonempty := Finset.nonempty_range_iff.mpr hB0.ne'
  have hmul : (Finset.range B).card • ((S'.card : ℝ) / B) ≤ (S'.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul]
    have h_step_46061 : (0 : ℝ) < B := by exact_mod_cast hB0
    rw [mul_div_cancel₀ _ h_step_46061.ne']
  obtain ⟨y, hy, h_step_33460⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps aux_sym_8036 hmul
  rw [Finset.mem_range] at hy
  refine ⟨y * J, ?_, ?_⟩
  · have : (y + 1) * J ≤ B * J := Nat.mul_le_mul_right J hy
    nlinarith
  · have hsub : S'.filter (fun i => (i - 1) / J = y) ⊆
        S.filter (fun i => y * J < i ∧ i ≤ y * J + J) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      have hiS : i ∈ S := (Finset.mem_filter.mp hi.1).1
      exact ⟨hiS, aux_le_lem_8522 h_step_35628 (hS i hiS).1 hi.2⟩
    have hle : ((S'.filter (fun i => (i - 1) / J = y)).card : ℝ) ≤
        ((S.filter (fun i => y * J < i ∧ i ≤ y * J + J)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine le_trans ?_ (le_trans h_step_33460 hle)
    have h_step_46061 : (0 : ℝ) < B := by exact_mod_cast hB0
    rw [le_div_iff₀ h_step_46061]
    have h_step_50832 : (J : ℝ) ≤ B := by exact_mod_cast hJB
    have h_step_44065 : (B : ℝ) * J ≤ t := by exact_mod_cast h_step_29197
    have h_step_22124 : (S.card : ℝ) < S'.card + J := by exact_mod_cast hlt
    have aux_sym_4200 : ((J : ℝ) / 7 - 1) * B = (B * J) / 7 - B := by ring
    rw [aux_sym_4200]
    linarith

end aux_sym_5167.AuxNs3164
