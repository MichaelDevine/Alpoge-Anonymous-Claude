module
public import Proofs.Computability.CoprimeComputableFinset

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157 AuxNs3019

namespace AuxNs2950

private lemma aux_lem_29094 (hR : coprimeDef_22) (hT : AuxNs2559)
    (K : ℕ → ℕ) (hK : auxDef_4824 K) (N x y z : ℕ) (hN : K 0 + 7 ≤ N) (hx : 0 < x) (hy : 0 < y)
    (h : x ^ N + y ^ N = z ^ N) : False := by
  obtain ⟨X, Y, Z, hX, hY, hXY, h_step_31159⟩ := hR N x y z (by omega) hx hy h
  exact hT K hK N X Y Z hX hY hXY h_step_31159 hN

end AuxNs2950

open AuxNs2950 in
theorem aux_lem_14392 : AuxNs2950 := by
  intro h_step_49090 aux_sym_9278 h_step_47396 hV4 aux_sym_4670 aux_sym_2708 K κ C hK hC N hN a b a' b' hab hab' heq
  unfold auxDef_3678 at hN
  have aux_sym_6804 : N ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos b with hb | hb
  · obtain rfl : a = 0 := by omega
    subst hb
    have h0 : b' ^ N = 0 := by
      rw [zero_pow aux_sym_6804, add_zero] at heq
      omega
    have : b' = 0 := (pow_eq_zero_iff aux_sym_6804).mp h0
    omega
  rcases Nat.eq_zero_or_pos b' with hb' | hb'
  · obtain rfl : a' = 0 := by omega
    subst hb'
    have h0 : b ^ N = 0 := by
      rw [zero_pow aux_sym_6804, add_zero] at heq
      omega
    have : b = 0 := (pow_eq_zero_iff aux_sym_6804).mp h0
    omega
  rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos a' with ha' | ha'
  · subst ha ha'
    rw [zero_pow aux_sym_6804, zero_add, zero_add] at heq
    exact ⟨rfl, Nat.pow_left_injective aux_sym_6804 heq⟩
  · subst ha
    rw [zero_pow aux_sym_6804, zero_add] at heq
    exact (aux_lem_29094 h_step_49090 aux_sym_9278 K hK N a' b' b (by omega) ha' hb' heq.symm).elim
  · subst ha'
    rw [zero_pow aux_sym_6804, zero_add] at heq
    exact (aux_lem_29094 h_step_49090 aux_sym_9278 K hK N a b b' (by omega) ha hb heq).elim
  · by_cases h1 : a = a'
    · subst h1
      exact ⟨rfl, Nat.pow_left_injective aux_sym_6804 (Nat.add_left_cancel heq)⟩
    by_cases h2 : a = b'
    · subst h2
      have h_step_51704 : b ^ N = a' ^ N := by omega
      have : b = a' := Nat.pow_left_injective aux_sym_6804 h_step_51704
      omega
    exfalso
    obtain ⟨g, A, B, A', B', hg, rfl, rfl, rfl, rfl, hcop, hE⟩ :=
      h_step_47396 N a b a' b' (by omega) ha hb ha' hb' heq
    have hA : 0 < A := Nat.pos_of_mul_pos_left ha
    have hB : 0 < B := Nat.pos_of_mul_pos_left hb
    have hA' : 0 < A' := Nat.pos_of_mul_pos_left ha'
    have hB' : 0 < B' := Nat.pos_of_mul_pos_left hb'
    have h_step_10589 : A ≠ A' := fun h => h1 (by rw [h])
    have hAB' : A ≠ B' := fun h => h2 (by rw [h])
    exact aux_sym_2708 κ C hC N A B A' B' hA hB hA' hB' h_step_10589 hE (aux_sym_4670 N A B A' B' hcop)
      (hV4 N A B A' B' (by omega) hA hB hA' hB' h_step_10589 hAB' hE) (by omega)

end aux_sym_5167.AuxNs3164.AuxNs3439
