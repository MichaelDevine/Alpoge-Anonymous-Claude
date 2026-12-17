module
public import Proofs.Computability.CoprimeComputableFinset

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

namespace AuxNs497

theorem aux_lem_14723 {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hac : a ≠ c) (aux_sym_5150 : a ≠ d) (h : a + b = c + d) :
    AuxNs3019.finsetSumDef_128 ![a, b, -c, -d] := by
  intro s aux_sym_8036 hs
  obtain ⟨x, hx⟩ := aux_sym_8036
  obtain ⟨y, hy⟩ : ∃ y, y ∉ s := by
    by_contra! aux_sym_3246
    exact hs (Finset.eq_univ_of_forall aux_sym_3246)
  have hsum : ∑ i ∈ s, ![a, b, -c, -d] i
      = ∑ i, if i ∈ s then ![a, b, -c, -d] i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, Fin.sum_univ_four]
  have aux_sym_7472 : (0 : Fin 4) ∈ s ∨ (1 : Fin 4) ∈ s ∨ (2 : Fin 4) ∈ s ∨ (3 : Fin 4) ∈ s := by
    fin_cases x <;> simp_all
  have hout : (0 : Fin 4) ∉ s ∨ (1 : Fin 4) ∉ s ∨ (2 : Fin 4) ∉ s ∨ (3 : Fin 4) ∉ s := by
    fin_cases y <;> simp_all
  by_cases h0 : (0 : Fin 4) ∈ s <;> by_cases h1 : (1 : Fin 4) ∈ s <;>
    by_cases h2 : (2 : Fin 4) ∈ s <;> by_cases h3 : (3 : Fin 4) ∈ s <;>
    simp [h0, h1, h2, h3] at aux_sym_7472 hout ⊢ <;> omega

end AuxNs497

open AuxNs497 in
theorem aux_lem_26050 : AuxNs497 := by
  intro N A B A' B' hN hA hB hA' hB' h_step_10589 hAB' heq
  have aux_sym_6804 : N ≠ 0 := by omega
  have hinj : Function.Injective fun n : ℕ => n ^ N := Nat.pow_left_injective aux_sym_6804
  refine aux_lem_14723 (a := (A : ℤ) ^ N) (b := (B : ℤ) ^ N) (c := (A' : ℤ) ^ N)
    (d := (B' : ℤ) ^ N) (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_
    (by exact_mod_cast heq)
  · intro h
    exact h_step_10589 (hinj (by exact_mod_cast h))
  · intro h
    exact hAB' (hinj (by exact_mod_cast h))

end aux_sym_5167.AuxNs3164.AuxNs3439
