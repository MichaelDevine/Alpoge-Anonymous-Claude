module

public import Proofs.Topology.FilterExpLogLe2
import Proofs.Submodule.SubmoduleFinsetSumIff
import Proofs.LinearMap.LinearMapFinsetSumLe
import Proofs.Finset.LogFinsetCard10

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs389
open AuxNs385

theorem submodule_iff_lem_7 (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → aux_sym_4354, Submodule.span aux_sym_4354 (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → aux_sym_4354) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → aux_sym_4354) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} :=
  AuxNs2204.submodule_iff_lem_7 a

theorem sum_mem_of_finset_lem_76 {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
    {aux_sym_7379 : V → Type} (en : P → Bool → V)
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) {l w J : ℕ} (aux_sym_5952 : J ≤ 2 ^ w)
    (t : Fin J → (∀ v, aux_sym_7379 v) → ℤ) (s : Finset (Fin J)) (ht : ∀ j, sumProdDef_5 en (fun _ => l) (t j)) :
    sumProdDef_5 en (fun _ => l + w) (∑ j ∈ s, t j) :=
  AuxNs2204.sum_mem_of_finset_lem_76 hc aux_sym_5952 t s ht

private theorem exp_le_lem_348 {m : ℕ} (hm : 0 < m) : Real.exp (-(2 * m)) ≤ 1 / 2 ^ (m + 1) := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * m) := pow_le_pow_right₀ one_le_two (by omega)
    _ ≤ Real.exp 1 ^ (2 * m) := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = Real.exp (2 * m) := by rw [← Real.exp_nat_mul]; simp

section
variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P] {en : P → Bool → V}

open AuxNs2204 in
private theorem card_eq_lem_8
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V)
    {β l C C' n J : ℕ} (hC' : 0 < C') (hn : 0 < n) (aux_sym_5952 : J ≤ 2 ^ n)
    (h : AuxNs1756 (1 / 2 ^ (C' * n)) (1 / 2 ^ (C' * n + C * n + 1)) J (aux_sym_9569 n (aux_sym_6637 π (Fin (2 ^ β))))
      (aux_sym_9569 n (auxDef_167 en (Fin (2 ^ l))))) :
    AuxNs40 (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
      (sumProdDef_5 en fun _ => (l + 1) * n) ((C + C' + (l * Fintype.card P + 3)) * n)
      ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨A, e, Z, h⟩ := h
  let w : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) := fun x i => (w x.1 i, w x.2 i)
  choose t ht hA using fun j => aux_eq_lem_8640 (A j) fun _ => r
  have h_step_52168 : ∀ j, sumProdDef_5 en (fun _ => l * n) (t j) := fun j =>
    aux_iff_lem_1263.2 ((ht j).of_card_lem_60 (by simp [pow_mul]))
  have : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  have aux_sym_6647 : sumProdDef_5 (aux_sym_7379 := fun _ => Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) en (fun _ => l * n) 0 :=
    aux_iff_lem_1263.2 aux_lem_124
  rw [show (C + C' + (l * Fintype.card P + 3)) * n = (C + (l * Fintype.card P + 3)) * n + C' * n by ring, add_one_mul]
  refine AuxNs40.aux_lem_307 (J := 2 ^ n) (fun t s ht => sum_mem_of_finset_lem_76 en hc le_rfl t s ht) ?_
  refine of_sum_lem_43 (b := l * n * Fintype.card P + n) aux_sym_6647 (by positivity) t h_step_52168 e
    (fun x => Z fun v => r (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) aux_sym_5952 fun x => ?_
  · exact le_trans (by split_ifs <;> simp) (one_le_pow₀ one_le_two)
  · refine (sum_le_card_nsmul _ _ _ fun j _ => (aux_iff_lem_1263.1 (h_step_52168 j)).aux_lem_262 x).trans ?_
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, pow_add, mul_comm]
    gcongr
    exact_mod_cast aux_sym_5952
  · have := h fun v => r (x v)
    simp only [hA, r, aux_eq_lem_876] at this
    simpa [aux_sym_6637, apply_ite] using this

open AuxNs2204 in
private theorem card_le_lem_210
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V) {β l : ℕ}
    (h : AuxNs3436 auxDef_9127 (aux_sym_6637 π (Fin (2 ^ β))) (auxDef_167 en (Fin (2 ^ l)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      AuxNs40 (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0) (sumProdDef_5 en fun _ => (l + 1) * n)
        ((C + C' + (l * Fintype.card P + 3)) * n) ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n)
        ((l * Fintype.card P + 3) * n) := by
  obtain ⟨f, ⟨c, hf⟩, h⟩ := h (Real.log 2) (Real.log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have aux_sym_1930 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hs : (1 : ℝ) ≤ ((2 * (C + C') : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (C + C'))
  have h_step_39338 : f (2 * (C + C') : ℕ) ≤ n := by
    refine (hf _ hs).trans ((mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)).trans ?_)
    exact_mod_cast le_trans (by nlinarith [Nat.zero_le ((C + C') ^ 3)]) hn
  obtain ⟨J, aux_sym_5952, A, e, Z, hA⟩ := h _ hs n h_step_39338 (1 / 2 ^ (C' * n))
  refine card_eq_lem_8 hc π hC' aux_sym_1930 (J := J) ?_ ⟨A, e, Z, fun x => (hA x).trans ?_⟩
  · rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at aux_sym_5952
    exact_mod_cast aux_sym_5952
  · refine le_trans (le_of_eq ?_) (exp_le_lem_348 (m := C' * n + C * n) (by positivity))
    push_cast
    ring_nf

end

theorem aux_lem_21716 (h : ¬ HasStrictFourCycleDiagonalCost auxDef_9127) : submoduleDef_26 := by
  refine ⟨5, fun ν k₀ => ?_⟩
  set a := 2 * ν + k₀ + 1 with ha
  obtain ⟨g, h_step_26873, aux_sym_4200⟩ := submodule_iff_lem_7 a
  have hD : 0 < 4 ^ a := by positivity
  have : Nonempty (Fin (4 ^ a)) := ⟨⟨0, hD⟩⟩
  let en : (Fin (a * a) → aux_sym_4354) × Fin (4 ^ a) → Bool → Fin (a * a) → aux_sym_4354 := fun p c => cond c (p.1 + g p.2) p.1
  have hc : ∀ S : (Fin (a * a) → aux_sym_4354) → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v :=
    fun S hS => AuxNs2204.aux_lem_22376 hD aux_sym_4200 S fun u p => hS (u, p)
  choose n₀ hn₀ using fun π => card_le_lem_210 hc π (AuxNs2204.aux_lem_21260 h en aux_sym_4200 π)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD, ?_, le_rfl, h_step_26873, le_rfl, univ.sup n₀, _,
    fun C C' n hC hC' hn π => hn₀ π C C' n hC hC' (le_trans ?_ hn)⟩
  · rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  · exact Nat.mul_le_mul_right _ (le_sup (mem_univ π))

end AuxNs389

end aux_sym_4249
