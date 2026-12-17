module

public import Proofs.Topology.FilterExpLogLe18
import Proofs.Submodule.SubmoduleFinsetSumIff3
import Proofs.LinearMap.LinearMapFinsetSumLe2
import Proofs.Finset.FinsetMod33

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs389
open AuxNs385

private theorem exp_le_lem_348 {m : ℕ} (hm : 0 < m) : Real.exp (-(2 * m)) ≤ 1 / 2 ^ (m + 1) := by
  rw [Real.exp_neg, ← one_div, one_div_le_one_div (by positivity) (by positivity),
    show (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) * 1 by push_cast; ring, Real.exp_nat_mul]
  calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _

section
variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
  {en : P → Bool → V}

open AuxNs2204 in
private theorem card_eq_lem_8
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    (π : Equiv.Perm V) {β l C C' n J : ℕ} (hC' : 0 < C') (hn : 0 < n) (aux_sym_5952 : J ≤ 2 ^ n)
    (h : AuxNs1756 (1 / 2 ^ (C' * n)) (1 / 2 ^ (C' * n + C * n + 1)) J
      (aux_sym_9569 n (aux_sym_6637 π (Fin (2 ^ β)))) (aux_sym_9569 n (auxDef_167 en (Fin (2 ^ l))))) :
    AuxNs40 (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
      (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
      (sumProdDef_5 en fun _ => (l + 1) * n) ((C + C' + (l * Fintype.card P + 3)) * n)
      ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨A, hh, Z, hA⟩ := h
  haveI : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  let e : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : ∀ _ : V, Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) :=
    fun _ w i => (e w.1 i, e w.2 i)
  choose t ht ht' using fun j => aux_eq_lem_8640 (en := en) (A j) r
  have key : ∀ x, aux_sym_9569 n (aux_sym_6637 π (Fin (2 ^ β))) (fun v => r v (x v)) = aux_sym_6637 π _ x :=
    fun x => aux_eq_lem_876 π e x
  have aux_sym_7917 : ∀ x j, |t j x| ≤ 2 ^ (l * n * Fintype.card P) := fun x j => by
    simpa [Fintype.card_fun, ← pow_mul] using (ht j).aux_lem_262 x
  have h_step_52168 : ∀ j, sumProdDef_5 en (fun _ => l * n) (t j) := fun j =>
    aux_iff_lem_1263.2 ((ht j).of_card_lem_60 (by simp only [Fintype.card_fin, Fintype.card_fun]; ring))
  rw [show (C + C' + (l * Fintype.card P + 3)) * n
    = (C + (l * Fintype.card P + 3)) * n + C' * n by ring]
  refine AuxNs40.aux_lem_307 (aux_sym_8606 := sumProdDef_5 en fun _ => l * n) (fun t s ht => ?_)
    (of_sum_lem_43 (b := l * n * Fintype.card P + n)
      (aux_iff_lem_1263.2 aux_lem_124) (by positivity) t
      h_step_52168
      hh (fun x => Z fun v => r v (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) aux_sym_5952
      fun x => ?_)
  · simpa [add_one_mul] using AuxNs2204.sum_mem_of_finset_lem_76 hc le_rfl t s ht
  · split_ifs <;> simp [one_le_pow₀]
  · calc ∑ j, |t j x| ≤ ∑ _j : Fin J, (2 : ℤ) ^ (l * n * Fintype.card P) :=
          sum_le_sum fun j _ => aux_sym_7917 x j
      _ ≤ 2 ^ n * 2 ^ (l * n * Fintype.card P) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_5952) (by positivity)
      _ = _ := by ring
  · have hx := hA fun v => r v (x v)
    rw [key] at hx
    simp only [ht', aux_sym_6637] at hx
    split_ifs at hx ⊢ <;> simpa using hx

open AuxNs2204 in
private theorem card_le_lem_210
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    (π : Equiv.Perm V) {β l : ℕ}
    (h : AuxNs3436 auxDef_9127 (aux_sym_6637 π (Fin (2 ^ β))) (auxDef_167 en (Fin (2 ^ l)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      AuxNs40 (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
        (sumProdDef_5 en fun _ => (l + 1) * n)
        ((C + C' + (l * Fintype.card P + 3)) * n) ((C + (l * Fintype.card P + 3)) * n)
        (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨f, ⟨c, hf⟩, H⟩ := h (Real.log 2) (Real.log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have aux_sym_1930 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hK : (1 : ℝ) ≤ 2 * ((C : ℝ) + C') := by
    have : (1 : ℝ) ≤ C := by exact_mod_cast hC
    have : (0 : ℝ) ≤ C' := by positivity
    linarith
  have aux_sym_875 : f (2 * ((C : ℝ) + C')) ≤ n := by
    have h1 := Nat.le_ceil c
    have h2 : (((8 * ⌈c⌉₊ + 1) * (C + C') ^ 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (0 : ℝ) ≤ ((C : ℝ) + C') ^ 3 := by positivity
    push_cast at h2
    nlinarith [hf _ hK, mul_le_mul_of_nonneg_right h1 h3]
  obtain ⟨J, aux_sym_5952, A, hh, Z, hA⟩ := H _ hK n aux_sym_875 (1 / 2 ^ (C' * n))
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at aux_sym_5952
  refine card_eq_lem_8 hc π hC' aux_sym_1930 (by exact_mod_cast aux_sym_5952) ⟨A, hh, Z, fun x => (hA x).trans ?_⟩
  calc _ = Real.exp (-(2 * (((C + C') * n : ℕ) : ℝ))) := by congr 1; push_cast; ring
    _ ≤ _ := exp_le_lem_348 (by positivity)
    _ = _ := by rw [show (C + C') * n + 1 = C' * n + C * n + 1 by ring]

end

theorem aux_lem_21716 (h : ¬ HasStrictFourCycleDiagonalCost auxDef_9127) : submoduleDef_26 := by
  refine ⟨5, fun ν k₀ => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * ν + k₀ + 1 := ⟨_, rfl⟩
  obtain ⟨g, h_step_26873, hg⟩ := AuxNs2204.submodule_iff_lem_7 a
  have hD : 0 < 4 ^ a := by positivity
  haveI : Nonempty (Fin (4 ^ a)) := ⟨⟨0, hD⟩⟩
  let en : (Fin (a * a) → aux_sym_4354) × Fin (4 ^ a) → Bool → Fin (a * a) → aux_sym_4354 :=
    fun p c => cond c (p.1 + g p.2) p.1
  choose n₀ hn₀ using fun π => card_le_lem_210 (en := en)
    (fun S hS => AuxNs2204.aux_lem_22376 hD hg S fun u p => hS (u, p)) π
    (AuxNs2204.aux_lem_21260 h en (fun S _ => hg S) π)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD, ?_, le_rfl, h_step_26873, le_rfl, univ.sup n₀,
    4 * Fintype.card ((Fin (a * a) → aux_sym_4354) × Fin (4 ^ a)) + 3, fun C C' n hC hC' hn π =>
      hn₀ π C C' n hC hC' ((Nat.mul_le_mul_right _ (le_sup (mem_univ π))).trans hn)⟩
  rw [← pow_mul, show 4 = 2 ^ 2 from rfl, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end AuxNs389

end aux_sym_4249
