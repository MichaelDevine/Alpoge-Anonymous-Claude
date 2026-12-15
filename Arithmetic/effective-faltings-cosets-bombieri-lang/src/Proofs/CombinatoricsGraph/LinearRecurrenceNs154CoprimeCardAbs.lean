module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154TendstoLogPrime
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154CombinatoricsGraphIff

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

namespace CombinatoricsGraphNs46

theorem coprime_card_abs_iff_lem (x n : ℕ) : (x % n).Coprime n ↔ x.Coprime n := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]

theorem card_abs_mem_of_coprime_lem {a b : ℕ} (h : a.Coprime b) (P R : ℕ → Prop) [DecidablePred P] [DecidablePred R]
    (hP : ∀ x, P x ↔ P (x % a)) (hR : ∀ x, R x ↔ R (x % b)) :
    {x ∈ Finset.range (a * b) | P x ∧ R x}.card =
      {x ∈ Finset.range a | P x}.card * {x ∈ Finset.range b | R x}.card := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun x => (x % a, x % b))
    (fun p => (Nat.chineseRemainder h p.1 p.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    obtain ⟨h_val_lt_hyp_24, hPx, h_step_hyp_37832⟩ := hx
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at h_val_lt_hyp_24)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h_val_lt_hyp_24)
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨⟨Nat.mod_lt _ ha, (hP x).mp hPx⟩, ⟨Nat.mod_lt _ hb, (hR x).mp h_step_hyp_37832⟩⟩
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    obtain ⟨⟨h_lt_hyp_548, h1⟩, ⟨h_step_hyp_44336, h2⟩⟩ := hp
    have ha : a ≠ 0 := by rintro rfl; simp at h_lt_hyp_548
    have hb : b ≠ 0 := by rintro rfl; simp at h_step_hyp_44336
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨Nat.chineseRemainder_lt_mul h p.1 p.2 ha hb, (hP _).mpr ?_, (hR _).mpr ?_⟩
    · rw [hc.1, Nat.mod_eq_of_lt h_lt_hyp_548]
      exact h1
    · rw [hc.2, Nat.mod_eq_of_lt h_step_hyp_44336]
      exact h2
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    have hc := (Nat.chineseRemainder h (x % a) (x % b)).2
    have absDef_164 : (Nat.chineseRemainder h (x % a) (x % b) : ℕ) ≡ x [MOD a * b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul h).mp
        ⟨hc.1.trans (Nat.mod_modEq x a), hc.2.trans (Nat.mod_modEq x b)⟩
    have ha : a ≠ 0 := by rintro rfl; simp at hx
    have hb : b ≠ 0 := by rintro rfl; simp at hx
    exact absDef_164.eq_of_lt_of_lt (Nat.chineseRemainder_lt_mul h _ _ ha hb) hx.1
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    ext
    · exact Eq.trans hc.1 (Nat.mod_eq_of_lt hp.1.1)
    · exact Eq.trans hc.2 (Nat.mod_eq_of_lt hp.2.1)

theorem combinatorics_graph_iff_lem_506 (f : ℤ[X]) {n m : ℕ} (hnm : n ^ 2 ∣ m) (x : ℕ) :
    (n : ℤ) ^ 2 ∣ f.eval (x : ℤ) ↔ (n : ℤ) ^ 2 ∣ f.eval ((x % m : ℕ) : ℤ) := by
  have key := CombinatoricsGraphNs198.combinatorics_graph_iff_lem_486 f (n ^ 2)
  have hcast : ((n ^ 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 := by push_cast; rfl
  rw [← hcast, key x, key (x % m), Nat.mod_mod_of_dvd x hnm]

theorem combinatorics_graph_eq_of_prime_lem {z : ℕ} (hp : (z + 1).Prime) : primorial (z + 1) = primorial z * (z + 1) := by
  unfold primorial
  rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_left hp,
    Finset.prod_insert (by simp), mul_comm]

theorem combinatorics_graph_eq_of_prime_lem_28 {z : ℕ} (hp : ¬ (z + 1).Prime) : primorial (z + 1) = primorial z := by
  unfold primorial
  rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_right hp]

theorem prime_coprime_eq_lem {z : ℕ} (hp : (z + 1).Prime) : zetaLseriesDef_20 (z + 1) = zetaLseriesDef_20 z * (z + 1) ^ 2 := by
  unfold zetaLseriesDef_20
  rw [combinatorics_graph_eq_of_prime_lem hp, mul_pow]

theorem prime_coprime_card_eq_lem {z : ℕ} (hp : (z + 1).Prime) : (zetaLseriesDef_20 z).Coprime ((z + 1) ^ 2) := by
  unfold zetaLseriesDef_20
  refine Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_).symm
  rw [hp.dvd_primorial_iff]
  omega

theorem card_eq_of_prime_lem_2 (f : ℤ[X]) {z : ℕ} (hp : (z + 1).Prime) :
    (matrix_eq_of_norm_lem f (z + 1)).card = (matrix_eq_of_norm_lem f z).card * coprimeCardAbsDef f (z + 1) := by
  have hcop := prime_coprime_card_eq_lem hp
  set l := z + 1 with hl
  unfold matrix_eq_of_norm_lem coprimeCardAbsDef
  rw [prime_coprime_eq_lem hp, ← card_abs_mem_of_coprime_lem hcop
    (fun x => x.Coprime (zetaLseriesDef_20 z) ∧
      ∀ l' ∈ Finset.range (z + 1), l'.Prime → ¬ (l' : ℤ) ^ 2 ∣ f.eval ((x : ℕ) : ℤ))
    (fun x => x.Coprime l ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((x : ℕ) : ℤ))]
  · refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff two_pos, hl, Finset.range_add_one (n := z + 1),
      Finset.forall_mem_insert]
    constructor
    · rintro ⟨⟨hQx, h_step_hyp_15620⟩, hlast, h_prod_mem_hyp_4⟩
      exact ⟨⟨hQx, h_prod_mem_hyp_4⟩, h_step_hyp_15620, hlast hp⟩
    · rintro ⟨⟨hQx, h_prod_mem_hyp_4⟩, h_step_hyp_15620, hlast⟩
      exact ⟨⟨hQx, h_step_hyp_15620⟩, fun _ => hlast, h_prod_mem_hyp_4⟩
  · intro x
    refine and_congr (coprime_card_abs_iff_lem x _).symm (forall₂_congr fun l' hl' => imp_congr_right fun h_step_hyp_46128 => ?_)
    refine not_congr (combinatorics_graph_iff_lem_506 f ?_ x)
    unfold zetaLseriesDef_20
    refine pow_dvd_pow_of_dvd ((h_step_hyp_46128.dvd_primorial_iff).mpr ?_) 2
    simpa [Nat.lt_succ_iff] using hl'
  · intro x
    refine and_congr ?_ (not_congr (combinatorics_graph_iff_lem_506 f dvd_rfl x))
    rw [← Nat.coprime_pow_right_iff two_pos x l, ← Nat.coprime_pow_right_iff two_pos (x % l ^ 2) l,
      coprime_card_abs_iff_lem]

theorem combinatorics_graph_eq_of_prime_lem_72 (f : ℤ[X]) {z : ℕ} (hp : ¬ (z + 1).Prime) :
    matrix_eq_of_norm_lem f (z + 1) = matrix_eq_of_norm_lem f z := by
  unfold matrix_eq_of_norm_lem
  rw [zetaLseriesDef_20, combinatorics_graph_eq_of_prime_lem_28 hp, ← zetaLseriesDef_20]
  refine Finset.filter_congr fun x _ => and_congr_right fun _ => ?_
  rw [Finset.range_add_one (n := z + 1), Finset.forall_mem_insert]
  exact ⟨fun h => h.2, fun h => ⟨fun h' => absurd h' hp, h⟩⟩

end CombinatoricsGraphNs46

open CombinatoricsGraphNs46 in
theorem abs_eq_lem_906 : CombinatoricsGraphNs46 := by
  intro f z
  induction z with
  | zero =>
    have hadm : matrix_eq_of_norm_lem f 0 = {0} := by
      ext x
      simp [matrix_eq_of_norm_lem, zetaLseriesDef_20, primorial_zero, Nat.not_prime_zero]
    simp [cardDef_32, hadm, zetaLseriesDef_20, primorial_zero, Finset.filter_singleton, Nat.not_prime_zero]
  | succ z ih =>
    by_cases hp : (z + 1).Prime
    · rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_left hp, Finset.prod_insert (by simp), ← ih]
      unfold cardDef_32
      rw [card_eq_of_prime_lem_2 f hp, prime_coprime_eq_lem hp, Nat.totient_mul (prime_coprime_card_eq_lem hp)]
      push_cast
      rw [mul_div_mul_comm, mul_comm]
    · rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_right hp, ← ih]
      unfold cardDef_32
      rw [combinatorics_graph_eq_of_prime_lem_72 f hp, zetaLseriesDef_20, combinatorics_graph_eq_of_prime_lem_28 hp, ← zetaLseriesDef_20]

end Arithmetic2.LinearRecurrenceNs154
