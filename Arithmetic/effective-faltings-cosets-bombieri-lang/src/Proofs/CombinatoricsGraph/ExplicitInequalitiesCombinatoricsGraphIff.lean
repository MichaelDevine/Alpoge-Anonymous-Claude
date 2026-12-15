module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCombinatoricsGraphNs1026

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

namespace CombinatoricsGraphNs1026

private lemma combinatorics_graph_iff_lem_242 {P : ℕ → Prop} {q : ℕ} (hP : ∀ m, P (m + q) ↔ P m) (a m : ℕ) :
    P (m + a * q) ↔ P m := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, ← Nat.add_assoc, hP, ih]

private lemma card_eq_lem_86 {P : ℕ → Prop} [DecidablePred P] {q : ℕ}
    (hP : ∀ m, P (m + q) ↔ P m) (a : ℕ) :
    ((Finset.range (a * q)).filter P).card = a * ((Finset.range q).filter P).card := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.card_filter, Nat.succ_mul, Finset.sum_range_add, ← Finset.card_filter, ih,
      Nat.succ_mul, Finset.card_filter]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Nat.add_comm (a * q) x]
    exact if_congr (combinatorics_graph_iff_lem_242 hP a x) rfl rfl

private lemma card_le_lem_368 (P : ℕ → Prop) [DecidablePred P] (n k : ℕ) :
    ((Finset.range (n + k)).filter P).card ≤ ((Finset.range n).filter P).card + k := by
  rw [Finset.card_filter, Finset.sum_range_add, ← Finset.card_filter]
  refine Nat.add_le_add_left ?_ _
  calc (∑ x ∈ Finset.range k, if P (n + x) then 1 else 0) ≤ ∑ _x ∈ Finset.range k, 1 :=
        Finset.sum_le_sum fun x _ => by split_ifs <;> simp
    _ = k := by simp

private lemma card_le_lem_580 (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ((Finset.Icc 1 N).filter P).card ≤ ((Finset.range (N + 1)).filter P).card ∧
      ((Finset.range (N + 1)).filter P).card ≤ ((Finset.Icc 1 N).filter P).card + 1 := by
  constructor
  · refine Finset.card_le_card (Finset.filter_subset_filter _ fun m hm => ?_)
    simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
    omega
  · calc ((Finset.range (N + 1)).filter P).card
        ≤ (insert 0 ((Finset.Icc 1 N).filter P)).card := by
          refine Finset.card_le_card fun m hm => ?_
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc] at hm ⊢
          rcases Nat.eq_zero_or_pos m with h | h
          · exact Or.inl h
          · exact Or.inr ⟨⟨h, by omega⟩, hm.2⟩
      _ ≤ _ := Finset.card_insert_le _ _

private lemma card_abs_le_lem_94 {P : ℕ → Prop} [DecidablePred P] {q : ℕ} (hq : 0 < q)
    (hP : ∀ m, P (m + q) ↔ P m) (N : ℕ) :
    |(((Finset.Icc 1 N).filter P).card : ℝ) - (((Finset.range q).filter P).card : ℝ) / q * N| ≤
      q := by
  set c := ((Finset.range q).filter P).card
  obtain ⟨a, r, hr, rfl⟩ : ∃ a r, r < q ∧ N = a * q + r :=
    ⟨N / q, N % q, Nat.mod_lt N hq, (Nat.div_add_mod' N q).symm⟩
  have h_le_hyp_2628 : c ≤ q := (Finset.card_filter_le _ _).trans (Finset.card_range q).le
  have hG : ((Finset.range (a * q + r + 1)).filter P).card ≤ a * c + (r + 1) := by
    have := card_le_lem_368 P (a * q) (r + 1)
    rwa [card_eq_lem_86 hP, ← Nat.add_assoc] at this
  have hG' : a * c ≤ ((Finset.range (a * q + r + 1)).filter P).card := by
    rw [← card_eq_lem_86 hP]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 (by omega)))
  obtain ⟨hF, hF'⟩ := card_le_lem_580 P (a * q + r)
  have h_step_hyp_16228 : (0 : ℝ) < q := by exact_mod_cast hq
  have h_le_hyp_11796 : (c : ℝ) / q * ((a * q + r : ℕ) : ℝ) = a * c + r * c / q := by
    push_cast; field_simp
  have hrc : (r : ℝ) * c / q ≤ r := by
    rw [div_le_iff₀ h_step_hyp_16228]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h_le_hyp_2628) (by positivity)
  have h_le_hyp_4328 : 0 ≤ (r : ℝ) * c / q := by positivity
  have e1 : ((a * c : ℕ) : ℝ) ≤ (((Finset.Icc 1 (a * q + r)).filter P).card : ℝ) + 1 := by
    exact_mod_cast hG'.trans hF'
  have e2 : (((Finset.Icc 1 (a * q + r)).filter P).card : ℝ) ≤ ((a * c : ℕ) : ℝ) + (r + 1) := by
    exact_mod_cast hF.trans hG
  have hrR : (r : ℝ) + 1 ≤ q := by exact_mod_cast hr
  push_cast at e1 e2
  rw [h_le_hyp_11796, abs_le]
  constructor <;> linarith

end CombinatoricsGraphNs1026

open CombinatoricsGraphNs1026 in
theorem abs_le_lem_1548 : CombinatoricsGraphNs1026 := by
  classical
  intro P q hq hP N
  have h_closed_hyp_32 : {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m} = ↑((Finset.Icc 1 N).filter P) := by
    ext m; simp [Finset.mem_Icc, and_assoc]
  have h_abs_eq_hyp_4 : {m : ℕ | m < q ∧ P m} = ↑((Finset.range q).filter P) := by
    ext m; simp
  rw [h_closed_hyp_32, h_abs_eq_hyp_4, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have polynomial_rings_eq_lem_774 : (q : ℝ) ≤ 2 * q := by
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  exact (card_abs_le_lem_94 hq hP N).trans polynomial_rings_eq_lem_774

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
