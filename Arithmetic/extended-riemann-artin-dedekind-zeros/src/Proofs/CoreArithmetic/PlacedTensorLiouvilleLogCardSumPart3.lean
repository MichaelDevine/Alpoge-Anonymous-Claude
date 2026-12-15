module

public import Proofs.CoreArithmetic.PlacedTensorLiouvillePolySumProdPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2846Part2
import Proofs.CombinatoricsGraph.Chain2CombinatoricsGraph162
import Proofs.CoreArithmetic.Chain2SumLe656Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1266CoreArithmetic22Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace LogPlacedTensorCost
variable {P : Type} (F : LogPlacedTensorCost P)

theorem log_card_sum_le_lem {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P)
    (S : Finset V) (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (core_arithmetic_eq_lem_4396 (T m) y))
    (m₀ : M) :
    s + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (core_arithmetic_eq_lem_4396 (fun z : ∀ v, X v × M => ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀)
        then T m fun v => (z v).1 else 0) y) := by
  have : Nonempty M := ⟨m₀⟩
  refine (Chain2.log_card_le_lem_204 F T y hS h).trans (F.mono _ _ y
    (TensorRestricts.sub' (fun v a => (a.1, if v ∈ S then a.2 else m₀)) fun z => ?_) fun h0 => ?_)
  · simp +contextual [Chain2.IsSumMemPred8]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 (h m₀).1
    have := congrFun h0 fun v => (x v, m₀)
    rw [Chain2.combinatorics_graph_eq_lem_3604 hS T (z := fun v => (x v, m₀)) (m := m₀) fun _ _ => rfl] at this
    exact hx this

private theorem core_arithmetic_le_lem_4634 (y : V → P) {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A)
    (q : V) :
    Chain2.combinatoricsGraphDef_162 F y (insert q A) - Chain2.combinatoricsGraphDef_162 F y A ≤
      Chain2.combinatoricsGraphDef_162 F y (insert q S) - Chain2.combinatoricsGraphDef_162 F y S := by
  have h1 := F.log_card_le_lem_140 (M := Bool) (core_arithmetic_prop_lem_1934 (A := Bool) A) y S hS (fun _ b => b)
    (fun x hx u hu v core_arithmetic_eq_lem_15176 => by
      unfold core_arithmetic_prop_lem_1934 at hx
      split_ifs at hx with H
      · exact H u (hSA hu) v (hSA core_arithmetic_eq_lem_15176)
      · exact absurd rfl hx) q
  have h2 : F.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := Bool) (insert q A)) y) ≤ F.val (core_arithmetic_eq_lem_4396 (fun z : V → Bool × Bool =>
      if ∀ u ∈ S, (z u).1 = (z q).2 then core_arithmetic_prop_lem_1934 (A := Bool) A (fun v => (z v).1) else 0) y) := by
    refine F.mono _ _ y (TensorRestricts.sub' (fun _ b => (b, b)) fun x => ?_) (core_arithmetic_ne_zero_lem_664 _)
    obtain ⟨s, hs⟩ := hS
    have hA := fun u (hu : u ∈ S) => hSA hu
    simp only [core_arithmetic_prop_lem_1934]
    split_ifs <;> first | rfl | grind
  rw [F.tensor_liouville_prop_lem_124] at h2
  have h3 := h2.trans h1
  rw [F.tensor_liouville_prop_lem_124] at h3
  simp only [Fintype.card_bool, Nat.cast_ofNat] at h3
  unfold Chain2.combinatoricsGraphDef_162
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

theorem core_arithmetic_eq_lem_2548 (y : V → P) (S T : Finset V) (h : (S ∩ T).Nonempty) :
    (F.g fun v : (S ∪ T : Finset V) => y v) + (F.g fun v : (S ∩ T : Finset V) => y v) ≤
      (F.g fun v : S => y v) + F.g fun v : T => y v := by
  have key : ∀ B : Finset V, Chain2.combinatoricsGraphDef_162 F y (B ∪ S) - Chain2.combinatoricsGraphDef_162 F y S ≤
      Chain2.combinatoricsGraphDef_162 F y (B ∪ (S ∩ T)) - Chain2.combinatoricsGraphDef_162 F y (S ∩ T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      rw [insert_union, insert_union]
      have := F.core_arithmetic_le_lem_4634 y (A := B ∪ S) (h.mono subset_union_right)
        (union_subset_union_right inter_subset_left) q
      linarith
  have := key T
  rw [union_eq_left.2 inter_subset_right, union_comm] at this
  unfold Chain2.combinatoricsGraphDef_162 at this
  linarith

theorem core_arithmetic_le_lem_4778 (a b c : P) : 2 * F.g ![a, b, c] ≤ F.d a b + F.d b c + F.d c a := by
  refine CoreArithmeticNs1266.core_arithmetic_le_lem_462 (c := F.d a b + F.d b c + F.d c a) fun n => ?_
  have h := Chain2.log_le_lem_768 F ![a, b, c] (2 ^ n - 1)
  change F.g ![a, b, c] * _ ≤ (F.d a b + F.d b c + F.d c a) * _ at h
  have hk : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = 2 ^ n := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have hl : Real.log (2 * ((2 ^ n - 1 : ℕ) : ℝ) + 1) ≤ (n + 1) * Real.log 2 := by
    have e : Real.log ((2 : ℝ) ^ (n + 1)) = (n + 1) * Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [← e, pow_succ]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [hk, Real.log_pow] at h
  have hP := add_nonneg (add_nonneg (F.tensor_liouville_eq_zero_lem_14 a b) (F.tensor_liouville_eq_zero_lem_14 b c)) (F.tensor_liouville_eq_zero_lem_14 c a)
  have := mul_le_mul_of_nonneg_left hl hP
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

end LogPlacedTensorCost

end PlacedTensorLiouville
