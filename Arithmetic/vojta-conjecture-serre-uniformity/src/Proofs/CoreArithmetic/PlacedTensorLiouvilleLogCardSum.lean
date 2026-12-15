module

public import Proofs.CoreArithmetic.PlacedTensorLiouvillePolySumProd
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2846
import Proofs.CombinatoricsGraph.Chain2CombinatoricsGraphLe
import Proofs.CoreArithmetic.Chain2SumLe656

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace LogPlacedTensorCost
variable {P : Type} (F : LogPlacedTensorCost P)

theorem log_card_sum_le_lem {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P) (S : Finset V)
    (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (core_arithmetic_eq_lem_4396 (T m) y)) (m₀ : M) :
    s + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (core_arithmetic_eq_lem_4396 (fun z : ∀ v, X v × M => ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀)
        then T m fun v => (z v).1 else 0) y) := by
  have : Nonempty M := ⟨m₀⟩
  refine (Chain2.log_card_le_lem_204 F T y hS h).trans
    (F.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun v a => (a.1, if v ∈ S then a.2 else m₀)) fun z => ?_) y)
  refine sum_congr rfl fun m _ => if_congr ?_ rfl rfl
  exact ⟨fun hz => ⟨fun u hu => (ite_eq_left hu).trans (hz u hu), fun u hu => ite_eq_right hu⟩,
    fun hz u hu => (ite_eq_left hu).symm.trans (hz.1 u hu)⟩

private theorem core_arithmetic_le_lem_4634 (y : V → P) {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A) (q : V) :
    Chain2.combinatoricsGraphDef_162 F y (insert q A) - Chain2.combinatoricsGraphDef_162 F y A ≤ Chain2.combinatoricsGraphDef_162 F y (insert q S) - Chain2.combinatoricsGraphDef_162 F y S := by
  have hc : ∀ z : V → Bool, core_arithmetic_prop_lem_1934 A z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, z u = z v :=
    fun z hz u hu v core_arithmetic_eq_lem_15176 => by_contra fun h => hz (ite_eq_right fun h' => h (h' u (hSA hu) v (hSA core_arithmetic_eq_lem_15176)))
  have h1 := F.log_card_le_lem_140 (core_arithmetic_prop_lem_1934 (A := Bool) A) y S hS (fun _ a => a) hc q
  have h2 := le_trans (F.tensor_liouville_le_lem_2 (S := core_arithmetic_prop_lem_1934 (A := Bool) (insert q A)) (TensorRestricts.sub' (fun _ a => (a, a)) fun z => by
    simp only [core_arithmetic_prop_lem_1934, ← ite_and]
    congr 1
    refine propext ⟨fun hz => ⟨fun u hu => hz u (mem_insert_of_mem (hSA hu)) q (mem_insert_self ..),
      fun u hu v core_arithmetic_eq_lem_15176 => hz u (mem_insert_of_mem hu) v (mem_insert_of_mem core_arithmetic_eq_lem_15176)⟩, fun hz => ?_⟩
    obtain ⟨o, ho⟩ := hS
    have hq : ∀ u ∈ insert q A, z u = z q :=
      (forall_mem_insert ..).2 ⟨rfl, fun u hu => (hz.2 u hu o (hSA ho)).trans (hz.1 o ho)⟩
    exact fun u hu v core_arithmetic_eq_lem_15176 => (hq u hu).trans (hq v core_arithmetic_eq_lem_15176).symm) y) h1
  rw [F.tensor_liouville_prop_lem_124, F.tensor_liouville_prop_lem_124] at h2
  have diff_on_diff_exists_lem_8 : 0 < Real.log (Fintype.card Bool) := Real.log_pos (by simp)
  refine le_of_mul_le_mul_right ?_ diff_on_diff_exists_lem_8
  unfold Chain2.combinatoricsGraphDef_162
  linarith

theorem core_arithmetic_eq_lem_2548 (y : V → P) (S T : Finset V) (h : (S ∩ T).Nonempty) :
    (F.g fun v : (S ∪ T : Finset V) => y v) + (F.g fun v : (S ∩ T : Finset V) => y v) ≤
      (F.g fun v : S => y v) + F.g fun v : T => y v := by
  have key : ∀ B : Finset V, Chain2.combinatoricsGraphDef_162 F y (B ∪ S) - Chain2.combinatoricsGraphDef_162 F y S ≤
      Chain2.combinatoricsGraphDef_162 F y (B ∪ S ∩ T) - Chain2.combinatoricsGraphDef_162 F y (S ∩ T) := fun B => by
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      have := F.core_arithmetic_le_lem_4634 y (h.mono (subset_union_right (s₁ := B)))
        (union_subset_union_right (inter_subset_left (s₂ := T))) q
      rw [insert_union, insert_union]
      linarith
  have hT := key T
  rw [union_comm T S, union_eq_left.2 (inter_subset_right (s₁ := S))] at hT
  unfold Chain2.combinatoricsGraphDef_162 at hT
  linarith

theorem core_arithmetic_le_lem_4778 (a b c : P) : 2 * F.g ![a, b, c] ≤ F.d a b + F.d b c + F.d c a := by
  have hper : 0 ≤ F.d a b + F.d b c + F.d c a :=
    add_nonneg (add_nonneg (F.tensor_liouville_eq_zero_lem_14 ..) (F.tensor_liouville_eq_zero_lem_14 ..)) (F.tensor_liouville_eq_zero_lem_14 ..)
  refine Chain2.combinatorics_graph_le_lem_46 (c := F.d a b + F.d b c + F.d c a) fun t => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℝ) + 1 = 2 ^ t :=
    ⟨2 ^ t - 1, by exact_mod_cast Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have h : F.g ![a, b, c] * (2 * Real.log (k + 1)) ≤ (F.d a b + F.d b c + F.d c a) * Real.log (2 * k + 1) :=
    Chain2.log_le_lem_768 F ![a, b, c] k
  have diff_on_diff_exists_lem_8 : Real.log (2 * k + 1) ≤ (t + 1) * Real.log 2 := by
    have := Real.log_le_log (by positivity) (show (2 * k + 1 : ℝ) ≤ 2 ^ (t + 1) by rw [pow_succ, ← hk]; linarith)
    rwa [Real.log_pow, Nat.cast_succ] at this
  have h' := h.trans (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hper)
  rw [hk, Real.log_pow] at h'
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

end LogPlacedTensorCost

end PlacedTensorLiouville
