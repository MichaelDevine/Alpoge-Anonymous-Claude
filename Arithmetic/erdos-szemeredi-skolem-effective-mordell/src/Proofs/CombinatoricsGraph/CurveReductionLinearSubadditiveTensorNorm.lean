module
public import Proofs.CombinatoricsGraph.CurveReductionCardCardAbsLe

@[expose] public section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm

structure IsSubadditiveTensorNorm (R : Type*) [CommRing R] where
  size : R → ℕ
  size_zero : size 0 = 0
  size_one : size 1 = 0
  polynomial_rings_eq_lem_5638 : ∀ x, size (-x) = size x
  polynomial_rings_eq_lem_6312 : ∀ x y, size (x * y) ≤ size x + size y
  convex_measure_prop_of_log_lem_56 : ∀ x y, size (x + y) ≤ size x + size y + 1

namespace IsSubadditiveTensorNorm

attribute [simp] size_zero size_one polynomial_rings_eq_lem_5638

variable {R : Type*} [CommRing R] (ν : IsSubadditiveTensorNorm R)

section Linear
variable {α : Type*} {a c n : ℕ} {x y : R}

theorem combinatorics_graph_le_lem_2338 (x y : R) : ν.size (x - y) ≤ ν.size x + ν.size y + 1 := by
  rw [sub_eq_add_neg]
  simpa using ν.convex_measure_prop_of_log_lem_56 x (-y)

theorem abs_le_lem_444 (n : ℕ) : ν.size (n : R) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have := ν.convex_measure_prop_of_log_lem_56 (n : R) 1
    simp only [size_one] at this
    omega

theorem combinatorics_graph_le_lem_28 (x : R) (n : ℕ) : ν.size (x ^ n) ≤ n * ν.size x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := ν.polynomial_rings_eq_lem_6312 (x ^ n) x
    rw [Nat.succ_mul]
    omega

theorem sum_le_lem_816 {s : Finset α} {u : α → R} (hu : ∀ l ∈ s, ν.size (u l) ≤ a) :
    ν.size (∑ l ∈ s, u l) ≤ s.card * (a + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
    have h1 := hu l (Finset.mem_insert_self l s)
    have h2 := ih fun m hm => hu m (Finset.mem_insert_of_mem hm)
    have := ν.convex_measure_prop_of_log_lem_56 (u l) (∑ m ∈ s, u m)
    rw [Nat.succ_mul]
    omega

theorem prod_le_lem_22 {s : Finset α} {u : α → R} (hu : ∀ l ∈ s, ν.size (u l) ≤ a) :
    ν.size (∏ l ∈ s, u l) ≤ s.card * a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.prod_insert hl, Finset.card_insert_of_notMem hl]
    have h1 := hu l (Finset.mem_insert_self l s)
    have h2 := ih fun m hm => hu m (Finset.mem_insert_of_mem hm)
    have := ν.polynomial_rings_eq_lem_6312 (u l) (∏ m ∈ s, u m)
    rw [Nat.succ_mul]
    omega

theorem det_card_le_of_matrix_lem_30 [Fintype α] [DecidableEq α] {M : Matrix α α R} (hM : ∀ k l, ν.size (M k l) ≤ a) :
    ν.size M.det ≤ (Fintype.card α).factorial * (Fintype.card α * a + 1) := by
  rw [Matrix.det_apply', ← Fintype.card_perm, ← Finset.card_univ]
  refine ν.sum_le_lem_816 fun σ _ => ?_
  have hs : ν.size ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R)) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hp : ν.size (∏ k, M (σ k) k) ≤ Fintype.card α * a := by
    simpa using ν.prod_le_lem_22 (s := Finset.univ) fun k _ => hM (σ k) k
  have := ν.polynomial_rings_eq_lem_6312 (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) (∏ k, M (σ k) k)
  omega

end Linear

section Level
variable {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b n : ℕ} {x y : R} {α β : Type*}
include hG

theorem convex_measure_le_lem_52 : ν.size 0 ≤ G^[i] b := by
  rw [size_zero]
  exact (Nat.zero_le b).trans (hG.core_arithmetic_le_lem_262 i b)

theorem matrix_linear_le_lem_14 : ν.size 1 ≤ G^[i] b := by
  rw [size_one]
  exact (Nat.zero_le b).trans (hG.core_arithmetic_le_lem_262 i b)

theorem combinatorics_graph_le_lem_14 (hx : ν.size x ≤ G^[i] b) : ν.size (-x) ≤ G^[i] b := by
  rw [polynomial_rings_eq_lem_5638]
  exact hG.up hx le_rfl

theorem log_le_lem_14 (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x + y) ≤ G^[i + 1] b := by
  refine le_trans ?_ (hG.core_arithmetic_le_lem_5132 (i := i) (b := b) (y := 2) le_rfl (by omega))
  have := ν.convex_measure_prop_of_log_lem_56 x y
  nlinarith

theorem combinatorics_graph_le_lem_32 (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x - y) ≤ G^[i + 1] b := by
  refine le_trans ?_ (hG.core_arithmetic_le_lem_5132 (i := i) (b := b) (y := 2) le_rfl (by omega))
  have := ν.combinatorics_graph_le_lem_2338 x y
  nlinarith

theorem tensor_liouville_le_lem_8 (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x * y) ≤ G^[i + 1] b := by
  exact (ν.polynomial_rings_eq_lem_6312 x y).trans (hG.log_le_lem_14 hx hy)

theorem artin_galois_le_of_nat_deg_lem (hx : ν.size x ≤ G^[i] b) (hn : n ≤ G^[i] b) : ν.size (x ^ n) ≤ G^[i + 1] b := by
  exact (ν.combinatorics_graph_le_lem_28 x n).trans (hG.tensor_liouville_le_lem_8 hn hx)

theorem combinatorics_graph_le_lem_2024 {p : Prop} [Decidable p] (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) :
    ν.size (if p then x else y) ≤ G^[i] b := by
  split_ifs
  · exact hG.up hx le_rfl
  · exact hG.up hy le_rfl

theorem log_card_sum_le_lem_2 {s : Finset α} {u : α → R} (hs : s.card ≤ G^[i] b) (hu : ∀ l ∈ s, ν.size (u l) ≤ G^[i] b) :
    ν.size (∑ l ∈ s, u l) ≤ G^[i + 1] b := by
  refine (ν.sum_le_lem_816 hu).trans ?_
  refine le_trans ?_ (hG.core_arithmetic_le_lem_5132 (i := i) (b := b) (y := 2) le_rfl (by omega))
  nlinarith

theorem prod_le_lem {s : Finset α} {u : α → R} (hs : s.card ≤ G^[i] b) (hu : ∀ l ∈ s, ν.size (u l) ≤ G^[i] b) :
    ν.size (∏ l ∈ s, u l) ≤ G^[i + 1] b := by
  exact (ν.prod_le_lem_22 hu).trans (hG.tensor_liouville_le_lem_8 hs le_rfl)

theorem det_card_le_of_matrix_lem [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) : ν.size M.det ≤ G^[i + 3] b := by
  rw [Nat.card_eq_fintype_card] at hα
  refine (ν.det_card_le_of_matrix_lem_30 hM).trans ?_
  have h1 : Fintype.card α * G^[i] b + 1 ≤ G^[i + 1] b := by
    refine le_trans ?_ (hG.core_arithmetic_le_lem_5132 (i := i) (b := b) (y := 2) le_rfl (by omega))
    nlinarith
  exact hG.up (hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_62 hα) h1) (by omega)

theorem combinatorics_graph_le_of_matrix_card_lem_2 [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (k l : α) : ν.size (M.adjugate k l) ≤ G^[i + 3] b := by
  rw [Matrix.adjugate_apply]
  refine ν.det_card_le_of_matrix_lem hG hα fun p q => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact hM p q

theorem combinatorics_graph_le_of_matrix_card_lem_4 [Fintype α] [DecidableEq α] {M : Matrix α α R} {v : α → R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (core_arithmetic_eq_lem_15176 : ∀ k, ν.size (v k) ≤ G^[i] b) (k : α) :
    ν.size (M.cramer v k) ≤ G^[i + 3] b := by
  rw [Matrix.cramer_apply]
  refine ν.det_card_le_of_matrix_lem hG hα fun p q => ?_
  rw [Matrix.updateCol_apply]
  split_ifs
  · exact core_arithmetic_eq_lem_15176 p
  · exact hM p q

theorem combinatorics_graph_le_of_matrix_card_lem [Fintype β] {M : Matrix α β R} {v : β → R} (hβ : Nat.card β ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (core_arithmetic_eq_lem_15176 : ∀ l, ν.size (v l) ≤ G^[i] b) (k : α) :
    ν.size (M.mulVec v k) ≤ G^[i + 2] b := by
  rw [Nat.card_eq_fintype_card] at hβ
  simp only [Matrix.mulVec, dotProduct]
  refine ν.log_card_sum_le_lem_2 hG (hG.up (by simpa using hβ) (Nat.le_succ i)) fun l _ => ?_
  exact ν.tensor_liouville_le_lem_8 hG (hM k l) (core_arithmetic_eq_lem_15176 l)

end Level

end IsSubadditiveTensorNorm

end Arithmetic2.CurveReduction
