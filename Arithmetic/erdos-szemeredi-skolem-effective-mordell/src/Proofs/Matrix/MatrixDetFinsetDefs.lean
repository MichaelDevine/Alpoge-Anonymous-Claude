module
public import Proofs.Finset.FinsetCardSumLe8

@[expose] public section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037

structure AuxStruct2 (R : Type*) [CommRing R] where
  size : R → ℕ
  size_zero : size 0 = 0
  size_one : size 1 = 0
  aux_sym_8390 : ∀ x, size (-x) = size x
  aux_sym_9371 : ∀ x y, size (x * y) ≤ size x + size y
  aux_sym_7953 : ∀ x y, size (x + y) ≤ size x + size y + 1

namespace AuxStruct2

attribute [simp] size_zero size_one aux_sym_8390

variable {R : Type*} [CommRing R] (ν : AuxStruct2 R)

section Linear
variable {α : Type*} {a c n : ℕ} {x y : R}

theorem aux_sym_8302 (x y : R) : ν.size (x - y) ≤ ν.size x + ν.size y + 1 := by
  rw [sub_eq_add_neg]
  simpa using ν.aux_sym_7953 x (-y)

theorem aux_le_lem_1983 (n : ℕ) : ν.size (n : R) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have := ν.aux_sym_7953 (n : R) 1
    simp only [size_one] at this
    omega

theorem aux_lem_473 (x : R) (n : ℕ) : ν.size (x ^ n) ≤ n * ν.size x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := ν.aux_sym_9371 (x ^ n) x
    rw [Nat.succ_mul]
    omega

theorem aux_lem_18012 {s : Finset α} {u : α → R} (hu : ∀ l ∈ s, ν.size (u l) ≤ a) :
    ν.size (∑ l ∈ s, u l) ≤ s.card * (a + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
    have h1 := hu l (Finset.mem_insert_self l s)
    have h2 := ih fun m hm => hu m (Finset.mem_insert_of_mem hm)
    have := ν.aux_sym_7953 (u l) (∑ m ∈ s, u m)
    rw [Nat.succ_mul]
    omega

theorem prod_of_finset_lem_2 {s : Finset α} {u : α → R} (hu : ∀ l ∈ s, ν.size (u l) ≤ a) :
    ν.size (∏ l ∈ s, u l) ≤ s.card * a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.prod_insert hl, Finset.card_insert_of_notMem hl]
    have h1 := hu l (Finset.mem_insert_self l s)
    have h2 := ih fun m hm => hu m (Finset.mem_insert_of_mem hm)
    have := ν.aux_sym_9371 (u l) (∏ m ∈ s, u m)
    rw [Nat.succ_mul]
    omega

theorem det_card_le_of_matrix_lem_9 [Fintype α] [DecidableEq α] {M : Matrix α α R} (hM : ∀ k l, ν.size (M k l) ≤ a) :
    ν.size M.det ≤ (Fintype.card α).factorial * (Fintype.card α * a + 1) := by
  rw [Matrix.det_apply', ← Fintype.card_perm, ← Finset.card_univ]
  refine ν.aux_lem_18012 fun σ _ => ?_
  have hs : ν.size ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R)) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hp : ν.size (∏ k, M (σ k) k) ≤ Fintype.card α * a := by
    simpa using ν.prod_of_finset_lem_2 (s := Finset.univ) fun k _ => hM (σ k) k
  have := ν.aux_sym_9371 (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R) (∏ k, M (σ k) k)
  omega

end Linear

section Level
variable {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b n : ℕ} {x y : R} {α β : Type*}
include hG

theorem aux_le_lem_111 : ν.size 0 ≤ G^[i] b := by
  rw [size_zero]
  exact (Nat.zero_le b).trans (hG.aux_sym_582 i b)

theorem aux_sym_95 : ν.size 1 ≤ G^[i] b := by
  rw [size_one]
  exact (Nat.zero_le b).trans (hG.aux_sym_582 i b)

theorem aux_sym_185 (hx : ν.size x ≤ G^[i] b) : ν.size (-x) ≤ G^[i] b := by
  rw [aux_sym_8390]
  exact hG.up hx le_rfl

theorem aux_sym_266 (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x + y) ≤ G^[i + 1] b := by
  refine le_trans ?_ (hG.aux_le_lem_7996 (i := i) (b := b) (y := 2) le_rfl (by omega))
  have := ν.aux_sym_7953 x y
  nlinarith

theorem aux_lem_490 (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x - y) ≤ G^[i + 1] b := by
  refine le_trans ?_ (hG.aux_le_lem_7996 (i := i) (b := b) (y := 2) le_rfl (by omega))
  have := ν.aux_sym_8302 x y
  nlinarith

theorem aux_sym_351 (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) : ν.size (x * y) ≤ G^[i + 1] b := by
  exact (ν.aux_sym_9371 x y).trans (hG.aux_sym_266 hx hy)

theorem aux_sym_32 (hx : ν.size x ≤ G^[i] b) (hn : n ≤ G^[i] b) : ν.size (x ^ n) ≤ G^[i + 1] b := by
  exact (ν.aux_lem_473 x n).trans (hG.aux_sym_351 hn hx)

theorem aux_le_lem_6902 {p : Prop} [Decidable p] (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b) :
    ν.size (if p then x else y) ≤ G^[i] b := by
  split_ifs
  · exact hG.up hx le_rfl
  · exact hG.up hy le_rfl

theorem aux_lem_504 {s : Finset α} {u : α → R} (hs : s.card ≤ G^[i] b) (hu : ∀ l ∈ s, ν.size (u l) ≤ G^[i] b) :
    ν.size (∑ l ∈ s, u l) ≤ G^[i + 1] b := by
  refine (ν.aux_lem_18012 hu).trans ?_
  refine le_trans ?_ (hG.aux_le_lem_7996 (i := i) (b := b) (y := 2) le_rfl (by omega))
  nlinarith

theorem aux_le_lem_9 {s : Finset α} {u : α → R} (hs : s.card ≤ G^[i] b) (hu : ∀ l ∈ s, ν.size (u l) ≤ G^[i] b) :
    ν.size (∏ l ∈ s, u l) ≤ G^[i + 1] b := by
  exact (ν.prod_of_finset_lem_2 hu).trans (hG.aux_sym_351 hs le_rfl)

theorem aux_le_lem_104 [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) : ν.size M.det ≤ G^[i + 3] b := by
  rw [Nat.card_eq_fintype_card] at hα
  refine (ν.det_card_le_of_matrix_lem_9 hM).trans ?_
  have h1 : Fintype.card α * G^[i] b + 1 ≤ G^[i + 1] b := by
    refine le_trans ?_ (hG.aux_le_lem_7996 (i := i) (b := b) (y := 2) le_rfl (by omega))
    nlinarith
  exact hG.up (hG.aux_sym_351 (hG.aux_le_lem_55 hα) h1) (by omega)

theorem matrix_le_of_card_lem_3 [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (k l : α) : ν.size (M.adjugate k l) ≤ G^[i + 3] b := by
  rw [Matrix.adjugate_apply]
  refine ν.aux_le_lem_104 hG hα fun p q => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact hM p q

theorem aux_le_lem_5562 [Fintype α] [DecidableEq α] {M : Matrix α α R} {v : α → R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (aux_sym_6589 : ∀ k, ν.size (v k) ≤ G^[i] b) (k : α) :
    ν.size (M.cramer v k) ≤ G^[i + 3] b := by
  rw [Matrix.cramer_apply]
  refine ν.aux_le_lem_104 hG hα fun p q => ?_
  rw [Matrix.updateCol_apply]
  split_ifs
  · exact aux_sym_6589 p
  · exact hM p q

theorem matrix_le_of_card_lem_2 [Fintype β] {M : Matrix α β R} {v : β → R} (hβ : Nat.card β ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) (aux_sym_6589 : ∀ l, ν.size (v l) ≤ G^[i] b) (k : α) :
    ν.size (M.mulVec v k) ≤ G^[i + 2] b := by
  rw [Nat.card_eq_fintype_card] at hβ
  simp only [Matrix.mulVec, dotProduct]
  refine ν.aux_lem_504 hG (hG.up (by simpa using hβ) (Nat.le_succ i)) fun l _ => ?_
  exact ν.aux_sym_351 hG (hM k l) (aux_sym_6589 l)

end Level

end AuxStruct2

end aux_sym_5167.aux_sym_3096
