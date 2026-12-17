module

public import Proofs.Finset.FinsetCardSum69
public import Foundations.TripleEqualityIndicatorVariant2

@[expose] public section

open Finset

namespace aux_sym_4249.AuxStruct13

set_option linter.unusedSectionVars false

variable {P V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [Fintype P] [DecidableEq P] [Inhabited P] {φ : aux_sym_6343.aux_decl_822 ℚ P → ℝ}

def aux_sym_5110 (φ : aux_sym_6343.aux_decl_822 ℚ P → ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) : ℝ :=
  φ (aux_sym_6343.aux_sym_5630 (push y T))

variable (h : aux_sym_6343.aux_sym_5458 φ) (y : V → P)
include h

theorem aux_eq_zero_lem_840 : aux_sym_5110 φ y (0 : (∀ v, X v) → ℚ) = 0 := h.zero _

theorem aux_le_lem_1243 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 1 ≤ aux_sym_5110 φ y T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  exact h.aux_sym_95 _ (fun _ => t) ht

theorem aux_le_lem_6402 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (H : AuxNs451 S T) :
    aux_sym_5110 φ y S ≤ aux_sym_5110 φ y T :=
  h.aux_sym_81 (H.push y)

theorem aux_eq_lem_4065 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    aux_sym_5110 φ y (aux_sym_6806 S T) = aux_sym_5110 φ y S * aux_sym_5110 φ y T := by
  rw [aux_sym_5110, aux_sym_5110, aux_sym_5110, ← h.mul']
  exact le_antisymm (h.aux_sym_60 (fun _ z => (fun v => (z v).1, fun v => (z v).2)) fun _ => rfl)
    (h.aux_sym_60 (fun _ w v => (w.1 v, w.2 v)) fun _ => rfl)

theorem aux_eq_lem_632 (T : (∀ v, X v) → ℚ) (n : ℕ) : aux_sym_5110 φ y (aux_sym_9569 n T) = aux_sym_5110 φ y T ^ n := by
  rw [aux_sym_5110, aux_sym_5110, ← h.pow]
  exact le_antisymm (h.aux_sym_60 (fun _ z i v => z v i) fun _ => rfl)
    (h.aux_sym_60 (fun _ w v i => w i v) fun _ => rfl)

theorem sum_le_of_finset_lem_128 {ι : Type} (s : Finset ι) (W : ι → (∀ v, X v) → ℚ) :
    aux_sym_5110 φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, aux_sym_5110 φ y (W i) := by
  have : push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) :=
    funext fun z => by simp [push, Finset.sum_apply]
  rw [aux_sym_5110, this]
  exact h.aux_sym_39 s _

omit y in
theorem aux_eq_lem_15899 {V' : Type} [Fintype V'] [DecidableEq V'] (f : V → V') (T : (∀ v, X v) → ℚ)
    (y : V' → P) : aux_sym_5110 φ y (push f T) = aux_sym_5110 φ (y ∘ f) T :=
  le_antisymm (h.aux_sym_60 (fun _ z v => z (f v) v) fun _ => rfl) (h.aux_sym_60 (fun _ w _ => w) fun _ => rfl)

theorem finset_le_lem_30 [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    aux_sym_5110 φ y (S + T) ≤
      max (aux_sym_5110 φ y S) (aux_sym_5110 φ y T) *
        aux_sym_5110 φ y (finset_aux (A := Bool) (univ : Finset V)) := by
  set m := max (aux_sym_5110 φ y S) (aux_sym_5110 φ y T)
  set u := aux_sym_5110 φ y (finset_aux (A := Bool) (univ : Finset V))
  have hm : 1 ≤ m := (aux_le_lem_1243 h y hS).trans (le_max_left _ _)
  have hu : 1 ≤ u := aux_le_lem_1243 h y (ne_zero_of_finset_lem_31 _)
  refine aux_sym_6343.aux_le_lem_2390 (C := 1) 1 (mul_pos (by linarith) (by linarith)) fun n => ?_
  obtain ⟨W, hW, hres⟩ := finset_sum_eq_lem_138 S T n
  rw [← aux_eq_lem_632 h y, hW]
  refine (sum_le_of_finset_lem_128 h y _ _).trans <| (sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk => ?_).trans
    (le_of_eq (by rw [card_range, nsmul_eq_mul]; push_cast; ring))
  refine (aux_le_lem_6402 h y (hres k)).trans ?_
  rw [aux_eq_lem_4065 h, aux_eq_lem_4065 h, aux_eq_lem_632 h, aux_eq_lem_632 h]
  have h1 : aux_sym_5110 φ y (finset_aux (A := powersetCard k (univ : Finset (Fin n))) univ) ≤ u ^ n :=
    (aux_le_lem_6402 h y (of_finset_card_lem_8 (B := Fin n → Bool) univ
      (by simp [Nat.choose_le_two_pow])).aux_sym_81).trans
      ((aux_le_lem_6402 h y (of_finset_lem_283 (A := Bool) univ n).2.aux_sym_81).trans (aux_eq_lem_632 h y _ n).le)
  have aux_sym_4786 : 0 ≤ aux_sym_5110 φ y T := h.aux_sym_189 _
  have hS0 : 0 ≤ aux_sym_5110 φ y S := h.aux_sym_189 _
  have h2 : aux_sym_5110 φ y S ^ k * aux_sym_5110 φ y T ^ (n - k) ≤ m ^ k * m ^ (n - k) :=
    mul_le_mul (pow_le_pow_left₀ hS0 (le_max_left _ _) k)
      (pow_le_pow_left₀ aux_sym_4786 (le_max_right _ _) _) (pow_nonneg aux_sym_4786 _)
      (pow_nonneg (zero_le_one.trans hm) _)
  refine (mul_le_mul h1 h2 (mul_nonneg (pow_nonneg hS0 _) (pow_nonneg aux_sym_4786 _))
    (pow_nonneg (zero_le_one.trans hu) _)).trans (le_of_eq ?_)
  rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk)), mul_pow, mul_comm]

theorem log_eq_zero_lem_6 (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) :
    Real.log (aux_sym_5110 φ y T) = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    exacts [⟨default, fun u => hV.elim u⟩, ⟨y v, fun u => hy u v⟩]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [aux_eq_zero_lem_840 h, Real.log_zero]
  have : push y T = fun z => T (z p) := funext fun z => by simp only [push, hp]
  refine (congrArg Real.log (le_antisymm ?_ (aux_le_lem_1243 h y hT))).trans Real.log_one
  rw [aux_sym_5110, this]
  exact h.aux_lem_1651 p T

omit y in
noncomputable def logFinsetDef : AuxStruct18 P where
  val x := Real.log (aux_sym_5110 φ x.y x.T)
  zero y := by rw [aux_eq_zero_lem_840 h, Real.log_zero]
  mono S T y H hS := Real.log_le_log (one_pos.trans_le (aux_le_lem_1243 h y hS)) (aux_le_lem_6402 h y H)
  mul S T y hS hT := by
    rw [aux_eq_lem_4065 h, Real.log_mul (one_pos.trans_le (aux_le_lem_1243 h y hS)).ne'
      (one_pos.trans_le (aux_le_lem_1243 h y hT)).ne']
  push f T y _ := by rw [aux_eq_lem_15899 h]
  add := fun {V X} _ _ _ S T y hS hT hST => by
    rcases isEmpty_or_nonempty V with hV | hV
    · simp only [log_eq_zero_lem_6 h y _ fun u => hV.elim u, max_self, add_zero, le_refl]
    have h1 := one_pos.trans_le (aux_le_lem_1243 h y hS)
    have h2 := one_pos.trans_le (aux_le_lem_1243 h y hT)
    have h3 :=
      one_pos.trans_le (aux_le_lem_1243 h y (ne_zero_of_finset_lem_31 (A := Bool) (univ : Finset V)))
    refine (Real.log_le_log (one_pos.trans_le (aux_le_lem_1243 h y hST))
      (finset_le_lem_30 h y hS)).trans ?_
    rw [Real.log_mul (lt_max_of_lt_left h1).ne' h3.ne']
    gcongr
    rcases max_choice (aux_sym_5110 φ y S) (aux_sym_5110 φ y T) with H | H <;> rw [H]
    exacts [le_max_left .., le_max_right ..]
  aux_sym_10984 T y hy := log_eq_zero_lem_6 h y T hy

end aux_sym_4249.AuxStruct13
