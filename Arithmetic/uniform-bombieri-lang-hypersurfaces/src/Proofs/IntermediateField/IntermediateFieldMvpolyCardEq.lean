import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly107
set_option autoImplicit false
open IntermediateField AuxNs AuxNs5292 AuxNs3136 aux_sym_1217.aux_sym_7037
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace AuxNs6474

theorem aux_lem_1191 (x : ℕ) : A 0 x = AuxNs3482.T 99 x := by with_unfolding_all exact congrFun (rfl : A 0 = fun x => AuxNs3482.T 99 x) x
theorem aux_eq_lem_9293 (j x : ℕ) : A (j + 1) x = (A j)^[x + 99] x := by
  with_unfolding_all exact congrFun (rfl : A (j + 1) = fun x => (A j)^[x + 99] x) x
theorem aux_lem_25700 {G : ℕ → ℕ} (m : Monotone G) (l : ∀ x, x ≤ G x) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : G^[a] x ≤ G^[b] y :=
  (m.iterate a h').trans (Function.monotone_iterate_of_id_le (fun x => l x) h y)
theorem aux_le_lem_6778 (j : ℕ) : Monotone (A j) ∧ ∀ x, x ≤ A j x := by
  induction j with
  | zero => exact ⟨fun _ _ h => by rw [aux_lem_1191, aux_lem_1191]; exact AuxNs3482.aux_le_lem_5015 le_rfl h, fun x => by rw [aux_lem_1191]; exact AuxNs3482.aux_le_lem_4708 99 x⟩
  | succ j ih => exact ⟨fun _ _ h => by rw [aux_eq_lem_9293, aux_eq_lem_9293]; exact aux_lem_25700 ih.1 ih.2 (Nat.add_le_add_right h _) h,
      fun x => by rw [aux_eq_lem_9293]; exact aux_lem_25700 ih.1 ih.2 (Nat.zero_le _) le_rfl⟩
theorem aux_lem_29977 (j : ℕ) : Monotone (A j) := (aux_le_lem_6778 j).1
theorem aux_le_lem_2368 (j x : ℕ) : x ≤ A j x := (aux_le_lem_6778 j).2 x
theorem aux_le_lem_3118 (j : ℕ) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : (A j)^[a] x ≤ (A j)^[b] y := aux_lem_25700 (aux_lem_29977 j) (aux_le_lem_2368 j) h h'
theorem aux_sym_2349 (j a x : ℕ) : x ≤ (A j)^[a] x := aux_le_lem_3118 j (Nat.zero_le a) le_rfl
theorem aux_lem_28344 (j : ℕ) {n x y : ℕ} (h : n ≤ y + 99) (h' : x ≤ y) : (A j)^[n] x ≤ A (j + 1) y :=
  (aux_le_lem_3118 j h h').trans_eq (aux_eq_lem_9293 j y).symm
theorem aux_sym_4136 {j j' x x' : ℕ} (h : j ≤ j') (h' : x ≤ x') : A j x ≤ A j' x' :=
  (aux_lem_29977 j h').trans (monotone_nat_of_le_succ (f := fun j => A j x') (fun j => aux_lem_28344 j (n := 1) (by omega) le_rfl) h)
theorem aux_le_lem_1850 {k x y : ℕ} (j : ℕ) (h : k ≤ 99 := by omega) (h' : x ≤ y := by omega) : AuxNs3482.T k x ≤ A j y :=
  ((AuxNs3482.aux_le_lem_5015 h h').trans_eq (aux_lem_1191 y).symm).trans (aux_sym_4136 (Nat.zero_le j) le_rfl)
theorem aux_lem_29368 {i j a x y : ℕ} (h : i ≤ j) (h' : x ≤ y) : (A i)^[a] x ≤ (A j)^[a] y := by
  induction a with
  | zero => exact h'
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact aux_sym_4136 h ih
theorem up {i j n a x : ℕ} (h : a ≤ (A j)^[n] x) (e : i ≤ j := by omega) : A i a ≤ (A j)^[n + 1] x := by
  rw [Function.iterate_succ_apply']; exact aux_sym_4136 e h
theorem aux_sym_7019 {i i' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (h : x ≤ y := by omega) : A i (A i' x) ≤ A (j + 1) y :=
  (up (up (n := 0) h e') e).trans (aux_lem_28344 j (by omega) le_rfl)
theorem aux_le_lem_8020 {i i' i'' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (e'' : i'' ≤ j := by omega)
    (h : x ≤ y := by omega) : A i (A i' (A i'' x)) ≤ A (j + 1) y :=
  (up (up (up (n := 0) h e'') e') e).trans (aux_lem_28344 j (by omega) le_rfl)
theorem aux_le_lem_5047 (j x : ℕ) : x + 65536 ≤ A j x := aux_le_lem_1850 (k := 0) (x := x) j
theorem aux_sym_2577 {a x : ℕ} (j k : ℕ) (h : AuxNs3482.Le k (AuxNs3482.T 0 x) a) (hk : k ≤ 99 := by omega) : a ≤ A j x :=
  (AuxNs3482.aux_decl_769 (n := k) k 0 h).trans (aux_le_lem_1850 j)

variable {g g' : ℕ}
theorem aux_lem_804 {σ : Type} {P : MvPolynomial σ ℤ} (e : g ≤ g') (h : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨h.1.trans e, h.2.trans (Nat.pow_le_pow_right two_pos e)⟩
theorem aux_lem_9357 {σ K : Type} [CommRing K] {t : σ → K} (e : g ≤ g') : aux_sym_6190 g t → aux_sym_6190 g' t :=
  fun ⟨H, a, b, c⟩ => ⟨H, a, aux_lem_804 e b, c⟩
theorem AuxStruct196.mono {a : aux_sym_4014} (h : AuxStruct196 g a) (e : g ≤ g') : AuxStruct196 g' a := aux_lem_9357 e h
theorem AuxStruct196.aux_sym_208 {a : aux_sym_4014} (h : AuxStruct196 g a) : a ∈ aux_sym_789 g := subset_adjoin _ _ h
theorem aux_le_lem_3194 (e : g ≤ g') : aux_sym_789 g ≤ aux_sym_789 g' := adjoin.mono _ _ _ fun _ h => AuxStruct196.mono h e
theorem aux_sym_1601.mono {Ω τ : Type} [Field Ω] [Fintype τ] {y : τ → Ω} {u : Ω} (h : aux_sym_1601 y g u) (e : g ≤ g') : aux_sym_1601 y g' u :=
  ⟨h.1.trans e, aux_lem_9357 e h.2⟩
theorem aux_iff_lem_589 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] {s : Set Ω} {u : Ω} : u ∈ aux_sym_9845 s ↔ IsAlgebraic (adjoin aux_sym_4014 s) u :=
  mem_algebraicClosure_iff (F := adjoin aux_sym_4014 s)
section
end
end AuxNs6474
