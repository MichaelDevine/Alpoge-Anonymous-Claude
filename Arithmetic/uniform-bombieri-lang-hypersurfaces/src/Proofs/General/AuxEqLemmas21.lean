import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldMvpolyCardEq
import Proofs.Matrix.MatrixComplexFinset9
set_option autoImplicit false
namespace AuxNs5378

def A (j : ℕ) : ℕ → ℕ := AuxNs6474.A (j + 5)
def U (c x : ℕ) : ℕ := (AuxNs6474.A 3)^[c] x
theorem aux_eq_lem_9293 (j x : ℕ) : A (j + 1) x = (A j)^[x + 99] x := AuxNs6474.aux_eq_lem_9293 (j + 5) x
theorem aux_lem_29977 (j : ℕ) : Monotone (A j) := AuxNs6474.aux_lem_29977 _
theorem aux_le_lem_2368 (j x : ℕ) : x ≤ A j x := AuxNs6474.aux_le_lem_2368 _ x
theorem aux_le_lem_3118 (j : ℕ) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : (A j)^[a] x ≤ (A j)^[b] y := AuxNs6474.aux_le_lem_3118 _ h h'
theorem aux_sym_2349 (j a x : ℕ) : x ≤ (A j)^[a] x := AuxNs6474.aux_sym_2349 _ a x
theorem aux_lem_28344 (j : ℕ) {n x y : ℕ} (h : n ≤ y + 99) (h' : x ≤ y) : (A j)^[n] x ≤ A (j + 1) y := AuxNs6474.aux_lem_28344 (j + 5) h h'
theorem aux_le_lem_9504 {j j' x x' : ℕ} (h : j ≤ j' + 5 := by omega) (h' : x ≤ x' := by omega) : AuxNs6474.A j x ≤ A j' x' := AuxNs6474.aux_sym_4136 h h'
theorem aux_sym_4136 {j j' x x' : ℕ} (h : j ≤ j') (h' : x ≤ x') : A j x ≤ A j' x' := AuxNs6474.aux_sym_4136 (by omega) h'
theorem aux_le_lem_1850 {k x y : ℕ} (j : ℕ) (h : k ≤ 99 := by omega) (h' : x ≤ y := by omega) : AuxNs3482.T k x ≤ A j y := AuxNs6474.aux_le_lem_1850 _ h h'
theorem aux_lem_29368 {i j a x y : ℕ} (h : i ≤ j) (h' : x ≤ y) : (A i)^[a] x ≤ (A j)^[a] y := AuxNs6474.aux_lem_29368 (by omega) h'
theorem up {i j n a x : ℕ} (h : a ≤ (A j)^[n] x) (e : i ≤ j := by omega) : A i a ≤ (A j)^[n + 1] x := AuxNs6474.up h (by omega)
theorem aux_sym_7019 {i i' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (h : x ≤ y := by omega) : A i (A i' x) ≤ A (j + 1) y :=
  (up (up (n := 0) h e') e).trans (aux_lem_28344 j (by omega) le_rfl)
theorem aux_le_lem_8020 {i i' i'' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (e'' : i'' ≤ j := by omega)
    (h : x ≤ y := by omega) : A i (A i' (A i'' x)) ≤ A (j + 1) y :=
  (up (up (up (n := 0) h e'') e') e).trans (aux_lem_28344 j (by omega) le_rfl)
theorem aux_le_lem_5047 (j x : ℕ) : x + 65536 ≤ A j x := AuxNs6474.aux_le_lem_5047 _ x
theorem aux_sym_2577 {a x : ℕ} (j k : ℕ) (h : AuxNs3482.Le k (AuxNs3482.T 0 x) a) (hk : k ≤ 99 := by omega) : a ≤ A j x := AuxNs6474.aux_sym_2577 _ k h hk
theorem aux_eq_lem_63 (x : ℕ) : U 0 x = x := rfl
theorem aux_sym_2393 {c c' x x' : ℕ} (h : c ≤ c' := by omega) (h' : x ≤ x' := by omega) : U c x ≤ U c' x' := AuxNs6474.aux_le_lem_3118 3 h h'
theorem aux_le_lem_2112 (c x : ℕ) : x ≤ U c x := AuxNs6474.aux_sym_2349 3 c x
theorem aux_eq_lem_10980 (a b x : ℕ) : U a (U b x) = U (a + b) x := (Function.iterate_add_apply _ a b x).symm
theorem aux_sym_604 {a b c x y : ℕ} (h : y ≤ U b x) (e : a + b ≤ c := by omega) : U a y ≤ U c x :=
  (aux_sym_2393 le_rfl h).trans ((aux_eq_lem_10980 a b x).trans_le (aux_sym_2393 e le_rfl))
theorem aux_le_lem_7966 {j c x y : ℕ} (h : y ≤ U c x) (e : j ≤ 3 := by omega) : AuxNs6474.A j y ≤ U (c + 1) x := AuxNs6474.up h e
theorem aux_le_lem_5916 {k c x y : ℕ} (h : y ≤ U c x) (e : k ≤ 99 := by omega) : AuxNs3482.T k y ≤ U (c + 1) x := (AuxNs6474.aux_le_lem_1850 3 e le_rfl).trans (aux_le_lem_7966 h)
theorem aux_le_lem_9081 {a x : ℕ} (c k : ℕ) (h : AuxNs3482.Le k (AuxNs3482.T 0 (U c x)) a) (hk : k ≤ 99 := by omega) : a ≤ U (c + 1) x :=
  (AuxNs6474.aux_sym_2577 3 k h hk).trans (aux_le_lem_7966 le_rfl)
theorem aux_le_lem_7045 (c x : ℕ) : x + 65536 ≤ U (c + 1) x := (AuxNs6474.aux_le_lem_5047 3 x).trans (aux_le_lem_7966 (aux_le_lem_2112 c x))
theorem aux_le_lem_10361 {c n x y : ℕ} (h : c * n ≤ y) (h' : x ≤ y) : (U c)^[n] x ≤ AuxNs6474.A 4 y :=
  (congrFun (Function.iterate_mul (AuxNs6474.A 3) c n) x).ge.trans (AuxNs6474.aux_lem_28344 3 (by omega) h')
theorem aux_le_lem_3139 {c x : ℕ} (h : c ≤ 65536 := by omega) : U c x ≤ (AuxNs6474.A 4)^[2] x :=
  have := AuxNs6474.aux_le_lem_5047 4 x
  AuxNs6474.aux_lem_28344 3 (by omega) (AuxNs6474.aux_le_lem_2368 4 x)
theorem aux_le_lem_461 {n x y : ℕ} (j : ℕ) (h : n ≤ 99 := by omega) (h' : x ≤ y := by omega) : (AuxNs6474.A 4)^[n] x ≤ A j y :=
  (AuxNs6474.aux_lem_28344 4 (by omega) h').trans (AuxNs6474.aux_sym_4136 (by omega) le_rfl)
theorem aux_le_lem_10099 {c x y : ℕ} (j : ℕ) (h : c ≤ 65536 := by omega) (h' : x ≤ y := by omega) : U c x ≤ A j y := (aux_le_lem_3139 h).trans (aux_le_lem_461 j (by omega) h')
theorem aux_lem_11896 (m n : ℕ) : ack (m + 1) n = (ack m)^[n + 1] 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [ack_succ_succ, ih, Function.iterate_succ_apply' _ (n + 1)]
theorem aux_le_lem_1865 (j x : ℕ) : ack (j + 3) x ≤ AuxNs6474.A j x := by
  induction j generalizing x with
  | zero =>
    rw [zero_add, ack_three]
    exact (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right two_pos (by omega : x + 3 ≤ x + 65536)).trans (AuxNs6474.aux_le_lem_1850 (k := 1) 0))
  | succ j ih =>
    rw [add_right_comm, aux_lem_11896, AuxNs6474.aux_eq_lem_9293]
    have := AuxNs6474.aux_le_lem_5047 j x
    exact ((AuxNs6474.aux_lem_29977 j).le_iterate_of_le ih _ 1).trans ((AuxNs6474.aux_le_lem_3118 j le_rfl (by omega : 1 ≤ AuxNs6474.A j x)).trans
      (AuxNs6474.aux_le_lem_3118 j (a := x + 1 + 1) (by omega) le_rfl))
theorem aux_le_lem_4935 {k c x y : ℕ} (h : y ≤ U c x) : aux_sym_4729.A k y ≤ U (k + c) x :=
  ((AuxNs6474.aux_lem_29977 3).le_iterate_of_le (aux_le_lem_1865 3) k y).trans (aux_sym_604 h le_rfl)
theorem aux_sym_8744 (j : ℕ) : aux_sym_4729.AuxStruct114 (A j) := ⟨aux_lem_29977 j, fun R => (aux_le_lem_4935 (c := 0) le_rfl).trans (aux_le_lem_10099 j)⟩
attribute [irreducible] A U
end AuxNs5378
