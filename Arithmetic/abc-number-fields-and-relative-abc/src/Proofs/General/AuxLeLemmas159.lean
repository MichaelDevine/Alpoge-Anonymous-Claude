import Proofs.MvPolynomial.MvpolyPolyMatrix158

section

namespace aux_sym_5167.V.aux_sym_7037
variable {G G' : ℕ → ℕ}

namespace aux_sym_8606

theorem aux_le_lem_2123 (h : aux_sym_8606 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem aux_sym_117 (h : aux_sym_8606 G) (b : ℕ) : b < G b := by have := h.aux_le_lem_2123 b; omega

theorem aux_le_lem_9459 (h : aux_sym_8606 G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; have := h.aux_sym_117 (G^[i] b); omega

theorem aux_sym_582 (h : aux_sym_8606 G) (i b : ℕ) : b ≤ G^[i] b :=
  le_trans (Nat.le_add_right _ _) (h.aux_le_lem_9459 i b)

theorem aux_sym_3857 (h : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.aux_sym_582 k b'))

theorem up (h : aux_sym_8606 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (h.aux_sym_3857 hij le_rfl)

theorem aux_le_lem_7996 (h : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (h.2 _)

theorem aux_sym_32 (h : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x ^ y ≤
    G^[i + 1] b :=
  h.aux_le_lem_7996 (by omega) (by omega)

theorem aux_sym_266 (h : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤
    G^[i + 1] b :=
  le_trans (by nlinarith) (h.aux_le_lem_7996 (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem aux_le_lem_55 (h : aux_sym_8606 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.aux_sym_32 hx hx)

theorem aux_le_lem_4309 (h : aux_sym_8606 G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := le_trans (by norm_num)
      (h.aux_le_lem_7996 (i := 0) (b := b) (x := 2) (y := 2) (by omega) (by omega))
  exact le_trans (by norm_num) (h.aux_le_lem_7996 (i := 1) (b := b) (x := 6) (y := 6) (by omega)
      (by omega))

theorem iterate (h : aux_sym_8606 G) {i : ℕ} (hi : 0 < i) : aux_sym_8606 G^[i] :=
  ⟨h.1.iterate i, fun b => (h.2 b).trans (h.aux_sym_3857 (i := 1) hi le_rfl)⟩

theorem aux_le_lem_5661 (h : aux_sym_8606 G) {n b : ℕ} (hn : n ≤ G^[99] b) : G^[n] b ≤ aux_sym_1727 G b :=
  h.aux_sym_3857 hn le_rfl

theorem aux_sym_1554 (h : aux_sym_8606 G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[99 ^ i] b ≤ aux_sym_1727 G b :=
  h.aux_le_lem_5661 (h.up (h.aux_sym_32 (le_trans (by norm_num) (h.aux_le_lem_4309 b))
    (le_trans (by omega) (h.aux_le_lem_4309 b))) (by norm_num))

theorem aux_sym_5424 (h : aux_sym_8606 G) (b : ℕ) : G b ≤ aux_sym_1727 G b := h.aux_sym_1554 (i := 0) (by norm_num) b

theorem aux_sym_1727 (h : aux_sym_8606 G) : aux_sym_8606 (aux_sym_1727 G) :=
  ⟨fun _ _ hb => h.aux_sym_3857 (h.aux_sym_3857 le_rfl hb) hb, fun b => (h.2 b).trans (h.aux_sym_5424 b)⟩

theorem aux_sym_9103 (h : aux_sym_8606 G) (i : ℕ) : aux_sym_8606 (aux_sym_7037.aux_sym_1727^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.aux_sym_1727

theorem aux_sym_4452 (h : aux_sym_8606 G) (i j b : ℕ) : aux_sym_7037.aux_sym_1727^[i] G b ≤ aux_sym_7037.aux_sym_1727^[i + j] G b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.aux_sym_9103 _).aux_sym_5424 b)

theorem aux_sym_10940 (h : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.aux_sym_3857 (Nat.pow_le_pow_right (by norm_num) hij) le_rfl
end aux_sym_8606

theorem Lift.le (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (h.1.up hx hi).trans (h.2 b)

theorem AuxNs156.lift {i : ℕ} (h : AuxNs156 (i + 1) G G') : Lift G G' :=
  ⟨h.1, fun b => (h.1.aux_sym_1554 (i := 1) (by norm_num) b).trans
    ((h.1.aux_sym_4452 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

end aux_sym_5167.V.aux_sym_7037
