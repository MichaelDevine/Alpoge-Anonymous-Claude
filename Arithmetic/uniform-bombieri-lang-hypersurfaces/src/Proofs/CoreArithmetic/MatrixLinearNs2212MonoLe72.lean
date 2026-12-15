import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.ArtinGaloisNs2964MatrixLinearIff
import Proofs.CoreArithmetic.KSumEq62
set_option autoImplicit false
namespace MatrixLinearNs2212

def A (j : ℕ) : ℕ → ℕ := ArtinGaloisNs2964.A (j + 5)
def U (c x : ℕ) : ℕ := (ArtinGaloisNs2964.A 3)^[c] x
theorem mono_le_lem_72 (j x : ℕ) : A (j + 1) x = (A j)^[x + 99] x := ArtinGaloisNs2964.mono_le_lem_72 (j + 5) x
theorem mono_eq_lem_126 (j : ℕ) : Monotone (A j) := ArtinGaloisNs2964.mono_eq_lem_126 _
theorem matrix_linear_le_lem_576 (j x : ℕ) : x ≤ A j x := ArtinGaloisNs2964.matrix_linear_le_lem_576 _ x
theorem artin_galois_le_lem_1066 (j : ℕ) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : (A j)^[a] x ≤ (A j)^[b] y := ArtinGaloisNs2964.artin_galois_le_lem_1066 _ h h'
theorem polynomial_rings_le_lem_384 (j a x : ℕ) : x ≤ (A j)^[a] x := ArtinGaloisNs2964.polynomial_rings_le_lem_384 _ a x
theorem abs_le_of_mono_lem_12 (j : ℕ) {n x y : ℕ} (h : n ≤ y + 99) (h' : x ≤ y) : (A j)^[n] x ≤ A (j + 1) y := ArtinGaloisNs2964.abs_le_of_mono_lem_12 (j + 5) h h'
theorem core_arithmetic_le_lem_6022 {j j' x x' : ℕ} (h : j ≤ j' + 5 := by omega) (h' : x ≤ x' := by omega) : ArtinGaloisNs2964.A j x ≤ A j' x' := ArtinGaloisNs2964.core_arithmetic_le_lem_2526 h h'
theorem core_arithmetic_le_lem_2526 {j j' x x' : ℕ} (h : j ≤ j') (h' : x ≤ x') : A j x ≤ A j' x' := ArtinGaloisNs2964.core_arithmetic_le_lem_2526 (by omega) h'
theorem artin_galois_le_lem_592 {k x y : ℕ} (j : ℕ) (h : k ≤ 99 := by omega) (h' : x ≤ y := by omega) : PolynomialRingsNs1172.T k x ≤ A j y := ArtinGaloisNs2964.artin_galois_le_lem_592 _ h h'
theorem abs_le_lem_2188 {i j a x y : ℕ} (h : i ≤ j) (h' : x ≤ y) : (A i)^[a] x ≤ (A j)^[a] y := ArtinGaloisNs2964.abs_le_lem_2188 (by omega) h'
theorem up {i j n a x : ℕ} (h : a ≤ (A j)^[n] x) (e : i ≤ j := by omega) : A i a ≤ (A j)^[n + 1] x := ArtinGaloisNs2964.up h (by omega)
theorem IsSubmoduleIffPred42 {i i' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (h : x ≤ y := by omega) : A i (A i' x) ≤ A (j + 1) y :=
  (up (up (n := 0) h e') e).trans (abs_le_of_mono_lem_12 j (by omega) le_rfl)
theorem artin_galois_prop_lem_2348 {i i' i'' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (e'' : i'' ≤ j := by omega)
    (h : x ≤ y := by omega) : A i (A i' (A i'' x)) ≤ A (j + 1) y :=
  (up (up (up (n := 0) h e'') e') e).trans (abs_le_of_mono_lem_12 j (by omega) le_rfl)
theorem mvpoly_poly_le_lem_174 (j x : ℕ) : x + 65536 ≤ A j x := ArtinGaloisNs2964.mvpoly_poly_le_lem_174 _ x
theorem polynomial_rings_prop_lem_452 {a x : ℕ} (j k : ℕ) (h : PolynomialRingsNs1172.Le k (PolynomialRingsNs1172.T 0 x) a) (hk : k ≤ 99 := by omega) : a ≤ A j x := ArtinGaloisNs2964.polynomial_rings_prop_lem_452 _ k h hk
theorem core_arithmetic_le_lem_32 (x : ℕ) : U 0 x = x := rfl
theorem core_arithmetic_le_lem_1444 {c c' x x' : ℕ} (h : c ≤ c' := by omega) (h' : x ≤ x' := by omega) : U c x ≤ U c' x' := ArtinGaloisNs2964.artin_galois_le_lem_1066 3 h h'
theorem core_arithmetic_le_lem_1462 (c x : ℕ) : x ≤ U c x := ArtinGaloisNs2964.polynomial_rings_le_lem_384 3 c x
theorem core_arithmetic_le_lem_4544 (a b x : ℕ) : U a (U b x) = U (a + b) x := (Function.iterate_add_apply _ a b x).symm
theorem MatrixLinearNs192 {a b c x y : ℕ} (h : y ≤ U b x) (e : a + b ≤ c := by omega) : U a y ≤ U c x :=
  (core_arithmetic_le_lem_1444 le_rfl h).trans ((core_arithmetic_le_lem_4544 a b x).trans_le (core_arithmetic_le_lem_1444 e le_rfl))
theorem core_arithmetic_le_lem_5122 {j c x y : ℕ} (h : y ≤ U c x) (e : j ≤ 3 := by omega) : ArtinGaloisNs2964.A j y ≤ U (c + 1) x := ArtinGaloisNs2964.up h e
theorem core_arithmetic_le_lem_3872 {k c x y : ℕ} (h : y ≤ U c x) (e : k ≤ 99 := by omega) : PolynomialRingsNs1172.T k y ≤ U (c + 1) x := (ArtinGaloisNs2964.artin_galois_le_lem_592 3 e le_rfl).trans (core_arithmetic_le_lem_5122 h)
theorem core_arithmetic_le_lem_5758 {a x : ℕ} (c k : ℕ) (h : PolynomialRingsNs1172.Le k (PolynomialRingsNs1172.T 0 (U c x)) a) (hk : k ≤ 99 := by omega) : a ≤ U (c + 1) x :=
  (ArtinGaloisNs2964.polynomial_rings_prop_lem_452 3 k h hk).trans (core_arithmetic_le_lem_5122 le_rfl)
theorem core_arithmetic_le_lem_4548 (c x : ℕ) : x + 65536 ≤ U (c + 1) x := (ArtinGaloisNs2964.mvpoly_poly_le_lem_174 3 x).trans (core_arithmetic_le_lem_5122 (core_arithmetic_le_lem_1462 c x))
theorem core_arithmetic_le_lem_6608 {c n x y : ℕ} (h : c * n ≤ y) (h' : x ≤ y) : (U c)^[n] x ≤ ArtinGaloisNs2964.A 4 y :=
  (congrFun (Function.iterate_mul (ArtinGaloisNs2964.A 3) c n) x).ge.trans (ArtinGaloisNs2964.abs_le_of_mono_lem_12 3 (by omega) h')
theorem core_arithmetic_le_lem_2086 {c x : ℕ} (h : c ≤ 65536 := by omega) : U c x ≤ (ArtinGaloisNs2964.A 4)^[2] x :=
  have := ArtinGaloisNs2964.mvpoly_poly_le_lem_174 4 x
  ArtinGaloisNs2964.abs_le_of_mono_lem_12 3 (by omega) (ArtinGaloisNs2964.matrix_linear_le_lem_576 4 x)
theorem core_arithmetic_le_lem_354 {n x y : ℕ} (j : ℕ) (h : n ≤ 99 := by omega) (h' : x ≤ y := by omega) : (ArtinGaloisNs2964.A 4)^[n] x ≤ A j y :=
  (ArtinGaloisNs2964.abs_le_of_mono_lem_12 4 (by omega) h').trans (ArtinGaloisNs2964.core_arithmetic_le_lem_2526 (by omega) le_rfl)
theorem core_arithmetic_le_lem_6438 {c x y : ℕ} (j : ℕ) (h : c ≤ 65536 := by omega) (h' : x ≤ y := by omega) : U c x ≤ A j y := (core_arithmetic_le_lem_2086 h).trans (core_arithmetic_le_lem_354 j (by omega) h')
theorem abs_le_lem_828 (m n : ℕ) : ack (m + 1) n = (ack m)^[n + 1] 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [ack_succ_succ, ih, Function.iterate_succ_apply' _ (n + 1)]
theorem abs_le_lem_420 (j x : ℕ) : ack (j + 3) x ≤ ArtinGaloisNs2964.A j x := by
  induction j generalizing x with
  | zero =>
    rw [zero_add, ack_three]
    exact (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right two_pos (by omega : x + 3 ≤ x + 65536)).trans (ArtinGaloisNs2964.artin_galois_le_lem_592 (k := 1) 0))
  | succ j ih =>
    rw [add_right_comm, abs_le_lem_828, ArtinGaloisNs2964.mono_le_lem_72]
    have := ArtinGaloisNs2964.mvpoly_poly_le_lem_174 j x
    exact ((ArtinGaloisNs2964.mono_eq_lem_126 j).le_iterate_of_le ih _ 1).trans ((ArtinGaloisNs2964.artin_galois_le_lem_1066 j le_rfl (by omega : 1 ≤ ArtinGaloisNs2964.A j x)).trans
      (ArtinGaloisNs2964.artin_galois_le_lem_1066 j (a := x + 1 + 1) (by omega) le_rfl))
theorem core_arithmetic_le_lem_3202 {k c x y : ℕ} (h : y ≤ U c x) : PureShimuraBounds.A k y ≤ U (k + c) x :=
  ((ArtinGaloisNs2964.mono_eq_lem_126 3).le_iterate_of_le (abs_le_lem_420 3) k y).trans (MatrixLinearNs192 h le_rfl)
theorem matrixLinearDef_1292 (j : ℕ) : PureShimuraBounds.PolynomialRingsNs712 (A j) := ⟨mono_eq_lem_126 j, fun R => (core_arithmetic_le_lem_3202 (c := 0) le_rfl).trans (core_arithmetic_le_lem_6438 j)⟩
attribute [irreducible] A U
end MatrixLinearNs2212
