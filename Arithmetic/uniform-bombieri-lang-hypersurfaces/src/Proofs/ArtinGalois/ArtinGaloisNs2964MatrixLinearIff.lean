import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.ArtinGaloisNs2964ArtinGaloisLe
set_option autoImplicit false
open IntermediateField PolynomialRingsNs ArtinGaloisNs2408 TensorLiouvilleNs102 MatrixLinearNs360.EffectiveForm
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace ArtinGaloisNs2964

theorem matrix_linear_iff_lem_38 (x : ℕ) : A 0 x = PolynomialRingsNs1172.T 99 x := by with_unfolding_all exact congrFun (rfl : A 0 = fun x => PolynomialRingsNs1172.T 99 x) x
theorem mono_le_lem_72 (j x : ℕ) : A (j + 1) x = (A j)^[x + 99] x := by
  with_unfolding_all exact congrFun (rfl : A (j + 1) = fun x => (A j)^[x + 99] x) x
theorem polynomial_rings_le_lem_1484 {G : ℕ → ℕ} (m : Monotone G) (l : ∀ x, x ≤ G x) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : G^[a] x ≤ G^[b] y :=
  (m.iterate a h').trans (Function.monotone_iterate_of_id_le (fun x => l x) h y)
theorem mono_abs_le_lem_22 (j : ℕ) : Monotone (A j) ∧ ∀ x, x ≤ A j x := by
  induction j with
  | zero => exact ⟨fun _ _ h => by rw [matrix_linear_iff_lem_38, matrix_linear_iff_lem_38]; exact PolynomialRingsNs1172.core_arithmetic_le_lem_3260 le_rfl h, fun x => by rw [matrix_linear_iff_lem_38]; exact PolynomialRingsNs1172.core_arithmetic_le_lem_3080 99 x⟩
  | succ j ih => exact ⟨fun _ _ h => by rw [mono_le_lem_72, mono_le_lem_72]; exact polynomial_rings_le_lem_1484 ih.1 ih.2 (Nat.add_le_add_right h _) h,
      fun x => by rw [mono_le_lem_72]; exact polynomial_rings_le_lem_1484 ih.1 ih.2 (Nat.zero_le _) le_rfl⟩
theorem mono_eq_lem_126 (j : ℕ) : Monotone (A j) := (mono_abs_le_lem_22 j).1
theorem matrix_linear_le_lem_576 (j x : ℕ) : x ≤ A j x := (mono_abs_le_lem_22 j).2 x
theorem artin_galois_le_lem_1066 (j : ℕ) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : (A j)^[a] x ≤ (A j)^[b] y := polynomial_rings_le_lem_1484 (mono_eq_lem_126 j) (matrix_linear_le_lem_576 j) h h'
theorem polynomial_rings_le_lem_384 (j a x : ℕ) : x ≤ (A j)^[a] x := artin_galois_le_lem_1066 j (Nat.zero_le a) le_rfl
theorem abs_le_of_mono_lem_12 (j : ℕ) {n x y : ℕ} (h : n ≤ y + 99) (h' : x ≤ y) : (A j)^[n] x ≤ A (j + 1) y :=
  (artin_galois_le_lem_1066 j h h').trans_eq (mono_le_lem_72 j y).symm
theorem core_arithmetic_le_lem_2526 {j j' x x' : ℕ} (h : j ≤ j') (h' : x ≤ x') : A j x ≤ A j' x' :=
  (mono_eq_lem_126 j h').trans (monotone_nat_of_le_succ (f := fun j => A j x') (fun j => abs_le_of_mono_lem_12 j (n := 1) (by omega) le_rfl) h)
theorem artin_galois_le_lem_592 {k x y : ℕ} (j : ℕ) (h : k ≤ 99 := by omega) (h' : x ≤ y := by omega) : PolynomialRingsNs1172.T k x ≤ A j y :=
  ((PolynomialRingsNs1172.core_arithmetic_le_lem_3260 h h').trans_eq (matrix_linear_iff_lem_38 y).symm).trans (core_arithmetic_le_lem_2526 (Nat.zero_le j) le_rfl)
theorem abs_le_lem_2188 {i j a x y : ℕ} (h : i ≤ j) (h' : x ≤ y) : (A i)^[a] x ≤ (A j)^[a] y := by
  induction a with
  | zero => exact h'
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact core_arithmetic_le_lem_2526 h ih
theorem up {i j n a x : ℕ} (h : a ≤ (A j)^[n] x) (e : i ≤ j := by omega) : A i a ≤ (A j)^[n + 1] x := by
  rw [Function.iterate_succ_apply']; exact core_arithmetic_le_lem_2526 e h
theorem IsSubmoduleIffPred42 {i i' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (h : x ≤ y := by omega) : A i (A i' x) ≤ A (j + 1) y :=
  (up (up (n := 0) h e') e).trans (abs_le_of_mono_lem_12 j (by omega) le_rfl)
theorem artin_galois_prop_lem_2348 {i i' i'' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (e'' : i'' ≤ j := by omega)
    (h : x ≤ y := by omega) : A i (A i' (A i'' x)) ≤ A (j + 1) y :=
  (up (up (up (n := 0) h e'') e') e).trans (abs_le_of_mono_lem_12 j (by omega) le_rfl)
theorem mvpoly_poly_le_lem_174 (j x : ℕ) : x + 65536 ≤ A j x := artin_galois_le_lem_592 (k := 0) (x := x) j
theorem polynomial_rings_prop_lem_452 {a x : ℕ} (j k : ℕ) (h : PolynomialRingsNs1172.Le k (PolynomialRingsNs1172.T 0 x) a) (hk : k ≤ 99 := by omega) : a ≤ A j x :=
  (PolynomialRingsNs1172.tensorLiouvilleDef_134 (n := k) k 0 h).trans (artin_galois_le_lem_592 j)

variable {g g' : ℕ}
theorem artin_galois_le_lem_50 {σ : Type} {P : MvPolynomial σ ℤ} (e : g ≤ g') (h : Bounded2 g P) : Bounded2 g' P :=
  ⟨h.1.trans e, h.2.trans (Nat.pow_le_pow_right two_pos e)⟩
theorem artin_galois_le_lem_988 {σ K : Type} [CommRing K] {t : σ → K} (e : g ≤ g') : Exceptional g t → Exceptional g' t :=
  fun ⟨H, a, b, c⟩ => ⟨H, a, artin_galois_le_lem_50 e b, c⟩
theorem MatrixLinearNs1586.mono {a : AlgebraicNumbers} (h : MatrixLinearNs1586 g a) (e : g ≤ g') : MatrixLinearNs1586 g' a := artin_galois_le_lem_988 e h
theorem MatrixLinearNs1586.convex_measure_mem_lem_12 {a : AlgebraicNumbers} (h : MatrixLinearNs1586 g a) : a ∈ ArtinGaloisNs220 g := subset_adjoin _ _ h
theorem artin_galois_le_lem_1102 (e : g ≤ g') : ArtinGaloisNs220 g ≤ ArtinGaloisNs220 g' := adjoin.mono _ _ _ fun _ h => MatrixLinearNs1586.mono h e
theorem MatrixLinearNs466.mono {Ω τ : Type} [Field Ω] [Fintype τ] {y : τ → Ω} {u : Ω} (h : MatrixLinearNs466 y g u) (e : g ≤ g') : MatrixLinearNs466 y g' u :=
  ⟨h.1.trans e, artin_galois_le_lem_988 e h.2⟩
theorem artin_galois_iff_lem_194 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] {s : Set Ω} {u : Ω} : u ∈ tac_step_34 s ↔ IsAlgebraic (adjoin AlgebraicNumbers s) u :=
  mem_algebraicClosure_iff (F := adjoin AlgebraicNumbers s)
section
end
end ArtinGaloisNs2964
