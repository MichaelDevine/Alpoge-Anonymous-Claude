import Proofs.ArtinGalois.ArtinGaloisNs2080CoreArithmeticNs2466
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.CoreArithmetic.KPolynomialRingsNs1906

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.ArtinGaloisNs2080
open Matrix MvPolynomial PureShimura PureShimura.PolynomialRingsNs280 ArtinGaloisNs2270 PureShimuraBounds.K
open PureShimura.ArtinGaloisNs2080 (coeff_deg_sum_mem_lem)
variable {R R' j k n : ℕ} {a b : ℂ} {σ : Type}
theorem absDef_20 (h : PolynomialRingsNs410 R a) : PolynomialRingsNs410 (A j R) a := core_arithmetic_eq_lem_17296 h (IsIdealAbsExistsPred le_rfl)
theorem artinGaloisDef_260 (h : PolynomialRingsNs410 (A j R) a) (e : j ≤ k := by decide) : PolynomialRingsNs410 (A k R) a := core_arithmetic_eq_lem_17296 h (core_arithmetic_le_lem_5182 e)
theorem matrix_det_eq_lem {P : MvPolynomial σ ℂ} (h : PolynomialRingsNs8 (A j R) P) (e : j ≤ k := by decide) : PolynomialRingsNs8 (A k R) P := PolynomialRingsNs274.polynomial_rings_eq_lem_1320 h (core_arithmetic_le_lem_5182 e)
theorem idealDef_4 (B : ContainsSpecialLinear (A j R)) (i : ℕ) (h : i ≤ 9999 := by omega) : (witt_subspace_le_lem_560 B).convex_measure_le_lem_54 i ≤ A (j + 1) R := (polynomial_rings_le_lem_248 B i h).trans_eq core_arithmetic_eq_lem_4466.symm
section
variable (B : ContainsSpecialLinear R)
include B
theorem polynomial_rings_eq_lem_24 (p : PolynomialRingsNs410 (A j R) a) (q : PolynomialRingsNs410 (A j R) b) : PolynomialRingsNs410 (A (j + 1) R) (a * b) :=
  core_arithmetic_eq_lem_17296 (PolynomialRingsNs274.card_sum_le_lem_134 p q (IsAbelianHeightsLePred24 B (by decide))) (((witt_subspace_le_lem_560 (matrix_linear_mem_of_mvpoly_poly_lem_134 B (j := j))).matrix_linear_le_lem_32 0 4).trans (idealDef_4 _ 1))
theorem core_arithmetic_le_lem_4580 (p : PolynomialRingsNs410 (A j R) a) (q : PolynomialRingsNs410 (A j R) b) : PolynomialRingsNs410 (A (j + 1) R) (a / b) := (div_eq_mul_inv a b).symm ▸ polynomial_rings_eq_lem_24 B p (PolynomialRingsNs274.poly_coeff_nat_deg_ne_zero_lem q)
theorem artin_galois_eq_lem_592 (p : PolynomialRingsNs410 (A j R) a) (q : PolynomialRingsNs410 (A j R) b) : PolynomialRingsNs410 (A (j + 1) R) (a - b) := by
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 (matrix_linear_mem_of_mvpoly_poly_lem_134 B (j := j))) a 0 := ⟨fun _ => p⟩
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 (matrix_linear_mem_of_mvpoly_poly_lem_134 B (j := j))) b 0 := ⟨fun _ => q⟩
  exact core_arithmetic_eq_lem_17296 ((PureShimuraBounds.K.core_arithmetic_le_lem (K := ℂ) (witt_subspace_le_lem_560 (matrix_linear_mem_of_mvpoly_poly_lem_134 B (j := j))) 30 (b := a - b) :) ()) (idealDef_4 _ 30)
theorem MatrixLinearNs98 (p : PolynomialRingsNs410 (A j R) a) (q : n ≤ A j R) : PolynomialRingsNs410 (A (j + 1) R) (a ^ n) := by
  have := PolynomialRingsNs274.prod_le_of_card_lem_2 (s := Finset.range n) ((Finset.card_range n).trans_le q) fun _ _ => p
  rw [Finset.prod_const, Finset.card_range] at this
  exact core_arithmetic_eq_lem_17296 this (((witt_subspace_le_lem_560 (matrix_linear_mem_of_mvpoly_poly_lem_134 B (j := j))).matrix_linear_le_lem_32 0 4).trans (idealDef_4 _ 1))
theorem poly_coeff_mem_of_mvpoly_lem {P : MvPolynomial σ ℂ} (p : PolynomialRingsNs410 (A j R) a) (q : PolynomialRingsNs8 (A j R) P) : PolynomialRingsNs8 (A (j + 1) R) (C a * P) :=
  ⟨(smul_eq_C_mul P a ▸ totalDegree_smul_le a P).trans (up q.1 j.le_succ), fun m => (coeff_C_mul m a P).symm ▸ polynomial_rings_eq_lem_24 B p (q.2 m)⟩
theorem coreArithmeticDef_72 {x : σ → ℂ} (h : PolynomialRingsNs1402.PolynomialRingsNs402 R x) (i i' : σ) : PolynomialRingsNs410 (A 1 R) (x i / x i') :=
  let ⟨_, _, s, e⟩ := h; mul_div_mul_left _ _ s ▸ core_arithmetic_le_lem_4580 B (j := 0) (e i) (e i')
variable [Fintype σ] (c : Fintype.card σ ≤ A j R)
include c
theorem polynomial_rings_exists_lem_12 {P : MvPolynomial σ ℂ} {v : σ → ℂ} (p : PolynomialRingsNs8 (A j R) P) (q : ∀ i, PolynomialRingsNs410 (A j R) (v i)) : PolynomialRingsNs410 (A (j + 1) R) (eval v P) := by
  classical
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 (matrix_linear_mem_of_mvpoly_poly_lem_134 B (j := j))) (Fintype.card σ) 0 := ⟨c⟩
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 (matrix_linear_mem_of_mvpoly_poly_lem_134 B (j := j))) v 0 := ⟨fun i => q i.1⟩
  have := CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 (matrix_linear_mem_of_mvpoly_poly_lem_134 B (j := j))) p
  exact core_arithmetic_eq_lem_17296 ((PureShimuraBounds.K.core_arithmetic_le_lem (K := ℂ) (witt_subspace_le_lem_560 (matrix_linear_mem_of_mvpoly_poly_lem_134 B (j := j))) 30 (b := eval v P) :) ()) (idealDef_4 _ 30)
theorem core_arithmetic_eq_lem_4396 [DecidableEq σ] {M : Matrix σ σ ℂ} (q : ∀ i l, PolynomialRingsNs410 (A j R) (M i l)) : PolynomialRingsNs410 (A (j + 1) R) M.det := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 (matrix_linear_mem_of_mvpoly_poly_lem_134 B (j := j))) (Fintype.card σ) 0 := ⟨c⟩
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 (matrix_linear_mem_of_mvpoly_poly_lem_134 B (j := j))) M 0 := ⟨fun i => q i.1 i.2.1⟩
  exact core_arithmetic_eq_lem_17296 ((PureShimuraBounds.K.core_arithmetic_le_lem (K := ℂ) (witt_subspace_le_lem_560 (matrix_linear_mem_of_mvpoly_poly_lem_134 B (j := j))) 30 (b := M.det) :) ()) (idealDef_4 _ 30)
end
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem artin_galois_eq_lem_1722 (h : ArtinGaloisNs818 D R) (q : IsArtinGaloisEqPred1018 ℝ R y) (i l) : PolynomialRingsNs410 (A 2 R) (D.mvpoly_poly_coeff_ne_zero_lem y i l) ∧ PolynomialRingsNs410 (A 2 R) (D.pm y i l) := by
  have : PolynomialRingsNs1906 (witt_subspace_le_lem_560 h.1) D.L 0 := ⟨h.2.1⟩
  have : LinearRecurrenceNs138 ℝ (witt_subspace_le_lem_560 h.1) y 0 := ⟨q⟩
  exact ⟨(CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.2.2 _ _ (matrix_linear_mem_of_mvpoly_poly_lem_134 h.1 (j := 1))).2 fun x => PolynomialRingsNs274.polynomial_rings_le_lem_1476 ((PureShimuraBounds.K.core_arithmetic_le_lem (K := ℝ) (witt_subspace_le_lem_560 h.1) 30 (b := D.mvpoly_poly_coeff_ne_zero_lem y) :) (i, l, x)) (polynomial_rings_le_lem_248 _ 30),
    (CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.2.2 _ _ (matrix_linear_mem_of_mvpoly_poly_lem_134 h.1 (j := 1))).2 fun x => PolynomialRingsNs274.polynomial_rings_le_lem_1476 ((PureShimuraBounds.K.core_arithmetic_le_lem (K := ℝ) (witt_subspace_le_lem_560 h.1) 30 (b := D.pm y) :) (i, l, x)) (polynomial_rings_le_lem_248 _ 30)⟩
theorem det_eq_lem_308 (h : ArtinGaloisNs818 D R) (q : IsArtinGaloisEqPred1018 ℝ R y) {α : CoreArithmeticNs1920 D.n ℚ} (s : MatrixLinearNs1734 R α) : PolynomialRingsNs410 (A 3 R) (1 + (coeff_deg_sum_mem_lem α - 1) * D.pm y).det := by
  have B := matrix_linear_mem_of_mvpoly_poly_lem_134 h.1 (j := 2)
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) D.n 0 := ⟨IsIdealAbsExistsPred h.2.1.1⟩
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 B) (D.pm y) 0 := ⟨fun i => (artin_galois_eq_lem_1722 h q i.1 i.2.1).2⟩
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 B) (coeff_deg_sum_mem_lem α) 0 := ⟨fun i => absDef_20 (P.coeff_ne_zero_lem_18 (Rat.castHom ℂ) (s i.1 i.2.1))⟩
  exact core_arithmetic_eq_lem_17296 ((PureShimuraBounds.K.core_arithmetic_le_lem (K := ℂ) (witt_subspace_le_lem_560 B) 30 (b := (1 + (coeff_deg_sum_mem_lem α - 1) * D.pm y).det) :) ()) (idealDef_4 _ 30)

theorem abs_le_lem_2110 (e : R ≤ R') : MvpolyPolyStruct378 R ≤ MvpolyPolyStruct378 R' := IntermediateField.adjoin.mono _ _ _ fun _ h => core_arithmetic_eq_lem_17296 h e
theorem CoreArithmeticNs1236.up {K} (h : CoreArithmeticNs1236 K R) (e : R ≤ R') : CoreArithmeticNs1236 K R' := ⟨h.1, h.2.1.trans e, h.2.2.imp fun _ h => ⟨h.1.trans e, h.2⟩⟩
theorem PolynomialRingsNs64.up {K K' q} {α g : CoreArithmeticNs1920 n ℚ} (h : PolynomialRingsNs64 K q α g) (e : K ≤ K') : PolynomialRingsNs64 K' q α g := fun v μ u =>
  (h v μ u).imp fun _ h => ⟨⟨e h.1.1, h.1.2⟩, h.2⟩
theorem matrix_linear_le_lem_2262 (h : ArtinGaloisNs818 D R) (e : R ≤ R') : ArtinGaloisNs818 D R' :=
  ⟨h.1.trans e, ⟨h.2.1.1.trans e, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 e)⟩, fun i => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (h.2.2 i) e⟩
theorem artin_galois_eq_lem_3210 (h : PolynomialRingsNs1402.CoreArithmeticNs782 D R y) (e : R ≤ R') : PolynomialRingsNs1402.CoreArithmeticNs782 D R' y := ⟨h.1, fun i => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (h.2 i) e⟩

def ArtinGaloisNs394 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
variable {c c' : ℕ} {f g : ℕ → ℕ}
theorem ArtinGaloisNs394.const (n : ℕ) : ArtinGaloisNs394 n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem ArtinGaloisNs394.polynomial_rings_eq_lem_6 : ArtinGaloisNs394 1 fun X => X := fun _ _ => (pow_one _).ge
theorem ArtinGaloisNs394.mul (h : ArtinGaloisNs394 c f) (h' : ArtinGaloisNs394 c' g) : ArtinGaloisNs394 (c + c') fun X => f X * g X := fun X l =>
  (Nat.mul_le_mul (h X l) (h' X l)).trans_eq (pow_add ..).symm
theorem ArtinGaloisNs394.add (h : ArtinGaloisNs394 c f) (h' : ArtinGaloisNs394 c' g) : ArtinGaloisNs394 (c + c' + 1) fun X => f X + g X := fun X l => by
  have u := (h X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c'))
  have v := (h' X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left c' c))
  rw [pow_succ]; nlinarith
theorem ArtinGaloisNs394.pow (h : ArtinGaloisNs394 c f) (n : ℕ) : ArtinGaloisNs394 (c * n) fun X => f X ^ n := fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (h X l) n
end PureShimuraBounds.ArtinGaloisNs2080
