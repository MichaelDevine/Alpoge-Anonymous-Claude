import Proofs.ArtinGalois.PureShimuraBoundsAbs436
import Proofs.ArtinGalois.PureShimuraBoundsContainsSpecialLinear
import Proofs.MatrixLinear.MatrixLinearNs2372ConvexMeasureNs1494
import Proofs.MatrixLinear.CoreArithmeticNs3758AbsNeZero
import Proofs.CoreArithmetic.CoreArithmeticNs1438Sum340

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs634
open PureShimura PureShimura.PolynomialRingsNs280 PureShimura.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}

theorem witt_subspace_eq_lem_1726 (j k x : ℕ) : absDef_436 (j + k) x = absDef_436 j (absDef_436 k x) := by
  induction j with
  | zero => rw [zero_add]; rfl
  | succ j ih => rw [Nat.succ_add, absDef_436, ih, absDef_436]
theorem core_arithmetic_le_lem_4264 (k : ℕ) {a b : ℕ} (l : a ≤ b) : absDef_436 k a ≤ absDef_436 k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem core_arithmetic_le_lem_5336 (k x : ℕ) : x ≤ absDef_436 k x := k.rec le_rfl fun _ h => h.trans Nat.lt_two_pow_self.le
theorem core_arithmetic_le_lem_5828 (b : ContainsSpecialLinear X) : X ^ 8 ≤ 2 ^ X := by
  have h := @Nat.lt_two_pow_self (X / 16)
  refine (Nat.pow_le_pow_left (show X ≤ 2 ^ (X / 16) * 2 ^ (X / 16) from ?_) 8).trans ?_
  · generalize 2 ^ (X / 16) = y at h
    unfold ContainsSpecialLinear at b
    exact le_trans (by omega : X ≤ 16 * y) (Nat.mul_le_mul_right _ (by omega))
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
theorem core_arithmetic_ne_zero_lem_632 (b : ContainsSpecialLinear X) (h : k ≤ k') : X ^ k ≤ X ^ k' := Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) b) h
theorem core_arithmetic_eq_lem_192 (b : ContainsSpecialLinear X) (h : k ≤ 9 * X ^ 2) : (X : ℝ) ^ k ≤ absDef_436 2 X := by
  have : X * k ≤ 2 ^ X := le_trans (le_trans (Nat.mul_le_mul_left X (h.trans (Nat.mul_le_mul_right _ (le_trans (by decide) b))))
    ((show _ = X ^ 4 by ring).trans_le (core_arithmetic_ne_zero_lem_632 b (by decide)))) (core_arithmetic_le_lem_5828 b)
  exact_mod_cast ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans_eq (pow_mul ..).symm).trans (Nat.pow_le_pow_right two_pos this)
theorem core_arithmetic_le_lem_4780 (h : k ≤ 7 * X) : absDef_436 k X ≤ ack 6 X := by
  have t : ∀ k, absDef_436 k X ≤ ack 4 (X + k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 4 X).le
    | succ k ih =>
      rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, absDef_436, pow_add]
      have h1 : 2 ^ absDef_436 k X ≤ 2 ^ ack (3 + 1) (X + k) := Nat.pow_le_pow_right two_pos ih
      have h2 := Nat.two_pow_pos (ack (3 + 1) (X + k))
      generalize 2 ^ ack (3 + 1) (X + k) = y at h1 h2 ⊢
      omega
  refine (t k).trans ((ack_mono_right 4 (show _ ≤ ack 3 X from ?_)).trans (ack_ack_lt_ack_max_add_two 4 3 X).le)
  have := @Nat.lt_two_pow_self X
  rw [ack_three, pow_add]
  omega

theorem artinGaloisDef_56 {ι α : Type} [Fintype ι] [Preorder α] (μ : ι → α) {x : ι → ℝ} {C K : ℝ} (k : 1 ≤ K) (c : 0 ≤ C)
    (h : ∀ i M, C ≤ M → (∀ j, μ j < μ i → x j ≤ M) → x i ≤ K * M) (i : ι) : x i ≤ K ^ Fintype.card ι * C := by
  classical
  have : ∀ r i, (univ.filter fun j => μ j < μ i).card < r → x i ≤ K ^ r * C := fun r => by
    induction r with
    | zero => intro i l; omega
    | succ r ih =>
      intro i l
      rw [pow_succ', mul_assoc]
      refine h i _ (le_mul_of_one_le_left c (one_le_pow₀ k)) fun j e =>
        ih j (lt_of_lt_of_le (card_lt_card ((ssubset_iff_of_subset fun p m => ?_).2 ⟨j, by simpa using e, by simp⟩)) (Nat.le_of_lt_succ l))
      simp only [mem_filter, mem_univ, true_and] at m ⊢
      exact m.trans e
  exact this _ i (card_lt_card (filter_ssubset.2 ⟨i, mem_univ _, lt_irrefl _⟩))
theorem matrix_linear_le_lem_2338 {b x : IsPolynomialRingsEqPred490 n ℝ} {S M : ℝ} (h : ∀ j, |b j| ≤ S) (h' : ∀ j, b j ≠ 0 → |x j| ≤ M) (m : 0 ≤ M) : |∑ j, b j * x j| ≤ n * (S * M) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (S * M) fun j _ => ?_).trans_eq (by simp))
  have s := (abs_nonneg _).trans (h j)
  by_cases e : b j = 0
  · rw [e, zero_mul, abs_zero]; positivity
  · rw [abs_mul]; exact mul_le_mul (h j) (h' j e) (abs_nonneg _) s

def AbelianHeightsNs314 (X k : ℕ) (M : CoreArithmeticNs1920 n ℝ) : Prop := ∀ i j, |M i j| ≤ (X : ℝ) ^ k
def IsPolynomialRingsNeZeroPred10 (X k : ℕ) (v : IsPolynomialRingsEqPred490 n ℝ) : Prop := ∀ i, |v i| ≤ (X : ℝ) ^ k
section
variable {M M' Q : CoreArithmeticNs1920 n ℝ} {v v' : IsPolynomialRingsEqPred490 n ℝ}
theorem IsCoreArithmeticEqPred2 (b : ContainsSpecialLinear X) : (2 : ℝ) ≤ X := by exact_mod_cast le_trans (by decide) b
theorem card_abs_prod_le_lem (b : ContainsSpecialLinear X) (h : k ≤ k') : (X : ℝ) ^ k ≤ X ^ k' := by exact_mod_cast core_arithmetic_ne_zero_lem_632 b h
theorem sum_eq_lem_42 (l : n ≤ X) (h : IsPolynomialRingsNeZeroPred10 X k v) (h' : IsPolynomialRingsNeZeroPred10 X k' v') : |v ⬝ᵥ v'| ≤ (X : ℝ) ^ (k + k' + 1) :=
  (matrix_linear_le_lem_2338 h (fun j _ => h' j) (by positivity)).trans (by rw [pow_succ', pow_add]; gcongr)
theorem abs_le_lem_986 (b : ContainsSpecialLinear X) {x y : ℝ} (h : |x| ≤ (X : ℝ) ^ k) (h' : |y| ≤ (X : ℝ) ^ k) : |x| + |y| ≤ (X : ℝ) ^ (k + 1) := by
  have := mul_le_mul_of_nonneg_left (IsCoreArithmeticEqPred2 b) (show 0 ≤ (X : ℝ) ^ k by positivity)
  rw [pow_succ]; linarith
theorem AbelianHeightsNs314.mul (l : n ≤ X) (h : AbelianHeightsNs314 X k M) (h' : AbelianHeightsNs314 X k' M') : AbelianHeightsNs314 X (k + k' + 1) (M * M') := fun i j => sum_eq_lem_42 l (h i) fun r => h' r j
theorem AbelianHeightsNs314.matrix_linear_eq_lem_120 (l : n ≤ X) (h : AbelianHeightsNs314 X k M) (h' : IsPolynomialRingsNeZeroPred10 X k' v) : IsPolynomialRingsNeZeroPred10 X (k + k' + 1) (M *ᵥ v) := fun i => sum_eq_lem_42 l (h i) h'
theorem AbelianHeightsNs314.mvpoly_poly_eq_lem_4 (h : AbelianHeightsNs314 X k M) : AbelianHeightsNs314 X k Mᵀ := fun i j => h j i
theorem AbelianHeightsNs314.add (b : ContainsSpecialLinear X) (h : AbelianHeightsNs314 X k M) (h' : AbelianHeightsNs314 X k M') : AbelianHeightsNs314 X (k + 1) (M + M') := fun i j => (abs_add_le _ _).trans (abs_le_lem_986 b (h i j) (h' i j))
theorem AbelianHeightsNs314.up {Y : ℕ} (h : AbelianHeightsNs314 X k M) (l : (X : ℝ) ^ k ≤ Y) : AbelianHeightsNs314 Y 1 M := fun i j => (h i j).trans (l.trans_eq (pow_one _).symm)
theorem wittSubspaceDef_30 (h : ‖v‖ ≤ X) : IsPolynomialRingsNeZeroPred10 X 1 v := fun i => (norm_le_pi_norm v i).trans (h.trans_eq (pow_one _).symm)
theorem AbelianHeightsNs314.core_arithmetic_eq_lem_90 {P : CoreArithmeticNs1920 n ℤ} (b : ContainsSpecialLinear X) (l : n ≤ X) (d : P.det ≠ 0) (h : AbelianHeightsNs314 X k (MatrixLinearNs2372.matrixMatrixDef_80 P)) : AbelianHeightsNs314 X (n + k * n) (MatrixLinearNs2372.matrixMatrixDef_80 P)⁻¹ := fun i j => by
  have d1 : 1 ≤ |(MatrixLinearNs2372.matrixMatrixDef_80 P).det| := by
    rw [show (MatrixLinearNs2372.matrixMatrixDef_80 P).det = P.det from ((Int.castRingHom ℝ).map_det P).symm]
    exact_mod_cast Int.one_le_abs d
  have := det_le (A := (MatrixLinearNs2372.matrixMatrixDef_80 P).updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) (x := (X : ℝ) ^ k) fun r s => by
    have := card_abs_prod_le_lem b k.zero_le
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [by simpa using this, by simp, h r s]
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul, Ring.inverse_eq_inv', abs_inv, adjugate_apply, pow_add, pow_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ d1)).trans (this.trans ?_)
  rw [Fintype.card_fin, nsmul_eq_mul]
  gcongr
  exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left l n)
theorem core_arithmetic_le_lem (h : Q.PosSemidef) (u v : IsPolynomialRingsEqPred490 n ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from h.1, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * (u ⬝ᵥ Q *ᵥ v)) (c := v ⬝ᵥ Q *ᵥ v) fun t =>
    (h.dotProduct_mulVec_nonneg (t • u + v)).trans_eq (by
      simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, s, smul_eq_mul]
      ring)
  rw [discrim] at this
  linarith
theorem abs_le_lem_2302 (h : Q.PosSemidef) {i j} {C : ℝ} (p : Q i i ≤ C) (q : Q j j ≤ C) : |Q i j| ≤ C := by
  have := core_arithmetic_le_lem h (Pi.single i 1) (Pi.single j 1)
  have c := h.diag_nonneg (i := j)
  simp only [mulVec_single_one, single_dotProduct, one_mul, col_apply] at this
  exact abs_le_of_sq_le_sq' (this.trans ((mul_le_mul p q c (c.trans q)).trans_eq (sq C).symm)) (c.trans q) |> abs_le.2
theorem matrix_linear_eq_zero_lem_858 (h : Q.PosSemidef) (e : Q * M = 1) (i) : v i ^ 2 ≤ M i i * (v ⬝ᵥ Q *ᵥ v) := by
  have := core_arithmetic_le_lem h v (M *ᵥ Pi.single i 1)
  rw [mulVec_mulVec, e, one_mulVec] at this
  simpa only [dotProduct_single, mul_one, mulVec_single_one, col_apply, mul_comm] using this

variable (l : Fin n → Fin a → ℤ)
def CoreArithmeticNs1540 (M : CoreArithmeticNs1920 n ℝ) : Prop := ∀ r j, ¬ l j < l r → M r j = 0
def matrix_linear_le_lem_12 (m : Fin a) : CoreArithmeticNs1920 n ℝ := diagonal fun i => l i m
variable {l}
theorem CoreArithmeticNs1540.add (h : CoreArithmeticNs1540 l M) (h' : CoreArithmeticNs1540 l M') : CoreArithmeticNs1540 l (M + M') := fun r j e => by rw [Matrix.add_apply, h r j e, h' r j e, add_zero]
theorem CoreArithmeticNs1540.core_arithmetic_prop_lem_12 (h : CoreArithmeticNs1540 l M) (h' : CoreArithmeticNs1540 l M') : CoreArithmeticNs1540 l (M - M') := fun r j e => by rw [Matrix.sub_apply, h r j e, h' r j e, sub_zero]
theorem CoreArithmeticNs1540.mul (h : CoreArithmeticNs1540 l M) (h' : CoreArithmeticNs1540 l M') : CoreArithmeticNs1540 l (M * M') := fun r j e => mul_apply.trans <| sum_eq_zero fun s _ => by
  by_cases c : l s < l r
  · rw [h' s j fun c' => e (c'.trans c), mul_zero]
  · rw [h r s c, zero_mul]
theorem CoreArithmeticNs1540.card_abs_prod_le_lem (h : CoreArithmeticNs1540 l M) (h' : CoreArithmeticNs1540 l M') (m m') : CoreArithmeticNs1540 l ((matrix_linear_le_lem_12 l m + M) * (matrix_linear_le_lem_12 l m' + M') - diagonal fun i => (l i m : ℝ) * l i m') := by
  rw [show _ - _ = matrix_linear_le_lem_12 l m * M' + M * matrix_linear_le_lem_12 l m' + M * M' by rw [← diagonal_mul_diagonal, matrix_linear_le_lem_12, matrix_linear_le_lem_12]; noncomm_ring]
  exact CoreArithmeticNs1540.add (fun r j e => by simp [matrix_linear_le_lem_12, h r j e, h' r j e]) (h.mul h')
theorem CoreArithmeticNs1540.mvpoly_poly_eq_lem_4 (h : CoreArithmeticNs1540 l M) : M.trace = 0 := sum_eq_zero fun i _ => h i i (lt_irrefl _)
theorem matrix_linear_le_lem_14 {x : ℝ} {z : ℤ} (h : z ≠ 0) : |x| ≤ |z * x| := by
  rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs h)
theorem card_eq_lem_12 (b : ContainsSpecialLinear X) (x : n ≤ X) (T : Fin a → Prop) (h : ∀ m, T m → ∃ B, CoreArithmeticNs1540 l B ∧ AbelianHeightsNs314 X 1 B ∧ (matrix_linear_le_lem_12 l m + B) *ᵥ v = 0)
    (h0 : ∀ i, (∀ m, T m → l i m = 0) → |v i| ≤ (X : ℝ) ^ k) : IsPolynomialRingsNeZeroPred10 X (2 * n + k) v := fun i => by
  have linear_recurrence_eq_lem_486 : 1 ≤ (X : ℝ) ^ 2 := (pow_zero _).symm.trans_le (card_abs_prod_le_lem b (by decide))
  refine (artinGaloisDef_56 l (x := fun i => |v i|) linear_recurrence_eq_lem_486 (C := (X : ℝ) ^ k) (by positivity) (fun i M c ih => ?_) i).trans_eq (by rw [Fintype.card_fin]; ring)
  have m0 : 0 ≤ M := le_trans (by positivity) c
  by_cases e : ∀ m, T m → l i m = 0
  · exact ((h0 i e).trans c).trans (le_mul_of_one_le_left m0 linear_recurrence_eq_lem_486)
  push Not at e
  obtain ⟨m, t, e⟩ := e
  obtain ⟨B, s, d, z⟩ := h m t
  have := congrFun z i
  rw [add_mulVec, Pi.add_apply, matrix_linear_le_lem_12, mulVec_diagonal, Pi.zero_apply, add_eq_zero_iff_eq_neg] at this
  refine (matrix_linear_le_lem_14 e).trans ?_
  rw [this, abs_neg]
  refine (matrix_linear_le_lem_2338 (d i) (fun j u => ih j (not_not.1 fun w => u (s i j w))) m0).trans ?_
  rw [sq, pow_one, mul_assoc]; gcongr
theorem IsTensorLiouvilleLtPred (b : ContainsSpecialLinear X) (x : n ≤ X) {χ : IsPolynomialRingsEqPred490 n ℝ} (c0 : ∀ i, 0 < χ i) (matrix_linear_eq_lem_6810 : ∀ i j, l i ≤ l j → χ j ≤ χ i)
    (h : ∀ m, ∃ B, CoreArithmeticNs1540 l B ∧ AbelianHeightsNs314 X 1 B ∧ (matrix_linear_le_lem_12 l m + B)ᵀ * Q = Q * (matrix_linear_le_lem_12 l m + B))
    (h0 : ∀ i j, l i = l j → |Q i j| ≤ X * χ i) (i j) : |Q i j| ≤ (X : ℝ) ^ (3 * (n * n) + 1) * χ i := by
  have linear_recurrence_eq_lem_486 : 1 ≤ (X : ℝ) ^ 3 := (pow_zero _).symm.trans_le (card_abs_prod_le_lem b (by decide))
  refine (div_le_iff₀ (c0 i)).1 ((artinGaloisDef_56 (fun p : Fin n × Fin n => -(l p.1 + l p.2)) (x := fun p => |Q p.1 p.2| / χ p.1) linear_recurrence_eq_lem_486 (C := X)
    (by positivity) (fun ⟨i, j⟩ M c ih => (div_le_iff₀ (c0 i)).2 ?_) (i, j)).trans_eq (by simp [pow_succ, pow_mul]))
  have m0 : 0 ≤ M * χ i := mul_nonneg (le_trans (by positivity) c) (c0 i).le
  rw [mul_assoc]
  by_cases e : l i = l j
  · exact ((h0 i j e).trans (mul_le_mul_of_nonneg_right c (c0 i).le)).trans (le_mul_of_one_le_left m0 linear_recurrence_eq_lem_486)
  obtain ⟨m, e⟩ := Function.ne_iff.1 e
  obtain ⟨B, s, d, z⟩ := h m
  have := congrFun (congrFun z i) j
  rw [transpose_add, add_mul, mul_add, Matrix.add_apply, Matrix.add_apply, matrix_linear_le_lem_12, diagonal_transpose, diagonal_mul, mul_diagonal] at this
  have u1 := matrix_linear_le_lem_2338 (x := fun r => Q r j) (d · i) (fun r u => have w := not_not.1 fun w => u (s r i w)
    ((div_le_iff₀ (c0 r)).1 (ih (r, j) (neg_lt_neg (add_lt_add_left w _)))).trans
      (mul_le_mul_of_nonneg_left (matrix_linear_eq_lem_6810 _ _ w.le) (le_trans (by positivity) c))) m0
  have core_arithmetic_eq_lem_20322 := matrix_linear_le_lem_2338 (x := fun r => Q i r) (d · j) (fun r u =>
    (div_le_iff₀ (c0 i)).1 (ih (i, r) (neg_lt_neg (add_lt_add_right (not_not.1 fun w => u (s r j w)) _)))) m0
  refine (matrix_linear_le_lem_14 (sub_ne_zero.2 e)).trans ?_
  rw [show ((l i m - l j m : ℤ) : ℝ) * Q i j = ∑ r, B r j * Q i r - ∑ r, B r i * Q r j by
    simp only [mul_apply, transpose_apply, mul_comm (Q i _)] at this; push_cast; linarith]
  refine (abs_sub _ _).trans ((add_le_add core_arithmetic_eq_lem_20322 u1).trans ?_)
  rw [← two_mul, pow_one, pow_three, mul_assoc, mul_assoc]
  gcongr
  exact IsCoreArithmeticEqPred2 b
end

variable {D : PolynomialRingsNs280} {x y w w' : IsPolynomialRingsEqPred490 D.n ℝ}
theorem IsAbsPropPred2 {z : ℤ} (h : |z| ≤ X) : |(z : ℝ)| ≤ (X : ℝ) ^ 1 := by rw [pow_one]; exact_mod_cast h
theorem submodule_le_lem_136 {Y : ℕ} (s : ConvexMeasurePermNs D.L X) (u : X ≤ Y) : ConvexMeasurePermNs D.L Y := ⟨s.1.trans u, fun i j k => (s.2 i j k).trans (Nat.cast_le.2 u)⟩
theorem schemes_curves_prop_lem_1272 (s : ConvexMeasurePermNs D.L X) (h : IsPolynomialRingsNeZeroPred10 X k w) : AbelianHeightsNs314 X (k + 1 + 1) (ad D.L ℝ w) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact sum_eq_lem_42 s.1 h (v' := fun r => D.L.c r i j) fun r => IsAbsPropPred2 (s.2 r i j)
theorem core_arithmetic_eq_lem_4774 (s : ConvexMeasurePermNs D.L X) : AbelianHeightsNs314 X 4 (matrix_linear_mem_lem_2370 D.L ℝ) := fun i j => by
  have c : ∀ i, AbelianHeightsNs314 X 1 (MatrixLinearNs2372.matrixMatrixDef_80 (D.L.c i)) := fun i j r => IsAbsPropPred2 (s.2 i j r)
  simpa [matrix_linear_mem_lem_2370, trace, MatrixLinearNs2372.matrixMatrixDef_80, dotProduct, mul_apply] using
    sum_eq_lem_42 s.1 (k' := 0) (v' := 1) (fun r => (c i).mul s.1 (c j) r r) fun r => by simp

variable (X) (N h : Fin a → IsPolynomialRingsEqPred490 D.n ℝ) (p p' : CoreArithmeticNs1920 D.n ℝ) (l : Fin D.n → Fin a → ℤ) (ℓ : Fin a → ℝ)
def U (r : Fin a → ℝ) : IsPolynomialRingsEqPred490 D.n ℝ := ∑ j, r j • N j
def IsCoreArithmeticEqPred1610 (r : Fin a → ℝ) (x y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 (U N r)) x y
def complex_analytic_eq_lem_4 (k j : Fin a) : ℝ := if j ≤ k then 1 else 0
abbrev ConvexMeasureNs1494 (h : IsPolynomialRingsEqPred490 D.n ℝ) (c : ℤ) (w : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ad D.L ℝ h *ᵥ w = (c : ℝ) • w
def q (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 D.n ℝ := pᵀ * D.exp_norm_exists_lem_6 y * p
def polynomial_rings_exists_lem_10 (w : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 D.n ℝ := p' * ad D.L ℝ w * p
def convexMeasureDef_662 : CoreArithmeticNs1920 D.n ℝ := NormedSpace.exp (ad D.L ℝ (∑ m, ℓ m • h m))
def E (i : Fin D.n) : ℝ := Real.exp (∑ m, ℓ m * l i m)
def CoreArithmeticNs3786 (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∀ i, q p y i i ≤ X * E l ℓ i ^ 2
structure ComplexAnalyticNs18 : Prop where
  b : ContainsSpecialLinear X
  sl : ConvexMeasurePermNs D.L X
  e : p * p' = 1
  matrixDef_798 : ∀ m i, ConvexMeasureNs1494 (h m) (l i m) (pᵀ i)
  dom : ∀ i k j, 0 < l i k → 0 ≤ l i j
  two : ∀ k, ∀ j ≤ k, ConvexMeasureNs1494 (h k) 2 (N j)
  sz : AbelianHeightsNs314 X 1 p ∧ AbelianHeightsNs314 X 1 p' ∧ AbelianHeightsNs314 X 1 (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹ ∧ ∀ k, ‖h k‖ ≤ X
  fl : ∀ x ∈ D.X, ∀ r, (0 ≤ r → ∃ y, IsCoreArithmeticEqPred1610 N r x y) ∧ ∀ y, IsCoreArithmeticEqPred1610 N r x y → ∀ r' y', IsCoreArithmeticEqPred1610 N r' y y' ↔ IsCoreArithmeticEqPred1610 N (r' + r) x y'
  sumDef_80 : ∀ Y, X ≤ Y → ∀ k, ∀ x ∈ D.X, AbelianHeightsNs314 Y 5 (D.exp_norm_exists_lem_6 x) → ∀ t, 0 ≤ t → ∀ y, IsCoreArithmeticEqPred1610 N (t • complex_analytic_eq_lem_4 k) x y → ∀ i, q p y i i * (1 + t) ^ l i k ≤ absDef_436 6 Y
  hg : ∀ k, ∀ x ∈ D.X, ∃ w₁ w₂, ConvexMeasureNs1494 (h k) 1 w₁ ∧ ConvexMeasureNs1494 (h k) 2 w₂ ∧ ∀ u y, ConvexMeasureNs1494 (h k) 2 u → D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 u) x y → MatrixLinearNs2128 D.L y (h k + w₁ + w₂)
def MatrixLinearNs92 (k : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧ (∃ ℓ ≤ 0, (∀ m : Fin a, m < k → ℓ m = 0) ∧ CoreArithmeticNs3786 X p l ℓ y) ∧
  ∀ m : Fin a, k ≤ m → ∃ w, CoreArithmeticNs1540 l (polynomial_rings_exists_lem_10 p p' w) ∧ AbelianHeightsNs314 X 1 (polynomial_rings_exists_lem_10 p p' w) ∧ ∀ r : Fin a → ℝ, (∀ j : Fin a, k ≤ j → r j = 0) →
    ∀ y', IsCoreArithmeticEqPred1610 N r y y' → MatrixLinearNs2128 D.L y' (h m + w)
variable {N X h p p' l ℓ}
theorem norm_le_of_matrix_abs_lem_2 (b : Fin a → ℤ) (e : ∀ m, ℓ m ≠ 0 → ConvexMeasureNs1494 (h m) (b m) w) : convexMeasureDef_662 h ℓ *ᵥ w = Real.exp (∑ m, ℓ m * b m) • w :=
  (PureShimura.N.CoreArithmeticNs1438.core_arithmetic_eq_lem_16762.1 _ _).1 _ _ (by
    rw [sum_mem_lem_2116, sum_mulVec, sum_smul]
    refine sum_congr rfl fun m _ => ?_
    by_cases c : ℓ m = 0
    · simp [c, sum_eq_zero_lem_176]
    · rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, e m c, smul_smul])
theorem matrix_linear_eq_lem_11738 (c : IsPolynomialRingsEqPred490 D.n ℝ) : c ⬝ᵥ q p y *ᵥ c = (p *ᵥ c) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ p *ᵥ c := by
  rw [q, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem matrix_linear_eq_lem_1060 (hy : y ∈ D.X) : (q p y).PosSemidef := (matrix_linear_mem_lem_2604 hy).2.posSemidef.conjTranspose_mul_mul_same p
theorem core_arithmetic_eq_lem_20068 (w : IsPolynomialRingsEqPred490 D.n ℝ) : w ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ w = -(ad D.L ℝ w * ad D.L ℝ (matrixDef_210 D.L y *ᵥ w)).trace := by
  rw [← matrix_linear_eq_lem_12614, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
theorem core_arithmetic_le_lem_22 (t : ℝ) (r : Fin a → ℝ) : U N (t • r) = t • U N r := by simp only [U, smul_sum, smul_assoc, Pi.smul_apply]
theorem absDef_32 : D.e2 (I • mvpoly_poly_eq_lem_10 (U N 0)) = 1 := by
  rw [show I • mvpoly_poly_eq_lem_10 (U N 0) = 0 from funext fun i => by simp [U, mvpoly_poly_eq_lem_10]]; simp [e2, sum_eq_zero_lem_176]
theorem absDef_12 (hx : x ∈ D.X) : IsCoreArithmeticEqPred1610 N 0 x x := ⟨hx, by simp [absDef_32]⟩
namespace ComplexAnalyticNs18
variable (s : ComplexAnalyticNs18 X N h p p' l)
include s
theorem up {Y : ℕ} (u : X ≤ Y) : ComplexAnalyticNs18 Y N h p p' l :=
  have c : (X : ℝ) ≤ Y := Nat.cast_le.2 u
  have d := (pow_one _).trans_le c
  { s with
    b := le_trans s.b u, sl := submodule_le_lem_136 s.sl u
    sz := ⟨s.sz.1.up d, s.sz.2.1.up d, s.sz.2.2.1.up d, fun k => (s.sz.2.2.2 k).trans c⟩, sumDef_80 := fun Z z => s.sumDef_80 Z (u.trans z) }
theorem e' : p' * p = 1 := mul_eq_one_comm.1 s.e
theorem measurableDef_2 : p'ᵀ * pᵀ = 1 := by rw [← transpose_mul, s.e, transpose_one]
theorem polynomial_rings_eq_lem_24 : polynomial_rings_exists_lem_10 p p' w * polynomial_rings_exists_lem_10 p p' w' = p' * (ad D.L ℝ w * ad D.L ℝ w') * p := by
  simp only [polynomial_rings_exists_lem_10, Matrix.mul_assoc]; rw [← Matrix.mul_assoc p, s.e, Matrix.one_mul]
theorem matrix_eq_lem_1842 : (ad D.L ℝ w * ad D.L ℝ w').trace = (polynomial_rings_exists_lem_10 p p' w * polynomial_rings_exists_lem_10 p p' w').trace := by
  rw [s.polynomial_rings_eq_lem_24, trace_mul_cycle p', s.e, Matrix.one_mul]
theorem IsIntegralExistsPred : polynomial_rings_exists_lem_10 p p' w *ᵥ p' *ᵥ w' = p' *ᵥ ad D.L ℝ w *ᵥ w' := by
  simp only [polynomial_rings_exists_lem_10, mulVec_mulVec, Matrix.mul_assoc, s.e, Matrix.mul_one]
theorem absSumDef_22 (m) : polynomial_rings_exists_lem_10 p p' (h m + w) = matrix_linear_le_lem_12 l m + polynomial_rings_exists_lem_10 p p' w := by
  have : ad D.L ℝ (h m) * p = p * matrix_linear_le_lem_12 l m := Matrix.ext fun r i => (congrFun (s.matrixDef_798 m i) r).trans (by simp [matrix_linear_le_lem_12, mul_comm])
  rw [polynomial_rings_exists_lem_10, matrix_linear_eq_lem_7480, mul_add, add_mul, Matrix.mul_assoc, this, ← Matrix.mul_assoc, s.e', Matrix.one_mul]; rfl
theorem absDef_20 (m) : polynomial_rings_exists_lem_10 p p' (h m) = matrix_linear_le_lem_12 l m := by simpa [polynomial_rings_exists_lem_10, sum_eq_zero_lem_176] using s.absSumDef_22 (w := 0) m
theorem wt {m i} {c : ℤ} (e : ConvexMeasureNs1494 (h m) c w) (u : (p' *ᵥ w) i ≠ 0) : l i m = c := by
  have := congrFun (s.IsIntegralExistsPred (w := h m) (w' := w)) i
  rw [s.absDef_20, matrix_linear_le_lem_12, mulVec_diagonal, e, mulVec_smul] at this
  exact_mod_cast mul_right_cancel₀ u this
theorem mvpoly_poly_ideal_mem_lem_34 {m} {c : ℤ} (e : ConvexMeasureNs1494 (h m) c w) (c0 : 0 < c) : CoreArithmeticNs1540 l (polynomial_rings_exists_lem_10 p p' w) := fun r j u => by
  have : w = ∑ i, (p' *ᵥ w) i • pᵀ i := by
    rw [← vecMul_eq_sum, vecMul_transpose, mulVec_mulVec, s.e, one_mulVec]
  rw [polynomial_rings_exists_lem_10, this, sum_mem_lem_2116, mul_sum, sum_mul, Matrix.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun v => not_not.1 fun v' => u ?_)
  have z : ∀ m, l r m = l i m + l j m := fun m =>
    s.wt (w := ad D.L ℝ (pᵀ i) *ᵥ pᵀ j) ((matrix_linear_eq_lem_7748 (s.matrixDef_798 m i) (s.matrixDef_798 m j)).trans (by rw [Int.cast_add])) v'
  have o := c0.trans_eq (s.wt e v).symm
  exact Pi.lt_def.2 ⟨fun m' => (le_add_of_nonneg_left (s.dom _ _ m' o)).trans_eq (z m').symm, m, (lt_add_of_pos_left _ o).trans_eq (z m).symm⟩
theorem sym (hy : y ∈ D.X) (e : MatrixLinearNs2128 D.L y w) : (polynomial_rings_exists_lem_10 p p' w)ᵀ * q p y = q p y * polynomial_rings_exists_lem_10 p p' w := by
  have : (ad D.L ℝ w)ᵀ * D.exp_norm_exists_lem_6 y = D.exp_norm_exists_lem_6 y * ad D.L ℝ w := MatrixLinearNs2128.sym (matrix_linear_mem_lem_2604 hy) e
  simp only [polynomial_rings_exists_lem_10, q, transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc p'ᵀ, s.measurableDef_2, Matrix.one_mul, ← Matrix.mul_assoc p, s.e, Matrix.one_mul, ← Matrix.mul_assoc _ (D.exp_norm_exists_lem_6 y), this, Matrix.mul_assoc]
theorem polynomialRingsDef_124 (hy : y ∈ D.X) {m m'} (e : MatrixLinearNs2128 D.L y (h m + w)) (e' : MatrixLinearNs2128 D.L y (h m' + w')) (u : CoreArithmeticNs1540 l (polynomial_rings_exists_lem_10 p p' w)) (u' : CoreArithmeticNs1540 l (polynomial_rings_exists_lem_10 p p' w')) :
    (matrix_linear_le_lem_12 l m + polynomial_rings_exists_lem_10 p p' w) *ᵥ p' *ᵥ (h m' + w') = 0 := by
  rw [← s.absSumDef_22, s.IsIntegralExistsPred, show ad D.L ℝ _ *ᵥ _ = 0 from not_not.1 fun z => ((matrix_linear_mem_lem_2604 hy).2.dotProduct_mulVec_pos z).ne' ?_, mulVec_zero]
  have v : CoreArithmeticNs1540 l (polynomial_rings_exists_lem_10 p p' (ad D.L ℝ (h m + w) *ᵥ (h m' + w'))) := by
    rw [polynomial_rings_exists_lem_10, matrix_linear_eq_lem_4996, mul_sub, sub_mul, ← s.polynomial_rings_eq_lem_24, ← s.polynomial_rings_eq_lem_24, s.absSumDef_22, s.absSumDef_22]
    simpa [mul_comm] using (u.card_abs_prod_le_lem u' m m').core_arithmetic_prop_lem_12 (u'.card_abs_prod_le_lem u m' m)
  refine (core_arithmetic_eq_lem_20068 (ad D.L ℝ _ *ᵥ _)).trans ?_
  rw [(matrix_linear_eq_lem_8440 (matrix_linear_mem_lem_2604 hy).1).matrix_linear_le_of_matrix_lem_2, e, e', matrix_linear_eq_lem_11984, neg_mulVec, mulVec_neg, neg_neg, s.matrix_eq_lem_1842, (v.mul v).mvpoly_poly_eq_lem_4, neg_zero]
theorem core_arithmetic_eq_lem_42 (u : IsPolynomialRingsNeZeroPred10 X k w) : AbelianHeightsNs314 X (k + 6) (polynomial_rings_exists_lem_10 p p' w) := fun i j =>
  ((s.sz.2.1.mul s.sl.1 (schemes_curves_prop_lem_1272 s.sl u)).mul s.sl.1 s.sz.1 i j).trans (card_abs_prod_le_lem s.b (by omega))
theorem coeff_sum_mem_lem_80 {m} (e : MatrixLinearNs2128 D.L y (h m + w)) (u : CoreArithmeticNs1540 l (polynomial_rings_exists_lem_10 p p' w)) : (h m + w) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ (h m + w) ≤ (X : ℝ) ^ 15 := by
  have v : IsPolynomialRingsNeZeroPred10 X 7 fun i => l i m := fun i => by simpa [s.absDef_20, matrix_linear_le_lem_12] using s.core_arithmetic_eq_lem_42 (wittSubspaceDef_30 (s.sz.2.2.2 m)) i i
  rw [core_arithmetic_eq_lem_20068, e, matrix_linear_eq_lem_11984, mul_neg, trace_neg, neg_neg, s.matrix_eq_lem_1842, s.absSumDef_22, sub_eq_zero.1 ((trace_sub _ _).symm.trans (u.card_abs_prod_le_lem u m m).mvpoly_poly_eq_lem_4), trace_diagonal]
  exact (le_abs_self _).trans (sum_eq_lem_42 s.sl.1 v v)
theorem matrix_linear_eq_lem_120 (ℓ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : q p y = diagonal (E l ℓ) * q p (convexMeasureDef_662 h ℓ *ᵥ y) * diagonal (E l ℓ) := by
  have g : MatrixLinearNs2814 D.L (convexMeasureDef_662 h ℓ) := core_arithmetic_mem_lem_320 _
  have i : convexMeasureDef_662 h ℓ * _ = 1 := core_arithmetic_eq_lem_19690 _
  have e : convexMeasureDef_662 h ℓ * p = p * diagonal (E l ℓ) := Matrix.ext fun r i => (congrFun (norm_le_of_matrix_abs_lem_2 (l i) fun m _ => s.matrixDef_798 m i) r).trans (by simp [E, mul_comm])
  have m : D.exp_norm_exists_lem_6 y = (convexMeasureDef_662 h ℓ)ᵀ * D.exp_norm_exists_lem_6 (convexMeasureDef_662 h ℓ *ᵥ y) * convexMeasureDef_662 h ℓ := by
    show -(_ * matrixDef_210 D.L y) = _ * -(_ * matrixDef_210 D.L _) * _
    rw [g.matrixDef_210 i, mul_neg, neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, g.matrix_linear_mem_lem_2370 i, Matrix.mul_assoc,
      mul_eq_one_comm.1 i, Matrix.mul_one]
  rw [q, m, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, e, transpose_mul, diagonal_transpose]
  simp only [q, Matrix.mul_assoc]
theorem core_arithmetic_mem_lem_188 (ℓ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (i) : q p y i i = q p (convexMeasureDef_662 h ℓ *ᵥ y) i i * E l ℓ i ^ 2 := by
  rw [s.matrix_linear_eq_lem_120 ℓ y, mul_diagonal, diagonal_mul]; ring
theorem IsConvexMeasureExistsPred2 (hy : y ∈ D.X) (u : CoreArithmeticNs3786 X p l ℓ y) : AbelianHeightsNs314 X 5 (D.exp_norm_exists_lem_6 (convexMeasureDef_662 h ℓ *ᵥ y)) := by
  have v : ∀ i, q p (convexMeasureDef_662 h ℓ *ᵥ y) i i ≤ X ^ 1 := fun i =>
    le_of_mul_le_mul_right (((s.core_arithmetic_mem_lem_188 ℓ y i).symm.trans_le (u i)).trans_eq (by rw [pow_one])) (pow_pos (Real.exp_pos _) 2)
  have := (s.sz.2.1.mvpoly_poly_eq_lem_4.mul s.sl.1 (fun i j => abs_le_lem_2302 (matrix_linear_eq_lem_1060 (cont_mem_lem_18 _ hy)) (v i) (v j))).mul s.sl.1 s.sz.2.1
  rwa [q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s.measurableDef_2, Matrix.one_mul, Matrix.mul_assoc, s.e, Matrix.mul_one] at this
theorem low (hy : y ∈ D.X) (u : CoreArithmeticNs3786 X p l ℓ y) (c : IsPolynomialRingsEqPred490 D.n ℝ) (i) : E l ℓ i ^ 2 * c i ^ 2 ≤ (X : ℝ) ^ 13 * (c ⬝ᵥ q p y *ᵥ c) := by
  have z : convexMeasureDef_662 h ℓ *ᵥ y ∈ D.X := cont_mem_lem_18 _ hy
  have n := s.sl.1
  have κ := s.sz.2.2.1
  have B := s.sz.2.1.mul n (((κ.mul n (s.IsConvexMeasureExistsPred2 hy u)).mul n κ).mul n s.sz.2.1.mvpoly_poly_eq_lem_4) i i
  have d : IsUnit (matrix_linear_mem_lem_2370 D.L ℝ).det := (det_ne_zero_lem_14 D.mem).isUnit
  have := matrix_linear_eq_zero_lem_858 (v := diagonal (E l ℓ) *ᵥ c) (matrix_linear_eq_lem_1060 (p := p) z) (M := p' * ((matrix_linear_mem_lem_2370 D.L ℝ)⁻¹ * D.exp_norm_exists_lem_6 (convexMeasureDef_662 h ℓ *ᵥ y) * (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹ * p'ᵀ)) (by
    show _ * -(_ * matrixDef_210 D.L _) * _ * (_ * (_ * -(_ * matrixDef_210 D.L _) * _ * _)) = _
    simp only [mul_neg, neg_mul, neg_neg, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ d]
    rw [← Matrix.mul_assoc p, s.e, Matrix.one_mul, ← Matrix.mul_assoc (matrixDef_210 _ _), matrix_linear_eq_lem_4560 (matrix_linear_mem_lem_2604 z).1, Matrix.one_mul,
      mul_nonsing_inv_cancel_left _ _ d, mul_eq_one_comm.1 s.measurableDef_2]) i
  rw [mulVec_diagonal, mul_pow] at this
  rw [s.matrix_linear_eq_lem_120 ℓ y, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec c, ← mulVec_transpose, diagonal_transpose]
  exact this.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans B) ((matrix_linear_eq_lem_1060 z).dotProduct_mulVec_nonneg (diagonal (E l ℓ) *ᵥ c)))
theorem abs_exists_lem_394 {m} {r : Fin a → ℝ} (z : ∀ j, m < j → r j = 0) : ConvexMeasureNs1494 (h m) 2 (U N r) := by
  rw [ConvexMeasureNs1494, U, mulVec_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases le_or_gt j m with c | c
  · rw [mulVec_smul, s.two m j c, smul_comm]
  · simp [z j c]
theorem core_arithmetic_exists_lem_302 (k : Fin a) (hx : x ∈ D.X) (z : ∀ m : Fin a, m < k.1 + 1 → ℓ m = 0) (u : CoreArithmeticNs3786 X p l ℓ x) {t : ℝ} (t0 : 0 ≤ t)
    (tr : IsCoreArithmeticEqPred1610 N (t • complex_analytic_eq_lem_4 k) x y) : ∃ c ≤ 0, CoreArithmeticNs3786 (absDef_436 6 X) p l (ℓ + Pi.single k c) y := by
  have mv : D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 (convexMeasureDef_662 h ℓ *ᵥ _)) (convexMeasureDef_662 h ℓ *ᵥ x) (convexMeasureDef_662 h ℓ *ᵥ y) := PureShimura.N.CoreArithmeticNs3758.polynomial_rings_eq_lem_5700 _ _ _ _ tr
  rw [core_arithmetic_le_lem_22, mulVec_smul, norm_le_of_matrix_abs_lem_2 (h := h) (w := U N (complex_analytic_eq_lem_4 k)) (fun _ => 2) fun m c => s.abs_exists_lem_394 fun j v => ite_eq_right fun v' => c (z m (by omega)), smul_smul, ← core_arithmetic_le_lem_22] at mv
  generalize e : t * _ = t' at mv
  have t1 : 0 ≤ t' := e ▸ mul_nonneg t0 (Real.exp_pos _).le
  refine ⟨-Real.log (1 + t') / 2, by have := Real.log_nonneg (le_add_of_nonneg_right t1); linarith, fun i => ?_⟩
  have S' := s.sumDef_80 X le_rfl k _ (cont_mem_lem_18 _ hx) (s.IsConvexMeasureExistsPred2 hx u) t' t1 _ mv i
  rw [← Real.rpow_intCast,
    Real.rpow_def_of_pos (by positivity), ← le_mul_inv_iff₀ (Real.exp_pos _), ← Real.exp_neg] at S'
  rw [s.core_arithmetic_mem_lem_188 ℓ y]
  refine (mul_le_mul_of_nonneg_right S' (sq_nonneg _)).trans_eq ?_
  simp only [E, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, sq,
    mul_assoc, ← Real.exp_add]
  congr 2; ring
theorem core_arithmetic_eq_zero_lem_304 (k : Fin a) (v : MatrixLinearNs92 X N h p p' l (k + 1) x) : ∃ w, CoreArithmeticNs1540 l (polynomial_rings_exists_lem_10 p p' w) ∧ AbelianHeightsNs314 (absDef_436 2 X) 1 (polynomial_rings_exists_lem_10 p p' w) ∧
    ∀ r : Fin a → ℝ, (∀ j : Fin a, k.1 + 1 ≤ j → r j = 0) → ∀ y', IsCoreArithmeticEqPred1610 N r x y' → MatrixLinearNs2128 D.L y' (h k + w) := by
  obtain ⟨hx, ⟨ℓ, -, z, u⟩, v⟩ := v
  obtain ⟨w₁, w₂, a1, a2, H⟩ := s.hg k x hx
  have mvpoly_poly_ideal_mem_lem_34 : CoreArithmeticNs1540 l (polynomial_rings_exists_lem_10 p p' (w₁ + w₂)) := by
    rw [polynomial_rings_exists_lem_10, matrix_linear_eq_lem_7480, mul_add, add_mul]; exact (s.mvpoly_poly_ideal_mem_lem_34 a1 one_pos).add (s.mvpoly_poly_ideal_mem_lem_34 a2 two_pos)
  rw [add_assoc] at H
  generalize w₁ + w₂ = w at mvpoly_poly_ideal_mem_lem_34 H
  have P := fun (r : Fin a → ℝ) (c : ∀ j : Fin a, k.1 + 1 ≤ j → r j = 0) y' (t : IsCoreArithmeticEqPred1610 N r x y') =>
    H _ y' (s.abs_exists_lem_394 c) t
  have P0 := P 0 (fun _ _ => rfl) x (absDef_12 hx)
  have e : p *ᵥ p' *ᵥ (h k + w) = h k + w := by rw [mulVec_mulVec, s.e, one_mulVec]
  have n := s.sl.1
  have B := s.sz.1.matrix_linear_eq_lem_120 n (card_eq_lem_12 (k := 14) (v := p' *ᵥ (h k + w)) s.b n (k.1 + 1 ≤ ·) (fun m c => let ⟨w', a, b, c⟩ := v m c
    ⟨_, a, b, s.polynomialRingsDef_124 hx (c 0 (fun _ _ => rfl) x (absDef_12 hx)) P0 a mvpoly_poly_ideal_mem_lem_34⟩) fun i c => abs_le_of_sq_le_sq (by
      have := s.low hx u (p' *ᵥ (h k + w)) i
      rw [E, sum_eq_zero fun m _ => by rcases lt_or_ge m.1 (k + 1) with d | d <;> simp [z m, c m, d], Real.exp_zero, one_pow, one_mul, matrix_linear_eq_lem_11738, e] at this
      exact this.trans ((mul_le_mul_of_nonneg_left (s.coeff_sum_mem_lem_80 P0 mvpoly_poly_ideal_mem_lem_34) (by positivity)).trans_eq (by ring))) (by positivity))
  rw [e] at B
  refine ⟨w, mvpoly_poly_ideal_mem_lem_34, (s.core_arithmetic_eq_lem_42 (k := 1 + (2 * D.n + 14) + 1 + 1) fun i => ?_).up (core_arithmetic_eq_lem_192 s.b ?_), P⟩
  · rw [show w i = (h k + w) i - h k i by simp]
    exact (abs_sub _ _).trans (abs_le_lem_986 s.b (B i) ((wittSubspaceDef_30 (s.sz.2.2.2 k) i).trans (card_abs_prod_le_lem s.b (by omega))))
  · have : 65536 ≤ X := s.b
    nlinarith
theorem matrix_linear_le_lem_32 (k : Fin a) (v : MatrixLinearNs92 X N h p p' l (k + 1) x) {t : ℝ} (t0 : 0 ≤ t)
    (tr : IsCoreArithmeticEqPred1610 N (t • complex_analytic_eq_lem_4 k) x y) : MatrixLinearNs92 (absDef_436 6 X) N h p p' l k y := by
  have W : ∀ m : Fin a, k.1 ≤ m → ∃ w, CoreArithmeticNs1540 l (polynomial_rings_exists_lem_10 p p' w) ∧ AbelianHeightsNs314 (absDef_436 6 X) 1 (polynomial_rings_exists_lem_10 p p' w) ∧ _ := fun m c =>
    (eq_or_lt_of_le c).elim (fun e => Fin.ext e ▸ (s.core_arithmetic_eq_zero_lem_304 k v).imp fun _ => .imp_right (.imp_left fun b => b.up (by
      rw [pow_one, witt_subspace_eq_lem_1726 4 2]; exact_mod_cast core_arithmetic_le_lem_5336 4 _)))
    fun e => (v.2.2 m e).imp fun _ => .imp_right (.imp_left fun b => b.up (by rw [pow_one]; exact_mod_cast core_arithmetic_le_lem_5336 6 _))
  obtain ⟨hx, ⟨ℓ, convexMeasureDef_642, z, u⟩, -⟩ := v
  obtain ⟨c, c0, u'⟩ := s.core_arithmetic_exists_lem_302 k hx z u t0 tr
  refine ⟨tr.1, ⟨_, add_nonpos convexMeasureDef_642 (Pi.single_nonpos.2 c0), fun m e => ?_, u'⟩, fun m c => (W m c).imp fun w => .imp_right (.imp_right
    fun P r abelianHeightsDef_526 y' t' => P (r + t • complex_analytic_eq_lem_4 k) (fun j e => ?_) y' (((s.fl x hx _).2 y tr _ _).1 t'))⟩
  · rw [Pi.add_apply, z m (by omega), Pi.single_eq_of_ne (by omega), add_zero]
  · simp [abelianHeightsDef_526 j (by omega), complex_analytic_eq_lem_4, show ¬ j ≤ k by omega]
theorem fin (v : MatrixLinearNs92 X N h p p' l 0 y) {Y : ℕ} (c : absDef_436 2 X ≤ Y) : ∃ χ, MatrixLinearNs2372.ConvexMeasureNs1494 (1 / Y) (q p y) χ := by
  obtain ⟨hy, ⟨ℓ, convexMeasureDef_642, -, u⟩, v⟩ := v
  have n := s.sl.1
  have b : 65536 ≤ X := s.b
  have c' : ∀ k ≤ 9 * X ^ 2, (X : ℝ) ^ k ≤ Y := fun k e => (core_arithmetic_eq_lem_192 s.b e).trans (Nat.cast_le.2 c)
  have sumDef_200 : (0 : ℝ) < Y := (pow_pos (two_pos.trans_le (CoreArithmeticNs634.IsCoreArithmeticEqPred2 s.b)) 0).trans_le (c' 0 (Nat.zero_le _))
  have c0 : ∀ i, 0 < E l ℓ i ^ 2 := fun i => pow_pos (Real.exp_pos _) 2
  refine ⟨_, (matrix_linear_eq_lem_1060 hy).1, c0, fun i j => ?_, fun m => ?_⟩ <;> rw [one_div, inv_mul_le_iff₀ sumDef_200]
  · refine (IsTensorLiouvilleLtPred s.b n c0 (fun i j e => pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (sum_le_sum fun m _ =>
      mul_le_mul_of_nonpos_left (Int.cast_le.2 (e m)) (convexMeasureDef_642 m))) 2) (fun m => ?_) (fun i j e => abs_le_lem_2302 (matrix_linear_eq_lem_1060 hy) (u i)
        ((u j).trans_eq (by rw [E, E, e]))) i j).trans (mul_le_mul_of_nonneg_right (c' _ (by nlinarith)) (c0 i).le)
    obtain ⟨w, a, b, c⟩ := v m (Nat.zero_le _)
    exact ⟨_, a, b, s.absSumDef_22 m ▸ s.sym hy (c 0 (fun _ _ => rfl) y (absDef_12 hy))⟩
  · refine (sum_le_card_nsmul _ _ _ fun i _ => s.low hy u m i).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (c' 14 (by nlinarith))) ((matrix_linear_eq_lem_1060 hy).dotProduct_mulVec_nonneg m)
    rw [pow_succ' _ 13]; gcongr
theorem all (hx : x ∈ D.X) (b : AbelianHeightsNs314 X 1 (q p x)) {T : ℕ → ℝ} (matrix_linear_eq_lem_6810 : Antitone T) (z : ∀ k, a ≤ k → T k = 0)
    (j : ℕ) : ∀ k, k + j = a → ∀ y, IsCoreArithmeticEqPred1610 N (fun i => T (max i k)) x y → MatrixLinearNs92 (absDef_436 (6 * j) X) N h p p' l k y := by
  have MatrixLinearNs2180 : ∀ k, 0 ≤ T k := fun k => (z _ (le_max_left a k)).symm.trans_le (matrix_linear_eq_lem_6810 (le_max_right a k))
  induction j with
  | zero =>
    rintro k rfl y t
    rw [show (fun i : Fin (k + 0) => T (max i k)) = 0 from funext fun i => z _ (le_max_right _ _)] at t
    obtain rfl : y = x := (((core_arithmetic_mem_lem_478 D).2.2 x hx).2.2.2 _ x (absDef_32 (N := N) ▸ ⟨by simp, by simp⟩) (absDef_12 hx)).1 y t
    exact ⟨hx, ⟨0, le_rfl, fun _ _ => rfl, fun i => by simpa [E, absDef_436] using (le_abs_self _).trans (b i i)⟩, fun m c => by omega⟩
  | succ j ih =>
    intro k e y t
    obtain ⟨y₁, t₁⟩ := (s.fl x hx fun i => T (max i (k + 1))).1 fun i => MatrixLinearNs2180 _
    rw [mul_add, add_comm, witt_subspace_eq_lem_1726]
    refine (s.up (core_arithmetic_le_lem_5336 _ X)).matrix_linear_le_lem_32 ⟨k, by omega⟩ (ih (k + 1) (by omega) _ t₁) (sub_nonneg.2 (matrix_linear_eq_lem_6810 k.le_succ)) (((s.fl x hx _).2 _ t₁ _ _).2 ?_)
    convert t using 1
    ext i
    rcases le_or_gt i.1 k with c | c
    · simp [complex_analytic_eq_lem_4, Fin.le_def, c, max_eq_right (c.trans k.le_succ)]
    · simp [complex_analytic_eq_lem_4, Fin.le_def, c, c.le]
end ComplexAnalyticNs18


end PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs634
