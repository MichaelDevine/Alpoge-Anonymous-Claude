import Proofs.ComplexAnalytic.PolynomialRingsNs120ContInjCard
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.ComplexAnalytic.PolynomialRingsNs1260MatrixEq36
import Proofs.CoreArithmetic.MatrixLinearNs1428DerivEq454

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs1252
open PureShimura PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260 Matrix Complex Filter Topology Metric Asymptotics
open PureShimuraBounds.K (Sc CoreArithmeticNs1070 absDef witt_subspace_le_lem_560 polynomial_rings_le_of_abs_lem_2 polynomial_rings_le_lem_248)
open PureShimura.L (artinGaloisDef_1108 MatrixLinearNs2814)
open PureShimura.N (MatrixLinearNs34)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4 IsDiffOnDiffNormLePred8)
variable {n : ℕ}

theorem matrix_linear_exists_lem_22 {γ : CoreArithmeticNs1920 n ℤ} (h : MatrixLinearNs774 3 γ 1) (k : ℕ) : ∃ W : CoreArithmeticNs1920 n ℤ, W.det ≠ 0 ∧ γ ^ 3 ^ k - 1 = (3 : ℤ) ^ k • (W * (γ - 1)) := by
  choose A hA using h
  have e : γ - 1 = (3 : ℤ) • Matrix.of A := Matrix.ext hA
  induction k with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨W, w, f⟩ := ih
    obtain ⟨c, hc⟩ : ∃ c, c = (3 : ℤ) ^ k • (W * Matrix.of A) := ⟨_, rfl⟩
    have f' : γ ^ 3 ^ k = 1 + (3 : ℤ) • c := by rw [← sub_eq_iff_eq_add', f, e, hc, mul_smul_comm, smul_comm]
    refine ⟨(1 + (3 : ℤ) • (c + c * c)) * W, ?_, ?_⟩
    · rw [det_mul, det_one_add_smul]
      exact mul_ne_zero (by omega) w
    · rw [pow_succ 3 k, pow_mul, pow_succ' (3 : ℤ) k, mul_smul, mul_assoc, ← mul_smul_comm ((3 : ℤ) ^ k), ← f, f']
      simp only [pow_succ, pow_zero, one_mul, add_sub_cancel_left, add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, mul_one,
        mul_assoc]
      module
theorem matrix_linear_eq_lem_3186 {γ M : CoreArithmeticNs1920 n ℤ} (h : MatrixLinearNs774 3 γ 1) {k : ℕ} (e : (γ ^ 3 ^ k - 1) * M = 0) : (γ - 1) * M = 0 := by
  obtain ⟨W, w, f⟩ := matrix_linear_exists_lem_22 h k
  rw [f, smul_mul_assoc, mul_assoc] at e
  have := congrArg (W.adjugate * ·) ((smul_eq_zero.1 e).resolve_left (by positivity))
  beta_reduce at this
  rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, mul_zero] at this
  exact (smul_eq_zero.1 this).resolve_left w
def TensorLiouvilleNs94 (f : ℕ → CoreArithmeticNs1920 n ℤ) : Prop := ∀ i j, (fun k => (f k i j : ℝ)) =O[atTop] fun k => (9 : ℝ) ^ k
theorem TensorLiouvilleNs94.core_arithmetic_prop_lem_12 {f g : ℕ → CoreArithmeticNs1920 n ℤ} (h : TensorLiouvilleNs94 f) (h' : TensorLiouvilleNs94 g) : TensorLiouvilleNs94 fun k => f k - g k := fun i j =>
  ((h i j).sub (h' i j)).congr_left fun _ => (Int.cast_sub _ _).symm
theorem convexMeasureDef_696 {P : CoreArithmeticNs1920 n ℤ → Prop} (q : ∀ a, P a → MatrixLinearNs774 3 a 1 ∧ TensorLiouvilleNs94 fun k => a ^ 3 ^ k) (o : P 1) (m : ∀ {a b}, P a → P b → P (a * b))
    {a b c : CoreArithmeticNs1920 n ℤ} (ha : P a) (hb : P b) (hc : P c) (matrixLinearDef_184 : Commute a b) (ac : Commute a c) (complexAnalyticDef_134 : Commute b c) :
    (c - 1) * ((b - 1) * (a - 1)) = 0 := by
  have h := (((q _ (m (m ha hb) hc)).2.core_arithmetic_prop_lem_12 (q _ (m ha hb)).2).core_arithmetic_prop_lem_12 ((q _ (m ha hc)).2.core_arithmetic_prop_lem_12 (q _ ha).2)).core_arithmetic_prop_lem_12
    (((q _ (m hb hc)).2.core_arithmetic_prop_lem_12 (q _ hb).2).core_arithmetic_prop_lem_12 ((q _ hc).2.core_arithmetic_prop_lem_12 (q _ o).2))
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => ((h i j).trans_isLittleO
    (isLittleO_pow_pow_of_lt_left (r₂ := 27) (by norm_num) (by norm_num))).bound one_half_pos).exists
  have e0 : (a * b * c) ^ 3 ^ k - (a * b) ^ 3 ^ k - ((a * c) ^ 3 ^ k - a ^ 3 ^ k) - ((b * c) ^ 3 ^ k - b ^ 3 ^ k - (c ^ 3 ^ k - 1 ^ 3 ^ k)) =
      (a ^ 3 ^ k - 1) * ((b ^ 3 ^ k - 1) * (c ^ 3 ^ k - 1)) := by
    rw [(ac.mul_left complexAnalyticDef_134).mul_pow, matrixLinearDef_184.mul_pow, ac.mul_pow, complexAnalyticDef_134.mul_pow, one_pow]
    simp only [mul_sub, sub_mul, one_mul, mul_one, mul_assoc]
    abel
  obtain ⟨E, e1⟩ : ∃ E, (a ^ 3 ^ k - 1) * ((b ^ 3 ^ k - 1) * (c ^ 3 ^ k - 1)) = (27 : ℤ) ^ k • E := by
    obtain ⟨_, -, f1⟩ := matrix_linear_exists_lem_22 (q _ ha).1 k
    obtain ⟨_, -, f2⟩ := matrix_linear_exists_lem_22 (q _ hb).1 k
    obtain ⟨_, -, linear_recurrence_eq_lem_228⟩ := matrix_linear_exists_lem_22 (q _ hc).1 k
    rw [f1, f2, linear_recurrence_eq_lem_228, smul_mul_smul_comm, smul_mul_smul_comm, ← mul_pow, ← mul_pow]
    exact ⟨_, rfl⟩
  obtain rfl : E = 0 := Matrix.ext fun i j => by_contra fun z => by
    have l := hk i j
    have p : (0 : ℝ) < 27 ^ k := by positivity
    have u : (1 : ℝ) ≤ |(E i j : ℝ)| := by exact_mod_cast Int.one_le_abs z
    beta_reduce at l
    rw [e0, e1, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, norm_mul, Real.norm_of_nonneg p.le,
      Real.norm_eq_abs] at l
    nlinarith
  have cm : ∀ {x y : CoreArithmeticNs1920 n ℤ}, Commute x y → Commute (x - 1) (y ^ 3 ^ k - 1) := fun h =>
    ((h.pow_right _).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  have e2 := matrix_linear_eq_lem_3186 (q _ ha).1 (e1.trans (smul_zero _))
  rw [(cm matrixLinearDef_184).left_comm] at e2
  have matrix_linear_eq_lem_9940 := matrix_linear_eq_lem_3186 (q _ hb).1 e2
  rw [(cm ac).eq, (cm complexAnalyticDef_134).left_comm] at matrix_linear_eq_lem_9940
  exact matrix_linear_eq_lem_3186 (q _ hc).1 matrix_linear_eq_lem_9940

theorem matrixLinearDef_900 {L : MatrixMatrixSumStruct n} {y : IsPolynomialRingsEqPred490 n ℝ} (h : y ∈ matrix_linear_nonempty_lem_12 L) {U : CoreArithmeticNs1920 n ℚ} (a : MatrixLinearNs2814 L (1 + U)) (z : U * (U * U) = 0) :
    ∃ N, U - (2 : ℚ)⁻¹ • (U * U) = ad L ℚ N := PureShimura.L.matrix_linear_exists_of_matrix_lem_38 h fun x => by
  have st : ∀ s t : ℚ, MatrixLinearNs2814 L (1 + s • U + t • (U * U)) → MatrixLinearNs2814 L (1 + (s + 1) • U + (t + s) • (U * U)) := fun s t b => by
    convert a.mul b using 1
    simp only [mul_add, add_mul, mul_smul_comm, one_mul, mul_one, z]
    module
  have h1 : MatrixLinearNs2814 L (1 + (1 : ℚ) • U + (0 : ℚ) • (U * U)) := by rwa [one_smul, zero_smul, add_zero]
  have e1 := h1 x
  have e2 := st _ _ h1 x
  have matrix_linear_eq_lem_9940 := st _ _ (st _ _ h1) x
  have matrix_linear_eq_lem_662 := st _ _ (st _ _ (st _ _ h1)) x
  generalize U * U = W at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 ⊢
  simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, PureShimura.L.matrix_linear_eq_lem_7480, PureShimura.L.matrix_linear_eq_lem_7996, PureShimura.L.matrix_linear_eq_zero_lem_1314, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 ⊢
  linear_combination (norm := module) (-4 : ℚ) • e1 + (3 : ℚ) • e2 - (4 / 3 : ℚ) • matrix_linear_eq_lem_9940 + (1 / 4 : ℚ) • matrix_linear_eq_lem_662

variable {D : PolynomialRingsNs280}
theorem matrix_linear_eq_zero_lem_1486 (linear_recurrence_eq_lem_320 : IsDiffOnDiffNormLePred8) {β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ} (m : Set.MapsTo β MatrixLinearNs4 D.X) (a : DifferentiableOn ℂ (fun u => D.co D.y₀ (β u)) MatrixLinearNs4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ MatrixLinearNs4, ‖β u + D.y₀‖ ≤ C * MatrixLinearNs2372.MatrixLinearNs1428.ackermannBound u := by
  obtain ⟨b, hb⟩ : ∃ b : ℂ → IsPolynomialRingsEqPred490 D.n ℝ, ∀ u, b u = fun i => (D.co D.y₀ (β u) i).re := ⟨_, fun _ => rfl⟩
  have h : ∀ u ∈ MatrixLinearNs4, b u ∈ L.matrixLinearDef_486 D.L D.y₀ ∧ (1 - ad D.L ℝ (b u)) *ᵥ (β u + D.y₀) = (2 : ℝ) • D.y₀ := fun u hu => by
    obtain ⟨c, hc, e⟩ := (L.closed_eq_lem_2 D.mem).1.subset (m hu)
    have : b u = c := by rw [hb, ← e, L.matrix_linear_eq_lem_3852 D.mem hc]; exact L.matrix_linear_mem_lem_1394 _ _
    rw [this, mulVec_add, (L.cont_iff_lem hc).1 e.symm, ← add_mulVec, add_add_sub_cancel, add_mulVec, one_mulVec, two_smul]
    exact ⟨hc, rfl⟩
  obtain ⟨s, s0, hs⟩ := ComplexAnalyticNs6.MatrixLinearNs984.norm_le_lem_262 (h I (by simp : 0 < I.im)).1.2
  refine ⟨2 * (D.n * ‖L.matrixMatrixDef_250 D.L D.y₀ *ᵥ D.y₀‖) / s, by positivity, fun u hu => ?_⟩
  have u0 : 0 < u.im := hu
  have linear_recurrence_eq_lem_476 : 0 < MatrixLinearNs2372.MatrixLinearNs1428.ackermannBound u := div_pos (pow_pos (norm_pos_iff.2 fun e => by
    have := congrArg im e
    rw [add_im, I_im, zero_im] at this
    linarith) 2) u0
  have e := (h u hu).2
  generalize β u + D.y₀ = v at e ⊢
  by_cases z : v = 0
  · rw [z, norm_zero]; positivity
  have im : ∀ w, (I * (((v ⬝ᵥ L.matrixMatrixDef_250 D.L D.y₀ *ᵥ v : ℝ) : ℂ) + ∑ i, (((v ᵥ* (L.matrixMatrixDef_250 D.L D.y₀ * ad D.L ℝ v)) i : ℝ) : ℂ) * D.co D.y₀ (β w) i)).im =
      v ⬝ᵥ (L.matrixMatrixDef_250 D.L D.y₀ * (1 - ad D.L ℝ (b w))) *ᵥ v := fun w => by
    rw [mul_sub, mul_one, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, L.matrix_eq_lem_1910, mulVec_neg, dotProduct_neg, sub_neg_eq_add,
      mulVec_mulVec, dotProduct_mulVec v (_ * _), hb, I_mul_im, add_re, ofReal_re, re_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => re_ofReal_mul _ _)
  have k := (linear_recurrence_eq_lem_320 _ (((DifferentiableOn.fun_sum fun i _ => (differentiableOn_pi.1 a i).const_mul _).const_add _).const_mul I)
    (fun w hw => ((h w hw).1.2.dotProduct_mulVec_pos z).trans_eq (im w).symm) u hu).1
  rw [im, im, div_le_iff₀ linear_recurrence_eq_lem_476, ← mulVec_mulVec v _ (1 - ad D.L ℝ (b u)), e, mulVec_smul, dotProduct_smul, smul_eq_mul] at k
  have d := (le_abs_self _).trans (norm_le_lem_688 (norm_le_pi_norm v) (norm_le_pi_norm (L.matrixMatrixDef_250 D.L D.y₀ *ᵥ D.y₀)))
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 z)
  nlinarith [(hs v).trans k, mul_le_mul_of_nonneg_right d linear_recurrence_eq_lem_476.le]

section
variable {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {s : Sc} {i j : ℕ} {x x' : K} {P P' : CoreArithmeticNs1920 n K}
def ComplexAnalyticNs18 (s : Sc) (j : ℕ) (x : K) : Prop := |x| ≤ (s.convex_measure_le_lem_54 j : K)
def MatrixLinearNs540 (s : Sc) (j : ℕ) (P : CoreArithmeticNs1920 n K) : Prop := ∀ p q, ComplexAnalyticNs18 s j (P p q)
theorem ComplexAnalyticNs18.convexMeasureDef_16 (m : ℕ) [CoreArithmeticNs1070 s m i] (h : |x| ≤ m) (l : i ≤ j := by first | decide | omega) : ComplexAnalyticNs18 s j x := h.trans (Nat.cast_le.2 (absDef s m j l))
theorem ComplexAnalyticNs18.up (h : ComplexAnalyticNs18 s i x) (l : i ≤ j := by omega) : ComplexAnalyticNs18 s j x := .convexMeasureDef_16 (s.convex_measure_le_lem_54 i) h l
theorem MatrixLinearNs540.up (h : MatrixLinearNs540 s i P) (l : i ≤ j := by omega) : MatrixLinearNs540 s j P := fun p q => (h p q).up l
theorem ComplexAnalyticNs18.mul (h : ComplexAnalyticNs18 s j x) (h' : ComplexAnalyticNs18 s j x') : ComplexAnalyticNs18 s (j + 1) (x * x') := .convexMeasureDef_16 (s.convex_measure_le_lem_54 j * s.convex_measure_le_lem_54 j) (by
  rw [abs_mul, Nat.cast_mul]; exact mul_le_mul h h' (abs_nonneg _) (Nat.cast_nonneg _))
theorem ComplexAnalyticNs18.add (h : ComplexAnalyticNs18 s j x) (h' : ComplexAnalyticNs18 s j x') : ComplexAnalyticNs18 s (j + 1) (x + x') := .convexMeasureDef_16 (s.convex_measure_le_lem_54 j + s.convex_measure_le_lem_54 j) (by
  rw [Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add h h'))
theorem ComplexAnalyticNs18.mvpoly_poly_eq_lem_14 (h : ComplexAnalyticNs18 s j x) : ComplexAnalyticNs18 s j (-x) := (abs_neg x).trans_le h
theorem ComplexAnalyticNs18.core_arithmetic_prop_lem_12 (h : ComplexAnalyticNs18 s j x) (h' : ComplexAnalyticNs18 s j x') : ComplexAnalyticNs18 s (j + 1) (x - x') := sub_eq_add_neg x x' ▸ h.add h'.mvpoly_poly_eq_lem_14
theorem ComplexAnalyticNs18.matrix_det_eq_lem_2 {z : ℤ} (h : ComplexAnalyticNs18 s j z) : ComplexAnalyticNs18 s j (z : K) := by unfold ComplexAnalyticNs18 at *; exact_mod_cast h
theorem MatrixLinearNs540.mvpoly_poly_eq_lem : MatrixLinearNs540 s j (1 : CoreArithmeticNs1920 n K) := fun p q => .convexMeasureDef_16 1 (by rw [one_apply]; split_ifs <;> simp)
theorem ComplexAnalyticNs18.core_arithmetic_eq_zero_lem_8 {R : ℕ} {b : ContainsSpecialLinear R} (h : ComplexAnalyticNs18 (witt_subspace_le_lem_560 b) j x) (l : j ≤ 9999 := by omega) : |x| ≤ A 1 R := le_trans h (Nat.cast_le.2 (polynomial_rings_le_lem_248 b j l))
variable [CoreArithmeticNs1070 s n 0]
theorem ComplexAnalyticNs18.core_arithmetic_prop_lem_8 {f : Fin n → K} (h : ∀ k, ComplexAnalyticNs18 s j (f k)) : ComplexAnalyticNs18 s (j + 1) (∑ k, f k) := .convexMeasureDef_16 (n * s.convex_measure_le_lem_54 j)
  ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h k).trans_eq (by simp)))
theorem ComplexAnalyticNs18.sum_eq_lem_42 {u v : Fin n → K} (h : ∀ k, ComplexAnalyticNs18 s j (u k)) (h' : ∀ k, ComplexAnalyticNs18 s j (v k)) : ComplexAnalyticNs18 s (j + 2) (u ⬝ᵥ v) := .core_arithmetic_prop_lem_8 fun k => (h k).mul (h' k)
theorem MatrixLinearNs540.mul (h : MatrixLinearNs540 s j P) (h' : MatrixLinearNs540 s j P') : MatrixLinearNs540 s (j + 2) (P * P') := fun p q => ComplexAnalyticNs18.sum_eq_lem_42 (h p) fun k => h' k q
theorem MatrixLinearNs540.det (h : MatrixLinearNs540 s j P) : ComplexAnalyticNs18 s (j + 2) P.det := .convexMeasureDef_16 (n.factorial * s.convex_measure_le_lem_54 j ^ n)
  ((Matrix.det_le (abv := AbsoluteValue.abs) h).trans_eq (by simp))
theorem MatrixLinearNs540.matrix_linear_eventually_lem_2 (h : MatrixLinearNs540 s j P) : MatrixLinearNs540 s (j + 2) P.adjugate := fun p q => adjugate_apply P p q ▸ MatrixLinearNs540.det fun k l => by
  rw [updateRow_apply]
  split_ifs
  exacts [.convexMeasureDef_16 1 (by rw [Pi.single_apply]; split_ifs <;> simp), h k l]
end
theorem matrix_linear_le_lem_1822 {P : CoreArithmeticNs1920 n ℝ} (h : P.PosDef) (x : IsPolynomialRingsEqPred490 n ℝ) (i : Fin n) : x i ^ 2 ≤ P⁻¹ i i * (x ⬝ᵥ P *ᵥ x) := by
  have e : P *ᵥ P⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (P⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ P *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Pᵀ = P from h.1, e, single_one_dotProduct]
  rw [show P⁻¹ i i = (P⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize P⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ P *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    linarith
  rw [discrim] at this
  linarith
theorem det_le_lem_16 : (matrix_linear_mem_lem_2370 D.L ℤ).det ≠ 0 := Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.det_ne_zero_lem_14 (R := ℝ) D.mem))
section
variable {s : Sc} [CoreArithmeticNs1070 s D.n 0] (hc : ∀ i, MatrixLinearNs540 s 0 (D.L.c i)) {y y' : IsPolynomialRingsEqPred490 D.n ℝ}
include hc
theorem matrix_le_lem_204 : MatrixLinearNs540 s 3 (matrix_linear_mem_lem_2370 D.L ℤ) := fun p q => ComplexAnalyticNs18.core_arithmetic_prop_lem_8 fun k => (hc p).mul (hc q) k k
theorem matrix_linear_mem_of_norm_lem_8 (m : y ∈ matrix_linear_nonempty_lem_12 D.L) (q : ‖y‖ ≤ s.convex_measure_le_lem_54 0) : MatrixLinearNs540 s 8 (D.exp_norm_exists_lem_6 y) ∧ MatrixLinearNs540 s 8 (D.exp_norm_exists_lem_6 y)⁻¹ := by
  have tensorKronecker : MatrixLinearNs540 s 3 (matrix_linear_mem_lem_2370 D.L ℝ) := fun p q => (matrix_le_lem_204 hc p q).matrix_det_eq_lem_2
  have d : ComplexAnalyticNs18 s 5 (matrix_linear_mem_lem_2370 D.L ℝ).det⁻¹ := .convexMeasureDef_16 1 (by
    rw [abs_inv, Nat.cast_one, ← show ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℝ) = (matrix_linear_mem_lem_2370 D.L ℝ).det from Int.cast_det _]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs det_le_lem_16))
  have matrix_linear_eq_lem_7212 : MatrixLinearNs540 s 6 (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹ := fun p q => by rw [Matrix.inv_def, Ring.inverse_eq_inv]; exact d.mul (tensorKronecker.matrix_linear_eventually_lem_2 p q)
  have a : MatrixLinearNs540 s 2 (ad D.L ℝ y) := fun p r => by
    rw [ad, Matrix.sum_apply]; exact ComplexAnalyticNs18.core_arithmetic_prop_lem_8 fun k => ComplexAnalyticNs18.mul ((norm_le_pi_norm y k).trans q) (hc k p r).matrix_det_eq_lem_2
  have t : MatrixLinearNs540 s 6 (L.matrixDef_210 D.L y) := fun p q => by
    rw [L.matrixDef_210, sq]; exact (MatrixLinearNs540.mvpoly_poly_eq_lem p q).add ((ComplexAnalyticNs18.convexMeasureDef_16 (x := (2 : ℝ)) 2 (by norm_num)).mul (a.mul a p q))
  have e : (D.exp_norm_exists_lem_6 y)⁻¹ = -(L.matrixDef_210 D.L y * (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹) := inv_eq_right_inv (by
    change -(matrix_linear_mem_lem_2370 D.L ℝ * L.matrixDef_210 D.L y) * _ = 1
    rw [neg_mul_neg, mul_assoc, ← mul_assoc (L.matrixDef_210 D.L y), L.matrix_linear_eq_lem_4560 m.1, one_mul, mul_nonsing_inv _ (L.det_ne_zero_lem_14 D.mem).isUnit])
  exact ⟨fun p q => (tensorKronecker.up.mul t p q).mvpoly_poly_eq_lem_14, e ▸ fun p q => (t.mul matrix_linear_eq_lem_7212 p q).mvpoly_poly_eq_lem_14⟩
theorem matrix_linear_le_lem_4 (m : y ∈ D.X) (m' : y' ∈ D.X) (q : ‖y‖ ≤ s.convex_measure_le_lem_54 0) {κ : ℝ} (k : 1 ≤ κ) (e : H.Eqv D κ y y') : ‖y'‖ ≤ s.convex_measure_le_lem_54 12 * κ ∧
    ∀ a, MatrixLinearNs34 D a → a *ᵥ y = y' → ∀ p r, |a p r| ≤ s.convex_measure_le_lem_54 12 * κ ∧ |a⁻¹ p r| ≤ s.convex_measure_le_lem_54 12 * κ := by
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := matrix_linear_mem_of_norm_lem_8 hc (L.matrix_linear_mem_lem_2604 m) q
  have convexMeasureDef_642 : (0 : ℝ) ≤ s.convex_measure_le_lem_54 12 := Nat.cast_nonneg _
  have lo : ∀ x w, x ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ x ≤ κ * w → ComplexAnalyticNs18 s 12 w → ∀ i, |x i| ≤ s.convex_measure_le_lem_54 12 * κ := fun x w h b i =>
    abs_le_of_sq_le_sq ((matrix_linear_le_lem_1822 (matrix_eq_lem_36 m) x i).trans ((mul_le_mul ((le_abs_self _).trans ((core_arithmetic_eq_lem_9840 i i).up (j := 12))) (h.trans (mul_le_mul
      (le_self_pow₀ k two_ne_zero) ((le_abs_self _).trans b) (nonneg_of_mul_nonneg_right ((complex_analytic_le_lem_20 m x).trans h) (by linarith))
        (by positivity))) (complex_analytic_le_lem_20 m x) convexMeasureDef_642).trans_eq (by ring))) (by positivity)
  have qq : ∀ y ∈ D.X, y ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ y = D.y₀ ⬝ᵥ D.exp_norm_exists_lem_6 D.y₀ *ᵥ D.y₀ := fun y m => by
    obtain ⟨b, hb, rfl⟩ := mvpoly_poly_eq_lem_4 m
    rw [submodule_eq_of_matrix_lem_4 hb.1, (convex_measure_mem_lem_4 hb.1 _).1]
  have hy : ∀ k, ComplexAnalyticNs18 s 0 (y k) := fun k => (norm_le_pi_norm y k).trans q
  have complexAnalyticDef_42 : ∀ r, ComplexAnalyticNs18 s 12 (Pi.single r 1 ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ Pi.single r 1) := fun r => by
    rw [mulVec_single_one, single_one_dotProduct]; exact (mvpolyPolyDef_950 r r).up
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 (lo y' _ (e y').2 ?_), fun a h f p r => ⟨?_, ?_⟩⟩
  · rw [qq y' m', ← qq y m]
    exact ComplexAnalyticNs18.sum_eq_lem_42 (fun k => (hy k).up) fun k => ComplexAnalyticNs18.sum_eq_lem_42 (mvpolyPolyDef_950 k) fun k => (hy k).up
  · have := lo (a *ᵥ Pi.single r 1) _ (e _).2 (by rw [← f, submodule_eq_of_matrix_lem_4 h, (convex_measure_mem_lem_4 h _).1]; exact complexAnalyticDef_42 r) p
    rwa [mulVec_single_one] at this
  · have := lo (a⁻¹ *ᵥ Pi.single r 1) _ (by rw [← submodule_eq_of_matrix_lem_4 h, f]; exact (e _).1) (complexAnalyticDef_42 r) p
    rwa [mulVec_single_one] at this
end

variable {M R a : ℕ} {y : V a → IsPolynomialRingsEqPred490 D.n ℝ} {T : Fin a → matrixLinearDef_768 D.n} {z : V a}
theorem convexMeasureDef_860 (g : CoreArithmeticNs1034 D R) (p : ConvexMeasureNs2114 M y T) {t : ℝ} (hz : z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a) (l : 4 * ‖z‖ ^ 2 ≤ t) :
    H.Eqv D ((8 * (t + 1)) ^ R) (y fun _ => t * I) (y z) := by
  have t0 : 0 ≤ t := le_trans (by positivity) l
  have t1 : 0 < t + 7 / 8 := by positivity
  have mt : Set.MapsTo (fun u : ℂ => (fun _ => t * I : V a) + u • (z - fun _ => t * I)) (ball 0 ((t + 1) / (t + 7 / 8))) (IsPolynomialRingsExistsPred124 1 a) :=
    fun u hu j => by
      have h1 : ‖z j - t * I‖ ≤ t + 7 / 8 := abs_le_of_sq_le_sq' (by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z j) 2
        have h2 := hz j
        rw [Complex.sq_norm, normSq_apply] at this ⊢
        simp only [sub_re, sub_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im, neg_zero, sub_zero]
        nlinarith) t1.le |>.2
      have h2 := (abs_le.1 ((abs_im_le_norm (u * (z j - t * I))).trans ((norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg u))))).1
      rw [mem_ball_zero_iff, lt_div_iff₀ t1] at hu
      change -1 < ((t : ℂ) * I + u * (z j - t * I)).im
      rw [add_im, mul_I_im, ofReal_re]
      linarith
  have := g.matrix_linear_eq_lem_7046 _ 0 _ (p.2.1.comp mt) (p.2.2.1.comp (fun u _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)) mt) 1 (by
    rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ t1]; linarith)
  simp only [Function.comp_apply, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, norm_one] at this
  rwa [div_sub_one t1.ne', div_div_div_cancel_right₀ t1.ne', show (t + 1) / (t + 1 - (t + 7 / 8)) = 8 * (t + 1) by ring] at this
theorem ArtinGaloisStruct2 : IsPolynomialRingsExistsPred124 (3 / 4) a ⊆ IsPolynomialRingsExistsPred124 1 a := fun _ h j => lt_trans (by norm_num) (h j)
theorem matrixLinearDef_10 : (0 : V a) ∈ IsPolynomialRingsExistsPred124 (3 / 4) a := fun _ => (by norm_num : -(3 / 4 : ℝ) < 0)
theorem norm_eq_lem_438 (g : CoreArithmeticNs1034 D R) (p : ConvexMeasureNs2114 M y T) (hz : z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a) : H.Eqv D (32 ^ (2 * R) * (1 + ‖z‖) ^ (4 * R)) (y 0) (y z) := by
  have := norm_nonneg z
  refine matrix_linear_eq_lem_4676 (p.2.1 (ArtinGaloisStruct2 matrixLinearDef_10)) (p.2.1 (ArtinGaloisStruct2 hz)) ?_ (complex_analytic_eq_lem_154 (by positivity) (by positivity)
    (matrix_linear_le_lem_556 (convexMeasureDef_860 g p matrixLinearDef_10 (by rw [norm_zero]; nlinarith))) (convexMeasureDef_860 g p hz le_rfl))
  rw [← pow_add, ← two_mul R, show 4 * R = 2 * (2 * R) by ring, pow_mul (1 + ‖z‖), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
theorem core_arithmetic_eq_lem_23704 (p : ConvexMeasureNs2114 M y T) {γ : matrixLinearDef_768 D.n} (l : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) {m : V a} (r : ∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re)
    (e : ∀ z ∈ IsPolynomialRingsExistsPred124 1 a, y (z + m) = arithmeticAction γ (y z)) : TensorLiouvilleNs94 fun k => γ.1 ^ 3 ^ k := fun i j => by
  have mt : Set.MapsTo (fun u : ℂ => u • m) MatrixLinearNs4 (IsPolynomialRingsExistsPred124 1 a) := fun u hu j => by
    change -1 < (u * m j).im
    rw [mul_im, (r j).1, mul_zero, zero_add]
    exact neg_one_lt_zero.trans_le (mul_nonneg (le_of_lt hu) (r j).2)
  obtain ⟨C, C0, h⟩ := matrix_linear_eq_zero_lem_1486 MatrixLinearNs2372.MatrixLinearNs1428.core_arithmetic_mem_lem_420 (β := fun u => y (u • m)) (p.2.1.comp mt) (p.2.2.1.differentiableOn.comp (by fun_prop) mt)
  obtain ⟨K, K0, hK⟩ := artinGaloisDef_934 D
  have hc : ∀ k : ℕ, I + k ∈ MatrixLinearNs4 := fun k => (by simp : 0 < (I + k).im)
  have f : ∀ k : ℕ, artinGaloisDef_1108 ℝ (γ ^ k) *ᵥ y ((I + (0 : ℕ)) • m) = y ((I + k) • m) := fun k => by
    induction k with
    | zero => rw [pow_zero]; exact core_arithmetic_eq_lem_248 _
    | succ k ih => rw [Nat.cast_succ k, ← add_assoc, add_smul _ (1 : ℂ), one_smul, e ((I + k) • m) (mt (hc k)), ← ih, pow_succ']; exact core_arithmetic_eq_lem_24950 _ _ _
  refine .of_bound (K * ((1 + ‖D.y₀‖ + C * 9) * (1 + ‖y ((I + (0 : ℕ)) • m)‖))) (.of_forall fun k => ?_)
  have h1 := hK _ (complex_analytic_eq_lem_976 (pow_mem l (3 ^ k))).1 (y ((I + (0 : ℕ)) • m)) (p.2.1 (mt (hc 0))) i j
  have linear_recurrence_eq_lem_486 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  have linear_recurrence_eq_lem_500 : (1 : ℝ) ≤ 9 ^ k := one_le_pow₀ (by norm_num)
  have h2 : MatrixLinearNs2372.MatrixLinearNs1428.ackermannBound (I + (3 ^ k : ℕ)) ≤ 9 * 9 ^ k := by
    have : ‖I + ((3 ^ k : ℕ) : ℂ) + I‖ ≤ _ := norm_add₃_le
    rw [norm_I, norm_natCast, show ((3 ^ k : ℕ) : ℝ) = 3 ^ k by simp] at this
    rw [MatrixLinearNs2372.MatrixLinearNs1428.ackermannBound, add_im, I_im, natCast_im, add_zero, div_one, show (9 : ℝ) ^ k = 3 ^ k * 3 ^ k by rw [← mul_pow]; norm_num]
    exact (pow_le_pow_left₀ (norm_nonneg _) (this.trans (by linarith : _ ≤ (3 : ℝ) * 3 ^ k)) 2).trans_eq (by ring)
  have h3 : ‖y ((I + (3 ^ k : ℕ)) • m)‖ ≤ C * (9 * 9 ^ k) + ‖D.y₀‖ :=
    (norm_le_add_norm_add _ D.y₀).trans (add_le_add ((h _ (hc (3 ^ k))).trans (mul_le_mul_of_nonneg_left h2 C0)) le_rfl)
  rw [f] at h1
  rw [Real.norm_of_nonneg (zero_le_one.trans linear_recurrence_eq_lem_500), mul_assoc, mul_right_comm]
  exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
    nlinarith [mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_500 (norm_nonneg D.y₀)]) (by positivity)) K0)

theorem sumDef_8 (j l : Fin a) : ((Pi.single j 1 : V a) l).im = 0 ∧ 0 ≤ ((Pi.single j 1 : V a) l).re := by
  rw [Pi.single_apply]; split_ifs <;> simp
theorem wittMvpolyPolyDef_84 (p : ConvexMeasureNs2114 M y T) (matrix_linear_le_lem_2088 : ∀ j, T j ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (i j k : Fin a) : ((T k).1 - 1) * (((T j).1 - 1) * ((T i).1 - 1)) = 0 := by
  have mvpolyPolyIdealDef_116 := fun j => (⟨T j, matrix_linear_le_lem_2088 j, rfl, _, sumDef_8 j, (p.2.2.2 j).2.2⟩ : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, γ.1 = (T j).1 ∧ ∃ m : V a,
    (∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re) ∧ ∀ z ∈ IsPolynomialRingsExistsPred124 1 a, y (z + m) = arithmeticAction γ (y z))
  have cm : ∀ i j, Commute (T i).1 (T j).1 := fun i j => ((p.2.2.2 i).2.1 j).units_val
  refine convexMeasureDef_696 (P := fun A => ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, γ.1 = A ∧ ∃ m : V a,
    (∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re) ∧ ∀ z ∈ IsPolynomialRingsExistsPred124 1 a, y (z + m) = arithmeticAction γ (y z)) ?_
    ⟨1, one_mem _, rfl, 0, fun _ => ⟨rfl, le_rfl⟩, fun z _ => by rw [add_zero, core_arithmetic_eq_lem_248]⟩ ?_ (mvpolyPolyIdealDef_116 i) (mvpolyPolyIdealDef_116 j) (mvpolyPolyIdealDef_116 k) (cm i j) (cm i k) (cm j k)
  · rintro _ ⟨γ, l, rfl, m, r, e⟩
    exact ⟨(((L.card_abs_eq_lem_4 D 3).1 γ).1 l).2, core_arithmetic_eq_lem_23704 p l r e⟩
  · rintro _ _ ⟨γ, l, rfl, m, r, e⟩ ⟨γ', l', rfl, m', r', e'⟩
    refine ⟨γ * γ', mul_mem l l', rfl, m' + m, fun j => ⟨by rw [Pi.add_apply, add_im, (r j).1, (r' j).1, add_zero],
      add_nonneg (r' j).2 (r j).2⟩, fun z h => ?_⟩
    rw [← add_assoc, e (z + m') fun j => by rw [Pi.add_apply, add_im, (r' j).1, add_zero]; exact h j, e' z h, core_arithmetic_eq_lem_24950]
theorem mvpoly_poly_exists_of_ideal_prime_lem (b : ContainsSpecialLinear R) [CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) D.n 0] (hc : ∀ i, MatrixLinearNs540 (witt_subspace_le_lem_560 b) 0 (D.L.c i)) (matrixLinearDef_978 : a ≤ R) (artinGaloisDef_260 : ∀ j, IsMatrixLinearEqPred634 D.L D.y₀ (T j))
    (cm : ∀ i j, Commute (T i).1 (T j).1) (matrixLinearDef_164 : ∀ j, MatrixLinearNs540 (witt_subspace_le_lem_560 b) 13 (T j).1)
    (h : ∀ i j k, ((T k).1 - 1) * (((T j).1 - 1) * ((T i).1 - 1)) = 0) :
    ∃ N, IsInjEqZeroPred (A 1 R) N ∧ ∀ j, CombinatoricsGraphNs1064.IsAbsPropPred2 D (T j) = D.e2 (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (N j))) := by
  obtain ⟨U, hU⟩ : ∃ U : Fin a → CoreArithmeticNs1920 D.n ℚ, ∀ j, (Int.castRingHom ℚ).mapMatrix ((T j).1 - 1) = U j := ⟨_, fun _ => rfl⟩
  have cont_eq_zero_lem : ∀ i j k, U k * (U j * U i) = 0 := fun i j k => by rw [← hU, ← hU, ← hU, ← map_mul, ← map_mul, h, map_zero]
  clear h
  have e1 : ∀ j, 1 + U j = artinGaloisDef_1108 ℚ (T j) := fun j => by rw [← hU, map_sub, map_one, add_sub_cancel]; rfl
  choose N hN using fun j => matrixLinearDef_900 D.mem (U := U j) (by rw [e1]; exact L.matrix_linear_eq_lem_11240 (artinGaloisDef_260 j)) (cont_eq_zero_lem j j j)
  refine ⟨N, ⟨matrixLinearDef_978.trans (polynomial_rings_le_of_abs_lem_2 b R), fun j i => ?_, fun i j k => ⟨L.matrix_linear_eq_zero_lem_210 D.mem ?_, ?_⟩⟩, fun j => ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u, u = (T j).1 - 1 := ⟨_, rfl⟩
    have bu : MatrixLinearNs540 (witt_subspace_le_lem_560 b) 14 u := by rw [hu]; exact fun i k => (matrixLinearDef_164 j i k).core_arithmetic_prop_lem_12 (MatrixLinearNs540.mvpoly_poly_eq_lem i k)
    have logFinPlaceDef : MatrixLinearNs540 (witt_subspace_le_lem_560 b) 17 (u + u - u * u) := fun i k => ((bu i k).add (bu i k)).up.core_arithmetic_prop_lem_12 (bu.mul bu i k)
    have f1 : matrix_linear_mem_lem_2370 D.L ℚ *ᵥ (N j + N j) = Int.castRingHom ℚ ∘ fun i => (D.L.c i * (u + u - u * u)).trace := funext fun i => by
      rw [← single_one_dotProduct i (matrix_linear_mem_lem_2370 D.L ℚ *ᵥ (N j + N j)), L.matrix_linear_eq_lem_12614, show ad D.L ℚ (Pi.single i 1) =
        (Int.castRingHom ℚ).mapMatrix (D.L.c i) by simp [ad, Pi.single_apply], show ad D.L ℚ (N j + N j) =
          (Int.castRingHom ℚ).mapMatrix (u + u - u * u) by rw [L.matrix_linear_eq_lem_7480, ← hN, map_sub, map_add, map_mul, hu, hU]; module, ← map_mul]
      exact (Int.cast_sum Finset.univ fun k => (D.L.c i * (u + u - u * u)) k k).symm
    have f2 : (matrix_linear_mem_lem_2370 D.L ℤ).adjugate.map (Int.castRingHom ℚ) * matrix_linear_mem_lem_2370 D.L ℚ = ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℚ) • (1 : CoreArithmeticNs1920 D.n ℚ) := by
      rw [show (matrix_linear_mem_lem_2370 D.L ℤ).adjugate.map (Int.castRingHom ℚ) = (matrix_linear_mem_lem_2370 D.L ℚ).adjugate from (Int.castRingHom ℚ).map_adjugate (matrix_linear_mem_lem_2370 D.L ℤ),
        adjugate_mul, show ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℚ) = (matrix_linear_mem_lem_2370 D.L ℚ).det from Int.cast_det _]
    have linear_recurrence_eq_lem_228 := (Int.castRingHom ℚ).map_mulVec (matrix_linear_mem_lem_2370 D.L ℤ).adjugate (fun i => (D.L.c i * (u + u - u * u)).trace) i
    rw [← f1, mulVec_mulVec, f2, smul_mulVec, one_mulVec, eq_intCast, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at linear_recurrence_eq_lem_228
    refine K.TensorLiouvilleNs130.tensor_liouville_eq_of_abs_lem_2 (add_self_eq_zero.not.2 (det_le_lem_16 (D := D))) ((matrix_le_lem_204 hc).det.add (matrix_le_lem_204 hc).det).core_arithmetic_eq_zero_lem_8 (ComplexAnalyticNs18.sum_eq_lem_42 (j := 20) 
      ((matrix_le_lem_204 hc).matrix_linear_eventually_lem_2.up (by omega) i) fun l => ComplexAnalyticNs18.core_arithmetic_prop_lem_8 fun k => (hc l).up.mul logFinPlaceDef k k).mvpoly_poly_eq_lem_14.core_arithmetic_eq_zero_lem_8 ?_
    rw [Int.cast_neg, Int.cast_add, add_neg_eq_zero]
    exact Eq.trans (by rw [of_apply]; ring) linear_recurrence_eq_lem_228.symm
  · have c : Commute (U i) (U j) := by
      rw [← hU, ← hU]; exact (((cm i j).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)).map _
    have c1 := c.sub_right ((c.mul_right c).smul_right (2 : ℚ)⁻¹)
    rw [L.matrix_linear_eq_lem_4996, ← hN, ← hN]
    exact sub_eq_zero.2 (c1.sub_left ((c1.mul_left c1).smul_left _)).eq
  · rw [← hN, ← hN, ← hN]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, cont_eq_zero_lem, mul_zero, smul_zero, sub_zero]
  · have f : artinGaloisDef_1108 ℚ (T j) + artinGaloisDef_1108 ℚ (T j) = 1 + 1 + (ad D.L ℚ (N j) + ad D.L ℚ (N j)) + ad D.L ℚ (N j) * ad D.L ℚ (N j) := by
      rw [← e1, ← hN]
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, cont_eq_zero_lem, mul_zero, smul_zero, sub_zero]
      module
    have := congrArg (Rat.castHom ℂ).mapMatrix f
    simp only [map_add, map_mul, map_one] at this
    rw [PolynomialRingsNs280.e2, sq, show CombinatoricsGraphNs1064.IsAbsPropPred2 D (T j) = (Rat.castHom ℂ).mapMatrix (artinGaloisDef_1108 ℚ (T j)) from Matrix.ext fun i k =>
      (Rat.cast_intCast ((T j).1 i k)).symm,
      show ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (N j))) = (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) from Matrix.ext fun i k => by
        simp [ad, mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, Matrix.sum_apply]]
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this

theorem threeSiteGhzOrWittVar : MatrixStruct62 := fun D M R a y T g matrixLinearDef_978 p q => by
  have b := g.matrix_linear_le_lem_2338.1
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) D.n 0 := ⟨g.matrix_linear_le_lem_2338.2.1⟩
  have hc : ∀ i, MatrixLinearNs540 (witt_subspace_le_lem_560 b) 0 (D.L.c i) := g.matrix_linear_le_lem_2338.2.2
  have lv : ∀ {M γ}, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M ↔ IsMatrixLinearEqPred634 D.L D.y₀ γ ∧ MatrixLinearNs774 M γ.1 1 := (L.card_abs_eq_lem_4 D _).1 _
  have matrix_linear_le_lem_2088 : ∀ j, T j ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 := fun j => lv.2 ((lv.1 (p.2.2.2 j).1).imp_right fun h i k => (Int.natCast_dvd_natCast.2 p.1).trans (h i k))
  have S := fun (z : V a) (hz : z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a) => matrix_linear_le_lem_4 hc (p.2.1 (ArtinGaloisStruct2 matrixLinearDef_10)) (p.2.1 (ArtinGaloisStruct2 hz)) q (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)))) (norm_eq_lem_438 g p hz)
  have matrixLinearDef_164 : ∀ j i k, ComplexAnalyticNs18 (witt_subspace_le_lem_560 b) 13 ((T j).1 i k) ∧ ComplexAnalyticNs18 (witt_subspace_le_lem_560 b) 13 ((T j)⁻¹.1 i k) := fun j i k => by
    have := (S (Pi.single j 1) fun l => (matrixLinearDef_10 l).trans_eq (sumDef_8 j l).1.symm).2 _ (complex_analytic_eq_lem_976 (matrix_linear_le_lem_2088 j)).1
      (((p.2.2.2 j).2.2 0 (ArtinGaloisStruct2 matrixLinearDef_10)).symm.trans (congrArg y (zero_add _))) i k
    rw [inv_eq_right_inv (L.matrix_linear_eq_lem_8980 (R := ℝ) (T j)).1, Pi.norm_single, norm_one, one_add_one_eq_two] at this
    change |((T j).1 i k : ℝ)| ≤ _ ∧ |((T j)⁻¹.1 i k : ℝ)| ≤ _ at this
    clear S
    exact ⟨.convexMeasureDef_16 ((witt_subspace_le_lem_560 b).convex_measure_le_lem_54 12 * (32 ^ (2 * R) * 2 ^ (4 * R))) (by exact_mod_cast this.1),
      .convexMeasureDef_16 ((witt_subspace_le_lem_560 b).convex_measure_le_lem_54 12 * (32 ^ (2 * R) * 2 ^ (4 * R))) (by exact_mod_cast this.2)⟩
  obtain ⟨N, h, h'⟩ := mvpoly_poly_exists_of_ideal_prime_lem b hc matrixLinearDef_978 (fun j => (lv.1 (matrix_linear_le_lem_2088 j)).1) (fun i j => ((p.2.2.2 i).2.1 j).units_val) (fun j i k => (matrixLinearDef_164 j i k).1) (wittMvpolyPolyDef_84 p matrix_linear_le_lem_2088)
  refine ⟨N, h, fun j => ⟨h' j, fun i k => ⟨(matrixLinearDef_164 j i k).1.core_arithmetic_eq_zero_lem_8, (matrixLinearDef_164 j i k).2.core_arithmetic_eq_zero_lem_8⟩⟩, fun z hz => (S z hz).1.trans ?_⟩
  clear S
  rw [← mul_assoc]
  exact mul_le_mul (by exact_mod_cast polynomial_rings_le_of_abs_lem_2 b ((witt_subspace_le_lem_560 b).convex_measure_le_lem_54 12 * 32 ^ (2 * R))) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z))
    (polynomial_rings_le_of_abs_lem_2 b (4 * R))) (by positivity) (Nat.cast_nonneg _)

end PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs1252
