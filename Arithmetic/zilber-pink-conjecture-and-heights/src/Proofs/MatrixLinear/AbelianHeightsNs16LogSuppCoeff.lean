import Proofs.MatrixLinear.AbelianHeightsNs16ConvexMeasureExists
import Proofs.CombinatoricsGraph.MatrixLinearNs1270ConvexMeasure2
import Proofs.MatrixLinear.MatrixLinearNs1270MatrixDetExists
import Proofs.PolynomialRings.PolynomialRingsNs1144LinearRecurrenceIff

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.AbelianHeightsNs16
open Matrix Complex Set Filter Topology MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs1136
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 AbelianHeightsNs314)
open CoreArithmeticNs192.MatrixLinearNs1270
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94)
open PureShimura.CombinatoricsGraphNs1064 (matrixMatrixDef_4)
variable {D : PolynomialRingsNs280} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {f f' : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {Γ : Subgroup (matrixLinearDef_768 D.n)} {k : ℕ}

def logSuppCoeffDef {n : ℕ} (S : Set (IsPolynomialRingsEqPred490 n ℝ)) (K : Type) [NormedField K] : Subring (IsPolynomialRingsEqPred490 n ℝ → K) where
  carrier := {f | ∃ (C : ℝ) (k : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k}
  one_mem' := ⟨1, 0, fun _ _ => by simp⟩
  zero_mem' := ⟨0, 0, fun _ _ => by simp⟩
  neg_mem' := fun ⟨C, k, h⟩ => ⟨C, k, fun y u => (norm_neg _).trans_le (h y u)⟩
  mul_mem' := fun ⟨C, k, h⟩ ⟨C', k', h'⟩ => ⟨C * C', k + k', fun y u => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h y u) (h' y u) (norm_nonneg _) ((norm_nonneg _).trans (h y u))⟩
  add_mem' := fun ⟨C, k, h⟩ ⟨C', k', h'⟩ => ⟨|C| + |C'|, k + k', fun y u => by
    have q : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h y u).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ q (k.le_add_right k')) (by positivity) (abs_nonneg _)))
      ((h' y u).trans (mul_le_mul (le_abs_self C') (pow_le_pow_right₀ q (k'.le_add_left k)) (by positivity)
        (abs_nonneg _))))⟩
section
variable {n : ℕ} {S : Set (IsPolynomialRingsEqPred490 n ℝ)} {K a b a' : Type} [NormedField K]
theorem norm_sum_mem_lem_4 (z : K) : (fun _ => z) ∈ logSuppCoeffDef S K := ⟨‖z‖, 0, fun _ _ => by simp⟩
theorem artin_galois_lt_of_sum_lem {A ι : Type} {R : Subring (A → K)} {s : Finset ι} {g : ι → A → K} (h : ∀ i ∈ s, g i ∈ R) :
    (fun y => ∑ i ∈ s, g i y) ∈ R := Finset.sum_fn s g ▸ R.sum_mem h
theorem card_prod_ne_zero_lem_2 {A ι : Type} {R : Subring (A → K)} {s : Finset ι} {g : ι → A → K} (h : ∀ i ∈ s, g i ∈ R) :
    (fun y => ∏ i ∈ s, g i y) ∈ R := Finset.prod_fn s g ▸ R.prod_mem h
def MatrixLinearNs1060 (S : Set (IsPolynomialRingsEqPred490 n ℝ)) (A : IsPolynomialRingsEqPred490 n ℝ → Matrix a b K) : Prop := ∀ i j, (fun y => A y i j) ∈ logSuppCoeffDef S K
theorem MatrixLinearNs1060.c (A : Matrix a b K) : MatrixLinearNs1060 S fun _ => A := fun _ _ => norm_sum_mem_lem_4 _
theorem MatrixLinearNs1060.mul [Fintype b] {A : IsPolynomialRingsEqPred490 n ℝ → Matrix a b K} {B : IsPolynomialRingsEqPred490 n ℝ → Matrix b a' K} (h : MatrixLinearNs1060 S A) (h' : MatrixLinearNs1060 S B) :
    MatrixLinearNs1060 S fun y => A y * B y := fun i j => artin_galois_lt_of_sum_lem fun l _ => mul_mem (h i l) (h' l j)
theorem MatrixLinearNs1060.matrix_linear_prop_of_mvpoly_poly_lem_16 {A B : IsPolynomialRingsEqPred490 n ℝ → Matrix a b K} (h : MatrixLinearNs1060 S A) (z : K) (h' : MatrixLinearNs1060 S B) : MatrixLinearNs1060 S fun y => A y + z • B y :=
  fun i j => add_mem (h i j) (mul_mem (norm_sum_mem_lem_4 z) (h' i j))
theorem MatrixLinearNs1060.ad (L : MatrixMatrixSumStruct n) {v : IsPolynomialRingsEqPred490 n ℝ → IsPolynomialRingsEqPred490 n K} (h : ∀ y i, ‖v y i‖ ≤ ‖y i‖) : MatrixLinearNs1060 S fun y => ad L K (v y) := fun i j => by
  simp only [PureShimura.ad, Matrix.sum_apply]
  exact artin_galois_lt_of_sum_lem fun l _ => mul_mem ⟨1, 1, fun y _ => (h y l).trans ((norm_le_pi_norm y l).trans (by simp))⟩ (norm_sum_mem_lem_4 _)
end
theorem prod_mem_lem_170 (h : D.ComplexAnalyticNs154 f) (h0 : ∀ y ∈ D.X, f y ≠ 0) : D.ComplexAnalyticNs154 f⁻¹ :=
  let ⟨φ, a, b⟩ := h
  ⟨φ⁻¹, a.inv (forall_mem_image.2 fun y u => b y u ▸ h0 y u), fun y u => congrArg Inv.inv (b y u)⟩
def artin_galois_prop_lem_1672 (D : PolynomialRingsNs280) : Subring (IsPolynomialRingsEqPred490 D.n ℝ → ℂ) where
  carrier := {f | D.ComplexAnalyticNs154 f}
  one_mem' := ⟨1, differentiableOn_const _, fun _ _ => rfl⟩
  zero_mem' := ⟨0, differentiableOn_const _, fun _ _ => rfl⟩
  neg_mem' := fun ⟨φ, a, b⟩ => ⟨-φ, a.neg, fun y u => congrArg Neg.neg (b y u)⟩
  mul_mem' := fun ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ => ⟨φ * ψ, a.mul a', fun y u => congrArg₂ (· * ·) (b y u) (b' y u)⟩
  add_mem' := fun ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ => ⟨φ + ψ, a.add a', fun y u => congrArg₂ (· + ·) (b y u) (b' y u)⟩
def finrankDef_12 (D : PolynomialRingsNs280) : Subring (IsPolynomialRingsEqPred490 D.n ℝ → ℂ) := artin_galois_prop_lem_1672 D ⊓ logSuppCoeffDef D.X ℂ
theorem mvpoly_poly_mem_lem_186 (z : ℂ) : (fun _ => z) ∈ finrankDef_12 D := ⟨⟨fun _ => z, differentiableOn_const _, fun _ _ => rfl⟩, norm_sum_mem_lem_4 z⟩
theorem mvpoly_poly_mem_lem_102 {κ : Type} {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (h : ∀ i, (fun y => θ y i) ∈ finrankDef_12 D) (P : MvPolynomial κ ℂ) :
    (fun y => MvPolynomial.eval (θ y) P) ∈ finrankDef_12 D := by
  simp only [MvPolynomial.eval_eq]
  exact artin_galois_lt_of_sum_lem fun _ _ => mul_mem (mvpoly_poly_mem_lem_186 _) (card_prod_ne_zero_lem_2 fun i _ => pow_mem (h i) _)
theorem core_arithmetic_eq_lem_24950 {n : ℕ} (γ δ : matrixLinearDef_768 n) (y) : arithmeticAction (γ * δ) y = arithmeticAction γ (arithmeticAction δ y) :=
  (congrArg (· *ᵥ y) (matrix_eq_lem_940 γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem core_arithmetic_eq_lem_248 {n : ℕ} (y) : arithmeticAction (1 : matrixLinearDef_768 n) y = y := (congrArg (· *ᵥ y) matrix_eq_lem_1670).trans (one_mulVec y)
theorem matrix_linear_eq_lem_4446 {n : ℕ} (γ : matrixLinearDef_768 n) (y) : arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := by rw [← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248]
theorem polynomial_rings_eq_lem_90 (lv : F.CanonicalHeights) {M : ℕ} {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : IsMatrixLinearEqPred634 D.L D.y₀ γ := (((lv D M).1 γ).1 h).1
theorem polynomial_rings_mem_lem_578 (lv : F.CanonicalHeights) {M : ℕ} {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (u : y ∈ D.X) : arithmeticAction γ y ∈ D.X :=
  (polynomial_rings_eq_lem_90 lv h).2.le ⟨y, u, rfl⟩
theorem matrix_linear_iff_lem_886 (lv : F.CanonicalHeights) {γ : matrixLinearDef_768 D.n} (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1 :=
  ((lv D 1).1 γ).2 ⟨h, fun _ _ => one_dvd _⟩
theorem artin_galois_eq_lem_3646 {n : ℕ} {Γ : Subgroup (matrixLinearDef_768 n)} {W : Set (IsPolynomialRingsEqPred490 n ℝ)} : abelian_heights_le_lem_94 Γ W = W ↔ ∀ γ ∈ Γ, ∀ x ∈ W, arithmeticAction γ x ∈ W :=
  ⟨fun e γ u x v => e.le ⟨γ, u, x, v, rfl⟩, fun h => Subset.antisymm (fun _ ⟨γ, u, x, v, e⟩ => e ▸ h γ u x v)
    fun x v => ⟨1, one_mem _, x, v, (core_arithmetic_eq_lem_248 x).symm⟩⟩
theorem matrix_linear_mem_lem_348 (ho : IsAnalyticContNormExistsPred) {γ : matrixLinearDef_768 D.n} (a : IsMatrixLinearEqPred634 D.L D.y₀ γ) (h : f ∈ finrankDef_12 D) : (fun y => f (arithmeticAction γ y)) ∈ finrankDef_12 D := by
  obtain ⟨C, k, b⟩ := h.2
  obtain ⟨B, constantZero, hB⟩ := (artinGaloisDef_1108 ℝ γ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨((ho D).2.1 f h.1).2.2 γ a, |C| * (1 + B) ^ k, k, fun y u => (b _ (a.2.le ⟨y, u, rfl⟩)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  have : ‖arithmeticAction γ y‖ ≤ B * ‖y‖ := hB y
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg _)

theorem IsAbsPropPred42 (fr : IsMatrixLinearExistsPred404) {γ : matrixLinearDef_768 D.n} (a : IsMatrixLinearEqPred634 D.L D.y₀ γ) (u : y ∈ D.X) :
    ‖D.detDef_26 (IsAbsPropPred2 D γ) y‖ ^ 2 * matrixMatrixDef_4 D (arithmeticAction γ y) = matrixMatrixDef_4 D y ∧ ∀ g, D.detDef_26 (g * IsAbsPropPred2 D γ) y = D.detDef_26 g (arithmeticAction γ y) * D.detDef_26 (IsAbsPropPred2 D γ) y := by
  obtain ⟨B, _, d, c, c0, -, ⟨E, e⟩, h⟩ := fr D
  obtain ⟨f, -, -, g1, mvpolyPolyDef_950, -⟩ := h y u
  obtain ⟨-, -, -, g2, core_arithmetic_eq_lem_9840, k⟩ := h _ (a.2.le ⟨y, u, rfl⟩)
  obtain ⟨w, -, abelianHeightsDef_260, complexAnalyticDef_38⟩ := (k _ (matrix_linear_prop_lem_1724 a f)).2
  replace abelianHeightsDef_260 : artinGaloisDef_1108 ℂ γ * matrix_norm_sum_eq_lem D B y = matrix_norm_sum_eq_lem D B (arithmeticAction γ y) * w := abelianHeightsDef_260
  replace e : ∀ F : Matrix (Fin D.n) (Fin (matrixLinearDef_510 D.L D.y₀)) ℂ, d F = (E * F).det := e
  clear h k
  rw [(mvpolyPolyDef_950 (IsAbsPropPred2 D γ)).symm.trans complexAnalyticDef_38]
  refine ⟨mul_left_cancel₀ c0.ne' (by rw [← g1, ← matrix_linear_eq_of_matrix_lem_1312 a, abelianHeightsDef_260, MatrixLinearNs642.MatrixLinearNs1136.matrixMatrixDef_4, g2, mul_left_comm]), fun g => ?_⟩
  rw [← mvpolyPolyDef_950, ← core_arithmetic_eq_lem_9840, e, e, ← det_mul]
  exact congrArg det (show E * (g * artinGaloisDef_1108 ℂ γ * matrix_norm_sum_eq_lem D B y) = E * (g * matrix_norm_sum_eq_lem D B (arithmeticAction γ y)) * w by
    simp only [Matrix.mul_assoc, abelianHeightsDef_260])
theorem abelian_heights_le_lem_14 : IsComplexAnalyticEqPred106 := fun lv cone fr D => by
  obtain ⟨-, -, -, -, C, c, c1, -⟩ := cone D
  refine ⟨⟨C, c, fun y u => (c1 y u).2.2.2.1.trans_eq (mul_right_comm _ _ _)⟩, fun Γ le =>
    ⟨fun γ _ u => polynomial_rings_mem_lem_578 lv (le γ.2) u, fun y _ => core_arithmetic_eq_lem_248 y, fun γ δ y u => ⟨core_arithmetic_eq_lem_24950 _ _ y,
    (congrArg (D.detDef_26 · y) (matrix_eq_lem_940 γ.1 δ.1)).trans ((IsAbsPropPred42 fr (polynomial_rings_eq_lem_90 lv (le δ.2)) u).2 _)⟩, fun γ y u => ?_,
    fun y u => ⟨Real.sqrt_pos.2 (c1 y u).1, le_add_of_nonneg_right (norm_nonneg y)⟩, ⟨1 + C, 2, two_pos, fun y u => ?_⟩, ?_⟩⟩
  · rw [← (IsAbsPropPred42 fr (polynomial_rings_eq_lem_90 lv (le γ.2)) u).1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · rw [Real.sq_sqrt (c1 y u).1.le, mul_add, mul_one, mul_comm]
    exact add_le_add (c1 y u).2.1 (c1 y u).2.2.1
  clear c1
  have a : MatrixLinearNs1060 D.X (ad D.L ℝ) := MatrixLinearNs1060.ad D.L fun _ _ => le_rfl
  have t := (MatrixLinearNs1060.c 1).matrix_linear_prop_of_mvpoly_poly_lem_16 2 (a.mul a)
  obtain ⟨B, k, hB⟩ := artin_galois_lt_of_sum_lem (s := Finset.univ) fun i _ => add_mem ((MatrixLinearNs1060.c (-matrix_linear_mem_lem_2370 D.L ℝ)).mul t i i)
    (t.mul (MatrixLinearNs1060.c (-(matrix_linear_mem_lem_2370 D.L ℝ)⁻¹)) i i)
  have b : ∀ y ∈ D.X, ∀ i, D.exp_norm_exists_lem_6 y i i ≤ |B| * (1 + ‖y‖) ^ k ∧ (D.exp_norm_exists_lem_6 y)⁻¹ i i ≤ |B| * (1 + ‖y‖) ^ k := fun y u i => by
    have p : (D.exp_norm_exists_lem_6 y).PosDef := (IsConvexMeasureExistsPred2 u).2
    have e : (D.exp_norm_exists_lem_6 y)⁻¹ = (1 + (2 : ℝ) • (ad D.L ℝ y * ad D.L ℝ y)) * -(matrix_linear_mem_lem_2370 D.L ℝ)⁻¹ := inv_eq_left_inv (by
      have := (IsConvexMeasureExistsPred2 u).1
      rw [PolynomialRingsNs280.exp_norm_exists_lem_6, mul_assoc, neg_mul_neg, nonsing_inv_mul_cancel_left _ _ (det_ne_zero_lem_14 D.mem).isUnit, two_smul, two_smul]
      linear_combination (norm := noncomm_ring) 4 * ad D.L ℝ y * this)
    have q := (le_abs_self _).trans ((hB y u).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)))
    simp only [Pi.add_apply, ← e, neg_mul] at q
    rw [← sq] at q
    have r := (Finset.single_le_sum (fun l _ => (add_pos p.diag_pos p.inv.diag_pos).le) (Finset.mem_univ i)).trans q
    exact ⟨by linarith [p.inv.diag_pos (i := i)], by linarith [p.diag_pos (i := i)]⟩
  have r : ∀ γ : Γ, 0 ≤ ∑ p : Fin D.n × Fin D.n, |(γ.1.1 p.1 p.2 : ℝ)| := fun γ => by positivity
  obtain ⟨m, hm⟩ := matrix_linear_eq_of_inj_abs_lem (fun (γ : Γ) (p : Fin D.n × Fin D.n) => γ.1.1 p.1 p.2)
    (fun _ _ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))) _ 1 1
    (fun γ => le_add_of_nonneg_right (r γ)) fun γ p => by
      linarith [Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ p)]
  refine ⟨k * m, _, hm.mul_left ((1 + Fintype.card (Fin D.n × Fin D.n) * (2 * |B|)) ^ m), fun γ y u => ?_⟩
  have artinGaloisDef_260 := polynomial_rings_eq_lem_90 lv (le γ.2)
  have u' := polynomial_rings_mem_lem_578 lv (le γ.2) u
  have e : (artinGaloisDef_1108 ℝ γ.1)ᵀ * (D.exp_norm_exists_lem_6 (arithmeticAction γ.1 y) * artinGaloisDef_1108 ℝ γ.1) = D.exp_norm_exists_lem_6 y := by
    have := matrix_linear_eq_lem_11240 (R := ℝ) artinGaloisDef_260 y
    conv_rhs => rw [PolynomialRingsNs280.exp_norm_exists_lem_6, ← det_ne_zero_lem_166 artinGaloisDef_260]
    simp only [PolynomialRingsNs280.exp_norm_exists_lem_6, sq, neg_mul, mul_neg, mul_assoc, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm]
    rw [← mul_assoc (artinGaloisDef_1108 ℝ γ.1), this, mul_assoc, this]
    rfl
  have p1 := one_le_pow₀ (n := k) (le_add_of_nonneg_right (norm_nonneg y))
  have p2 := one_le_pow₀ (n := k) (le_add_of_nonneg_right (norm_nonneg (arithmeticAction γ.1 y)))
  have core_arithmetic_ne_zero_lem_70 := r γ
  have matrix_linear_le_lem_512 := Finset.sum_le_card_nsmul Finset.univ (fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|)
    (2 * |B| * ((1 + ‖y‖) ^ k * (1 + ‖arithmeticAction γ.1 y‖) ^ k)) fun p _ => by
      have c := sum_le_lem_1390 (Q := D.exp_norm_exists_lem_6 (arithmeticAction γ.1 y)) (IsConvexMeasureExistsPred2 u').2 (artinGaloisDef_1108 ℝ γ.1 *ᵥ Pi.single p.2 1) p.1
      rw [mulVec_mulVec, ← vecMul_transpose (artinGaloisDef_1108 ℝ γ.1), ← dotProduct_mulVec, mulVec_mulVec, e, single_dotProduct,
        one_mul, mulVec_single_one, col_apply, vecMul_transpose, mulVec_single_one] at c
      refine c.trans ((add_le_add (b _ u' _).2 (b _ u _).1).trans ?_)
      nlinarith [mul_nonneg (abs_nonneg B) (mul_nonneg (sub_nonneg.2 p1) (zero_le_one.trans p2)),
        mul_nonneg (abs_nonneg B) (mul_nonneg (sub_nonneg.2 p2) (zero_le_one.trans p1))]
  rw [Finset.card_univ, nsmul_eq_mul] at matrix_linear_le_lem_512
  rw [pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [inv_pow, mul_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [one_le_mul_of_one_le_of_one_le p1 p2]

theorem matrix_linear_mem_lem_2300 (nu : CoreArithmeticNs938) (h : D.ComplexAnalyticNs154 f) (b : AbelianHeightsNs314 D k f) : f ∈ finrankDef_12 D := by
  obtain ⟨C, n, hν⟩ := (nu D).1
  obtain ⟨B, b⟩ := b
  refine ⟨h, 1 + B * C ^ k, n * k, fun x v => ?_⟩
  have polynomial_rings_eq_lem_3516 := one_le_pow₀ (n := n * k) (le_add_of_nonneg_right (norm_nonneg x))
  have polynomial_rings_exists_lem_690 : 0 < C := pos_of_mul_pos_left (pos_of_mul_pos_left (one_pos.trans_le (hν x v)) (by positivity)) (norm_nonneg _)
  have core_arithmetic_le_lem_4402 := (le_mul_of_one_le_right (sq_nonneg ‖f x‖) (one_le_pow₀ (n := k) (hν x v))).trans (le_of_eq_of_le
    (by rw [mul_pow, mul_pow, ← pow_mul]; ring) (mul_le_mul_of_nonneg_right (b x v)
      (show 0 ≤ C ^ k * (1 + ‖x‖) ^ (n * k) by positivity)))
  nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)]
theorem val_abs_le_lem_4 : AbelianHeightsNs314 D k f ↔ ∃ B : ℝ, ∀ y ∈ D.X, ‖f y‖ * √(matrixMatrixDef_4 D y) ^ k ≤ B := by
  have e : ∀ y, ‖f y‖ ^ 2 * matrixMatrixDef_4 D y ^ k = (‖f y‖ * √(matrixMatrixDef_4 D y) ^ k) ^ 2 := fun y => by
    rw [mul_pow, pow_right_comm, Real.sq_sqrt (show 0 ≤ matrixMatrixDef_4 D y from norm_nonneg _)]
  simp only [AbelianHeightsNs314, e]
  exact ⟨fun ⟨B, h⟩ => ⟨√B, fun y u => Real.le_sqrt_of_sq_le (h y u)⟩,
    fun ⟨B, h⟩ => ⟨B ^ 2, fun y u => pow_le_pow_left₀ (by positivity) (h y u) 2⟩⟩
theorem norm_mem_lem_18 (z : ℂ) : (fun _ => z) ∈ matrixMatrixDef_114 D Γ := ⟨0, (mvpoly_poly_mem_lem_186 z).1, fun _ _ _ _ => by simp, ‖z‖ ^ 2, fun _ _ => by simp⟩
theorem coeff_mem_lem_128 (h : f ∈ matrixMatrixDef_114 D Γ) (h' : f' ∈ matrixMatrixDef_114 D Γ) : f * f' ∈ matrixMatrixDef_114 D Γ := by
  obtain ⟨k, a, b, C, c⟩ := h
  obtain ⟨k', a', b', C', c'⟩ := h'
  refine ⟨k + k', (artin_galois_prop_lem_1672 D).mul_mem a a', fun γ u y v => by rw [Pi.mul_apply, b γ u y v, b' γ u y v, Pi.mul_apply]; ring,
    C * C', fun y v => ?_⟩
  have : 0 ≤ matrixMatrixDef_4 D y := norm_nonneg _
  rw [Pi.mul_apply, norm_mul, mul_pow, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (c y v) (c' y v) (by positivity) (le_trans (by positivity) (c y v))
theorem matrix_linear_eq_zero_of_det_lem (ch : IsDiffExistsPred10) (hx : x ∈ D.X) {T : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (hT : T.Finite) :
    T ⊆ D.X → ∃ f ∈ finrankDef_12 D, f x ≠ 0 ∧ ∀ y ∈ T, y ≠ x → f y = 0 := fun s => by
  classical
  obtain ⟨-, b, -, -, ψ, -, c⟩ := ch D
  obtain ⟨B, hB⟩ := b.exists_norm_le
  have : ∀ y ∈ T, ∃ f ∈ finrankDef_12 D, f x ≠ 0 ∧ (y ≠ x → f y = 0) := fun y u => by
    by_cases e : y = x
    · exact ⟨1, one_mem _, one_ne_zero, fun n => absurd e n⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 fun z : D.co D.y₀ x = D.co D.y₀ y => e (by rw [← c y (s u), ← z, c x hx])
    exact ⟨_, (finrankDef_12 D).sub_mem (x := fun z => D.co D.y₀ z i) ⟨⟨_, (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩, B, 0,
      fun z v => by simpa using (norm_le_pi_norm _ i).trans (hB _ ⟨z, v, rfl⟩)⟩ (mvpoly_poly_mem_lem_186 (D.co D.y₀ y i)),
      sub_ne_zero.2 hi, fun _ => sub_self _⟩
  choose! g g1 g2 coreArithmeticDef_2204 using this
  exact ⟨_, card_prod_ne_zero_lem_2 (s := hT.toFinset) fun y u => g1 y (hT.mem_toFinset.1 u),
    Finset.prod_ne_zero_iff.2 fun y u => g2 y (hT.mem_toFinset.1 u),
    fun y u n => Finset.prod_eq_zero (hT.mem_toFinset.2 u) (coreArithmeticDef_2204 y u n)⟩
theorem IsMatrixLinearPropPred (lv : F.CanonicalHeights) (ho : IsAnalyticContNormExistsPred) (nu : CoreArithmeticNs938) (le : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1) (h : f ∈ finrankDef_12 D) : ∀ᶠ k in atTop, sumDef_340 D Γ k f ∈ D.IsNormAbsExistsPred8 ∧
    CoreArithmeticNs1810 D Γ k (sumDef_340 D Γ k f) ∧ AbelianHeightsNs314 D k (sumDef_340 D Γ k f) ∧
      ∀ y ∈ D.X, Summable fun γ : Γ => f (arithmeticAction γ.1 y) / D.detDef_26 (IsAbsPropPred2 D γ.1) y ^ k := by
  have K := (nu D).2 Γ le
  obtain ⟨C, n, hν⟩ := (nu D).1
  filter_upwards [K.core_arithmetic_eq_lem_244 h.2, K.exp_norm_exists_lem_6 h.2] with k linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
  have m : ∀ R : ℝ, ∃ u : Γ → ℝ, Summable u ∧ ∀ γ, ∀ y ∈ D.X, 1 + ‖y‖ ≤ R →
      ‖f (arithmeticAction γ.1 y) / D.detDef_26 (IsAbsPropPred2 D γ.1) y ^ k‖ ≤ u γ := fun R => by
    obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := linear_recurrence_eq_lem_320 R
    refine ⟨_, abelianHeightsDef_260.mul_right (√(C * R ^ n) ^ k), fun γ y t r => ?_⟩
    have combinatoricsGraphDef_634 : 1 ≤ √(matrixMatrixDef_4 D y) * √(C * R ^ n) := by
      rw [← Real.sqrt_mul (show 0 ≤ matrixMatrixDef_4 D y from norm_nonneg _), Real.one_le_sqrt, ← mul_assoc, mul_comm (matrixMatrixDef_4 D y)]
      exact (hν y t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r n)
        (pos_of_mul_pos_left (one_pos.trans_le (hν y t)) (by positivity)).le)
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) combinatoricsGraphDef_634)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (complexAnalyticDef_38 γ y t r) (by positivity)
  exact ⟨matrix_linear_mem_lem_2300 nu ((ho D).2.2 Γ _ (fun γ => (artin_galois_prop_lem_1672 D).mul_mem (matrix_linear_mem_lem_348 ho (polynomial_rings_eq_lem_90 lv (le γ.2)) h).1
    (prod_mem_lem_170 ((artin_galois_prop_lem_1672 D).pow_mem ((ho D).1 (IsAbsPropPred2 D γ.1)) k) fun y t => pow_ne_zero _ (K.mvpoly_poly_matrix_exists_lem_12 γ t))) m) (val_abs_le_lem_4.2 linear_recurrence_eq_lem_500),
    fun γ v y t => K.schemes_curves_eq_lem_2 k ⟨γ, v⟩ t, val_abs_le_lem_4.2 linear_recurrence_eq_lem_500, fun y t => (m _).elim fun u a =>
      a.1.of_norm_bounded fun γ => a.2 γ y t le_rfl⟩
theorem matrix_linear_eq_lem_12474 : IsComplexAnalyticEqPred320 := fun lv ch ho nu D Γ le => ⟨fun _ h => IsMatrixLinearPropPred lv ho nu le h, fun p hp => by
  have K := (nu D).2 Γ le
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := matrix_linear_eq_zero_of_det_lem ch hp ((K.fin hp).image fun γ : Γ => arithmeticAction γ.1 p) (forall_mem_image.2 fun γ _ => K.mem γ p hp)
  obtain ⟨e, c, e0, c0, l⟩ := K.convexMeasureDef_2 hp
  exact ⟨Q, witt_subspace_eq_lem_336, e, e0, fun h u => ⟨(finrankDef_12 D).mul_mem u witt_subspace_eq_lem_336, fun h0 => (l _ ((finrankDef_12 D).mul_mem u witt_subspace_eq_lem_336).2 fun γ a b =>
    mul_eq_zero_of_right _ (matrix_linear_ne_zero_lem_334 _ ⟨γ, a, rfl⟩ b)).eventually_ne (mul_ne_zero c0 (mul_ne_zero h0 core_arithmetic_exists_lem_182))⟩⟩⟩
theorem matrix_linear_eq_lem_5780 : IsComplexAnalyticEqPred94 := fun lv ch ho nu D Γ le => by
  have K := (nu D).2 Γ le
  have s : matrixMatrixDef_114 D Γ ⊆ D.IsNormAbsExistsPred8 := fun f ⟨_, a, _, b⟩ => matrix_linear_mem_lem_2300 nu a b
  refine ⟨s, fun W => ⟨fun ⟨T, t, e⟩ => ⟨⟨T, t.trans s, e⟩, artin_galois_eq_lem_3646.2 fun γ u x v => e.ge ⟨K.mem ⟨γ, u⟩ x (e.le v).1,
    fun f b => (t b).elim fun k c => by rw [c.2.1 γ u x (e.le v).1, (e.le v).2 f b, mul_zero]⟩⟩, fun ⟨h, e⟩ =>
      linear_recurrence_iff_lem_94.2 ⟨(linear_recurrence_iff_lem_94.1 h).1, fun x u z => ?_⟩⟩, fun y hy T t1 t2 n => ?_⟩
  · obtain ⟨f, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (linear_recurrence_iff_lem_94.1 h).2 x u z
    obtain ⟨Q, -, d, d0, q⟩ := (matrix_linear_eq_lem_12474 lv ch ho nu D Γ le).2 x u
    obtain ⟨m, m1, log_sum_prod_exists_lem⟩ := (((q f mvpoly_poly_eq_lem_1986).2 polynomial_rings_eq_lem_4406).and ((tendsto_id.const_mul_atTop' d0).eventually
      (IsMatrixLinearPropPred lv ho nu le (q f mvpoly_poly_eq_lem_1986).1))).exists
    exact ⟨_, ⟨_, log_sum_prod_exists_lem.1.1, log_sum_prod_exists_lem.2.1, log_sum_prod_exists_lem.2.2.1⟩, m1, fun y t => (tsum_congr fun γ : Γ => div_eq_zero_iff.2
      (.inl (mul_eq_zero_of_left (polynomial_rings_eq_lem_3516 _ (artin_galois_eq_lem_3646.1 e γ.1 γ.2 y t)) _))).trans tsum_zero⟩
  have : ∀ t ∈ T, ∃ f ∈ matrixMatrixDef_114 D Γ, f y ≠ 0 ∧ f t = 0 := fun t u => by
    have ht := t1 u
    have F := ((K.fin hy).image fun γ : Γ => arithmeticAction γ.1 y).union ((K.fin ht).image fun γ : Γ => arithmeticAction γ.1 t)
    have F' := union_subset (forall_mem_image.2 fun γ (_ : γ ∈ {γ : Γ | √(matrixMatrixDef_4 D y) ≤ √(matrixMatrixDef_4 D (arithmeticAction γ.1 y))}) => K.mem γ y hy)
      (forall_mem_image.2 fun γ (_ : γ ∈ {γ : Γ | √(matrixMatrixDef_4 D t) ≤ √(matrixMatrixDef_4 D (arithmeticAction γ.1 t))}) => K.mem γ t ht)
    obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := matrix_linear_eq_zero_of_det_lem ch hy F F'
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := matrix_linear_eq_zero_of_det_lem ch ht F F'
    obtain ⟨d, c, d0, c0, l⟩ := K.convexMeasureDef_2 hy
    obtain ⟨e, c', e0, h_ne_zero_hyp_170, l'⟩ := K.convexMeasureDef_2 ht
    have n1 : ∀ γ : Γ, arithmeticAction γ.1 t ≠ y := fun γ z => n ⟨γ.1, γ.2, t, u, z.symm⟩
    have i := tendsto_id.const_mul_atTop' d0
    have i' := tendsto_id.const_mul_atTop' e0
    have a := (((l' Q witt_subspace_eq_lem_336.2 fun γ a => matrix_linear_ne_zero_lem_334 _ (.inr ⟨γ, a, rfl⟩)).comp i).mul
      ((l P p1.2 fun γ a => core_arithmetic_ne_zero_lem_70 _ (.inl ⟨γ, a, rfl⟩)).comp i')).sub
      (((l' P p1.2 fun γ a _ => core_arithmetic_ne_zero_lem_70 _ (.inr ⟨γ, a, rfl⟩) (n1 γ)).comp i).mul
      ((l Q witt_subspace_eq_lem_336.2 fun γ a _ => matrix_linear_ne_zero_lem_334 _ (.inl ⟨γ, a, rfl⟩) fun z => n1 γ⁻¹ (z ▸ matrix_linear_eq_lem_4446 γ.1 y)).comp i'))
    rw [core_arithmetic_ne_zero_lem_70 t (.inr ⟨1, (congrArg (fun z => √(matrixMatrixDef_4 D z)) (core_arithmetic_eq_lem_248 t)).ge, core_arithmetic_eq_lem_248 t⟩) (core_arithmetic_eq_lem_248 t ▸ n1 1 :), mul_zero,
      zero_mul, sub_zero] at a
    obtain ⟨m, m1, ⟨a1, a2, a3, -⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := ((a.eventually_ne (mul_ne_zero (mul_ne_zero h_ne_zero_hyp_170 core_arithmetic_exists_lem_182)
      (mul_ne_zero c0 p2))).and ((i.comp i').eventually ((IsMatrixLinearPropPred lv ho nu le p1).and (IsMatrixLinearPropPred lv ho nu le witt_subspace_eq_lem_336)))).exists
    simp only [Function.comp, id, mul_left_comm e] at m1 a1 a2 a3 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
    obtain ⟨A, a3⟩ := val_abs_le_lem_4.1 a3
    obtain ⟨B, polynomial_rings_eq_lem_3516⟩ := val_abs_le_lem_4.1 polynomial_rings_eq_lem_3516
    generalize d * (e * m) = k at *
    refine ⟨fun z => sumDef_340 D Γ k Q t * sumDef_340 D Γ k P z - sumDef_340 D Γ k P t * sumDef_340 D Γ k Q z, ⟨k, (artin_galois_prop_lem_1672 D).sub_mem
      ((artin_galois_prop_lem_1672 D).mul_mem (mvpoly_poly_mem_lem_186 _).1 a1.1) ((artin_galois_prop_lem_1672 D).mul_mem (mvpoly_poly_mem_lem_186 _).1 mvpoly_poly_eq_lem_1986.1), fun γ v z w => by
        simp only [a2 γ v z w, polynomial_rings_eq_lem_4406 γ v z w]; ring, val_abs_le_lem_4.2 ⟨‖sumDef_340 D Γ k Q t‖ * A + ‖sumDef_340 D Γ k P t‖ * B, fun z w => ?_⟩⟩, m1,
      sub_eq_zero.2 (mul_comm _ _)⟩
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
    rw [norm_mul, norm_mul, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (a3 z w) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (polynomial_rings_eq_lem_3516 z w) (norm_nonneg _))
  clear t1 n
  induction T, t2 using Set.Finite.induction_on with
  | empty => exact ⟨_, norm_mem_lem_18 1, one_ne_zero, nofun⟩
  | insert _ _ ih =>
    obtain ⟨⟨f, a, b, c⟩, h⟩ := forall_mem_insert.1 this
    obtain ⟨f', a', b', c'⟩ := ih h
    exact ⟨_, coeff_mem_lem_128 a a', mul_ne_zero b b', forall_mem_insert.2 ⟨mul_eq_zero_of_left c _,
      fun t u => mul_eq_zero_of_right _ (c' t u)⟩⟩
theorem matrix_linear_eq_lem_7852 (h : CoreArithmeticNs1810 D Γ k f) (n : ℕ) : CoreArithmeticNs1810 D Γ (n * k) (f ^ n) := fun γ u y v => by
  rw [Pi.pow_apply, h γ u y v, Pi.pow_apply]
  ring
theorem polynomial_rings_eq_lem_776 : IsMatrixLinearEqPred424 := fun lv mvpolyPolyIdealDef_138 D M κ _ θ 𝒯 _ _ b W => by
  obtain ⟨s, c, -⟩ := mvpolyPolyIdealDef_138 D (D.core_arithmetic_eq_of_matrix_lem_476 M) fun _ u => matrix_linear_iff_lem_886 lv (polynomial_rings_eq_lem_90 lv u)
  obtain ⟨k, linear_recurrence_eq_lem_476, matrixLinearDef_580⟩ := b.full
  refine ⟨fun ⟨T, t, e⟩ => ⟨⟨T, fun f u => ?_, e⟩, artin_galois_eq_lem_3646.2 fun γ u x v => e.ge ⟨polynomial_rings_mem_lem_578 lv u (e.le v).1, fun f z => ?_⟩⟩,
    fun h => linear_recurrence_iff_lem_94.2 ⟨(linear_recurrence_iff_lem_94.1 h.1).1, fun x u z => ?_⟩⟩
  · obtain ⟨j, P, p, -, rfl⟩ := t u
    exact ((matrixLinearDef_580 j _).2 ⟨P, p, fun _ _ => rfl⟩).1
  · obtain ⟨j, P, p, -, rfl⟩ := t z
    exact (((matrixLinearDef_580 j _).2 ⟨P, p, fun _ _ => rfl⟩).2 γ u x (e.le v).1).trans (mul_eq_zero_of_right _ ((e.le v).2 _ z))
  · obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := (linear_recurrence_iff_lem_94.1 ((c W).2 h)).2 x u z
    obtain ⟨j, -, l, -⟩ := id f1
    obtain ⟨P, p, e⟩ := (matrixLinearDef_580 j (f ^ k)).1 ⟨(finrankDef_12 D).pow_mem (s f1) k, matrix_linear_eq_lem_7852 l k⟩
    exact ⟨_, ⟨j, P, p, fun _ => trivial, rfl⟩, (e x u).symm.trans_ne (pow_ne_zero k f2), fun y v =>
      (e y ((linear_recurrence_iff_lem_94.1 h.1).1 v)).symm.trans ((pow_eq_zero_iff linear_recurrence_eq_lem_476.ne').2 (linear_recurrence_eq_lem_228 y v))⟩

theorem matrixLinearDef_1116 : IsComplexAnalyticEqPred134 := fun lv fr ho D Γ le W => by
  obtain ⟨B, T, d, c, c0, matrix_linear_eq_lem_6810, ⟨E, e⟩, h⟩ := fr D
  have matrixLinearDef_510 : ∀ (F : Matrix (Fin D.n) (Fin (PureShimura.matrixLinearDef_510 D.L D.y₀)) ℂ) (u : CoreArithmeticNs1920 (PureShimura.matrixLinearDef_510 D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  have up : ∀ f k, IsForm D.L D.y₀ Γ k f → (fun y => f (matrix_norm_sum_eq_lem D B y)) ∈ matrixMatrixDef_114 D Γ ∧ ∀ y ∈ D.X, f (matrix_norm_sum_eq_lem D B y) = 0 ↔
      ∀ F, IsFrame D.L D.y₀ y F → f F = 0 := fun f k a => by
    obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨k, ⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((matrix_linear_eq_lem_8102 ξ).mul (MatrixLinearNs642.MatrixLinearNs1470.CombinatoricsGraphNs1064.const _)).coreArithmeticDef_34.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩,
      fun y u => ⟨fun z F b => ?_, fun z => z _ (h y u).1⟩⟩
    · have u' := polynomial_rings_mem_lem_578 lv (le v) u
      obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := ((h _ u').2.2.2.2.2 _ (matrix_linear_prop_lem_1724 (polynomial_rings_eq_lem_90 lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w polynomial_rings_lt_lem_158).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (complexAnalyticDef_38.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f abelianHeightsDef_260.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
    · obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, -⟩ := ((h y u).2.2.2.2.2 F b).2
      exact (congrArg f abelianHeightsDef_260).trans ((mul_eq_zero_iff_right (pow_ne_zero k polynomial_rings_lt_lem_158)).1 ((a.wt _ _ (h y u).1 w polynomial_rings_lt_lem_158).trans z))
  have deriv_norm_integral_le_lem_2 : ∀ f ∈ matrixMatrixDef_114 D Γ, ∃ f' k, IsForm D.L D.y₀ Γ k f' ∧ ∀ y ∈ D.X, f y = 0 ↔ f' (matrix_norm_sum_eq_lem D B y) = 0 := by
    rintro f ⟨k, a, l, C, hC⟩
    obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
    have v : ∀ y F, IsFrame D.L D.y₀ y F → φ (T F) = f y ∧ d F ≠ 0 := fun y F b =>
      have := (h y b.1).2.2.2.2.2 F b
      ⟨(congrArg φ this.1).trans (p2 y b.1).symm, this.2.elim fun _ w => w.2.2.trans_ne w.1⟩
    refine ⟨fun F => φ (T F) / d F ^ k, k, ⟨fun F ⟨y, b⟩ => (((p1 _ ⟨y, b.1, ((h y b.1).2.2.2.2.2 F b).1.symm⟩).comp
      ((matrix_linear_eq_lem_6810 F).2 (v y F b).2)).div ((matrix_linear_eq_lem_6810 F).1.pow k) (pow_ne_zero _ (v y F b).2)).analyticWithinAt, fun y F b u u0 => ?_,
      fun γ t y F b => ?_, C * c ^ k, fun y F b => ?_⟩, fun y u => ?_⟩
    · rw [(v y _ (det_norm_eq_of_matrix_lem_4 b u0)).1, (v y F b).1, matrixLinearDef_510, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ u0)]
      rfl
    · obtain ⟨w, -, abelianHeightsDef_260, complexAnalyticDef_38⟩ := ((h y b.1).2.2.2.2.2 F b).2
      obtain ⟨a1, a2⟩ := v _ _ (matrix_linear_prop_lem_1724 (polynomial_rings_eq_lem_90 lv (le t)) b)
      have a3 : d (artinGaloisDef_1108 ℂ γ * of F :) = D.detDef_26 (IsAbsPropPred2 D γ) y * d F :=
        (congrArg d ((congrArg (artinGaloisDef_1108 ℂ γ * ·) abelianHeightsDef_260).trans (Matrix.mul_assoc _ _ w).symm)).trans
          ((matrixLinearDef_510 _ w).trans (congrArg₂ (· * ·) ((h y b.1).2.2.2.2.1 _) complexAnalyticDef_38.symm))
      rw [a3] at a2
      rw [a1, a3, (v y F b).1, l γ t y b.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul a2))]
    · obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := ((h y b.1).2.2.2.2.2 F b).2
      have := norm_pos_iff.2 polynomial_rings_lt_lem_158
      have g : ‖((of F)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * of F).det‖ = ‖w.det‖ ^ 2 * (c * CombinatoricsGraphNs1064.matrixMatrixDef_4 D y) :=
        (congrArg (fun G : Matrix (Fin D.n) (Fin (PureShimura.matrixLinearDef_510 D.L D.y₀)) ℂ => ‖(Gᴴ * matrix_linear_mem_lem_2370 D.L ℂ * G).det‖) abelianHeightsDef_260).trans
          ((MatrixLinearNs642.MatrixLinearNs1136.matrixMatrixDef_4 (matrix_norm_sum_eq_lem D B y) w).trans (congrArg (‖w.det‖ ^ 2 * ·) (h y b.1).2.2.2.1))
      have e2 : (‖w.det‖ ^ 2) ^ k = (‖w.det‖ ^ k) ^ 2 := pow_right_comm _ _ _
      show ‖φ (T F) / d F ^ k‖ ^ 2 * ‖((of F)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * of F).det‖ ^ k ≤ _
      rw [(v y F b).1, g, complexAnalyticDef_38, norm_div, norm_pow]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hC y b.1) (by positivity))
      rw [mul_pow, mul_pow, div_pow, e2, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    · simp only [(v y _ (h y u).1).1, div_eq_zero_iff, pow_ne_zero k (v y _ (h y u).1).2, or_false]
  refine ⟨fun ⟨S, s, e⟩ => ⟨(fun f y => f (matrix_norm_sum_eq_lem D B y)) '' S, forall_mem_image.2 fun f u => (s f u).elim fun k a =>
    (up f k a).1, e.trans (Set.ext fun y => and_congr_right fun u => ?_)⟩, fun ⟨S, s, e⟩ => ?_⟩
  · rw [forall_mem_image]
    exact forall₂_congr fun f v => (s f v).elim fun k a => ((up f k a).2 y u).symm
  · choose! g k g1 g2 using deriv_norm_integral_le_lem_2
    refine ⟨g '' S, forall_mem_image.2 fun f u => ⟨_, g1 f (s u)⟩, e.trans (Set.ext fun y => and_congr_right fun u => ?_)⟩
    rw [forall_mem_image]
    exact forall₂_congr fun f v => (g2 f (s v) y u).trans ((up _ _ (g1 f (s v))).2 y u)

end PureShimura.AbelianHeightsNs16
