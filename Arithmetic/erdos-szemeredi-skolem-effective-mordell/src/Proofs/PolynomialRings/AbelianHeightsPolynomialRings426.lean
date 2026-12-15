module
public import Proofs.PolynomialRings.AbelianHeightsMatrixStruct6
public import Proofs.CombinatoricsGraph.AbelianHeightsExpNormEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private def polynomialRingsDef_426 (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) : Fin g → ℚ :=
  fun j => (n j : ℚ) + ((c.1 j : ℕ) : ℚ) / M

private def matrixSumDef_26 (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ j, polynomialRingsDef_426 c n j * ((c.2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

private def matrixDef_86 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (x : MatrixStruct6 g M)
    (n : Fin g → ℤ) : ℂ :=
  ((Sum.elim (fun _ => (1 : ℚ))
      (fun p : CoreArithmeticNs3768 g M × Fin g => polynomialRingsDef_426 (polynomialRingsDef_840 x) n p.2) x : ℚ) :
      ℂ) *
    matrixSumDef_26 (polynomialRingsDef_840 x) n *
    matrixDef_388 (Matrix.of fun j k =>
        polynomialRingsDef_426 (polynomialRingsDef_840 x) n j * polynomialRingsDef_426 (polynomialRingsDef_840 x) n k)
      (if polynomialRingsDef_1232 x then polynomialRingsDef_426 (polynomialRingsDef_840 x) n else 0) τ z

private theorem sum_prod_mem_of_matrix_lem_2 {ι : Type} (t : Finset ι)
    (A : ι → Matrix (Fin g) (Fin g) ℚ) (v : ι → Fin g → ℚ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) :
    ∏ s ∈ t, matrixDef_388 (A s) (v s) τ z =
      matrixDef_388 (∑ s ∈ t, A s) (∑ s ∈ t, v s) τ z := by
  simp only [matrixDef_388, ← Complex.exp_sum]
  congr 1
  simp only [Matrix.sum_apply, Finset.sum_apply, Rat.cast_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

private theorem prod_eq_of_matrix_lem (m : MatrixStruct6 g M →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (n : PolynomialRingsStruct42 m → Fin g → ℤ) :
    ∏ s, matrixDef_86 τ z s.1 (n s) =
      (prodDef_162 n : ℂ) * matrixSumDef_34 n *
        matrixDef_388 (matrixDef_694 n) (sumDef_350 n) τ z := by
  simp only [matrixDef_86, Finset.prod_mul_distrib]
  rw [sum_prod_mem_of_matrix_lem_2]
  congr 2
  · rw [prodDef_162, Rat.cast_prod]
    rfl
  · simp only [matrixSumDef_34, matrixSumDef_26, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    push_cast
    rfl

private theorem polynomial_rings_prop_of_prod_lem_18 (x : MatrixStruct6 g M → ℂ) (m : MatrixStruct6 g M →₀ ℕ) :
    eval x (monomial m 1) = ∏ s : PolynomialRingsStruct42 m, x s.1 := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sigma]
  simp [Finset.prod_const]

private theorem norm_prod_eq_of_has_sum_lem {X : Type} (k : ℕ) :
    ∀ (f : Fin k → X → ℂ) (a : Fin k → ℂ), (∀ i, Summable fun x => ‖f i x‖) →
      (∀ i, HasSum (f i) (a i)) →
      Summable (fun n : Fin k → X => ‖∏ i, f i (n i)‖) ∧
        HasSum (fun n : Fin k → X => ∏ i, f i (n i)) (∏ i, a i) := by
  induction k with
  | zero =>
    intro f a _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, norm_one]
    exact ⟨Summable.of_finite, by simp⟩
  | succ k ih =>
    intro f a hs ha
    obtain ⟨hs', ha'⟩ := ih (fun i => f i.succ) (fun i => a i.succ)
      (fun i => hs i.succ) (fun i => ha i.succ)
    set G : (Fin k → X) → ℂ := fun n => ∏ i, f i.succ (n i) with hG
    have he : ∀ p : X × (Fin k → X),
        ∏ i, f i (Fin.consEquiv (fun _ => X) p i) = f 0 p.1 * G p.2 := by
      intro p
      rw [Fin.prod_univ_succ]
      rfl
    have hsn : Summable fun p : X × (Fin k → X) => ‖f 0 p.1 * G p.2‖ := (hs 0).mul_norm hs'
    have hm : HasSum (fun p : X × (Fin k → X) => f 0 p.1 * G p.2)
        (a 0 * ∏ i : Fin k, a i.succ) := by
      rw [← (ha 0).tsum_eq, ← ha'.tsum_eq, tsum_mul_tsum_of_summable_norm (hs 0) hs']
      exact hsn.of_norm.hasSum
    refine ⟨?_, ?_⟩
    · rw [← (Fin.consEquiv fun _ => X).summable_iff]
      exact hsn.congr fun p => by simp only [Function.comp_apply, he]
    · rw [← (Fin.consEquiv fun _ => X).hasSum_iff, Fin.prod_univ_succ]
      exact hm.congr_fun fun p => by simp only [Function.comp_apply, he]

private theorem has_sum_norm_prod_eq_lem {ι X : Type} [Fintype ι] (f : ι → X → ℂ) (a : ι → ℂ)
    (hs : ∀ i, Summable fun x => ‖f i x‖) (ha : ∀ i, HasSum (f i) (a i)) :
    Summable (fun n : ι → X => ‖∏ i, f i (n i)‖) ∧
      HasSum (fun n : ι → X => ∏ i, f i (n i)) (∏ i, a i) := by
  let e := Fintype.equivFin ι
  obtain ⟨hs', ha'⟩ := norm_prod_eq_of_has_sum_lem (Fintype.card ι) (fun j => f (e.symm j))
    (fun j => a (e.symm j)) (fun j => hs _) (fun j => ha _)
  let φ : (Fin (Fintype.card ι) → X) ≃ (ι → X) := (e.arrowCongr (Equiv.refl X)).symm
  have hφ : ∀ p, ∏ i, f i (φ p i) = ∏ j, f (e.symm j) (p j) := by
    intro p
    exact Fintype.prod_equiv e _ _ fun i => by simp [φ, Equiv.arrowCongr]
  refine ⟨?_, ?_⟩
  · rw [← φ.summable_iff]
    exact hs'.congr fun p => by simp only [Function.comp_apply, hφ]
  · rw [← φ.hasSum_iff, ← Fintype.prod_equiv e.symm (fun j => a (e.symm j)) a fun _ => rfl]
    exact ha'.congr_fun fun p => by simp only [Function.comp_apply, hφ]

private theorem has_sum_norm_sum_eq_lem {X Y : Type} (F c : X → ℂ) (E : Y → ℂ) (fr : X → Y)
    (hF : ∀ x, F x = c x * E (fr x)) (hs : Summable fun x => ‖F x‖) {a : ℂ} (ha : HasSum F a) :
    Summable (fun y => ‖(∑' x : {x // fr x = y}, c x) * E y‖) ∧
      HasSum (fun y => (∑' x : {x // fr x = y}, c x) * E y) a := by
  let e := Equiv.sigmaFiberEquiv fr
  have h_step_hyp_26934 : ∀ y, (∑' x : {x // fr x = y}, c x) * E y = ∑' x : {x // fr x = y}, F x := by
    intro y
    rw [← tsum_mul_right]
    exact tsum_congr fun x => by rw [hF, x.2]
  have hsF : Summable fun p => F (e p) := e.summable_iff.mpr hs.of_norm
  have hsN : Summable fun p => ‖F (e p)‖ := e.summable_iff.mpr hs
  refine ⟨?_, ?_⟩
  · have hN := (e.hasSum_iff.mpr hs.hasSum).sigma fun y => (hsN.sigma_factor y).hasSum
    refine hN.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
    rw [h_step_hyp_26934]
    exact norm_tsum_le_tsum_norm (hsN.sigma_factor y)
  · have hA := (e.hasSum_iff.mpr ha).sigma fun y => (hsF.sigma_factor y).hasSum
    refine hA.congr_fun fun y => ?_
    rw [h_step_hyp_26934]
    rfl

private def matrixDef_538 (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M

private def matrixDef_426 (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (c : CoreArithmeticNs3768 g M)
    (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
  Complex.exp (Real.pi * Complex.I * dotProduct u (Matrix.mulVec τ u) +
    2 * Real.pi * Complex.I * dotProduct u fun j => w j + ((c.2 j : ℕ) : ℂ) / M)

private theorem matrix_eq_lem_2992 (q : Fin g → ℚ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) :
    matrixDef_388 (Matrix.of fun j k => q j * q k) q τ w =
      matrixDef_738 τ w (fun j => (q j : ℝ)) := by
  simp only [matrixDef_388, matrixDef_738, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Complex.ofReal_ratCast, Rat.cast_mul]
  congr 1
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

private theorem polynomial_rings_eq_of_matrix_lem_46 (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    matrixDef_388 A 0 τ z = matrixDef_388 A v τ 0 := by
  simp [matrixDef_388]

private theorem matrix_eq_lem_2700 (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) :
    matrixSumDef_26 c n * matrixDef_388 (Matrix.of fun j k => polynomialRingsDef_426 c n j * polynomialRingsDef_426 c n k)
      (polynomialRingsDef_426 c n) τ w = matrixDef_426 τ w c n := by
  simp only [matrixSumDef_26, matrixDef_388, matrixDef_426, ← Complex.exp_add, dotProduct,
    Matrix.mulVec, Matrix.of_apply]
  congr 1
  push_cast [polynomialRingsDef_426]
  have h1 : ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) *
      ∑ y, τ x y * ((n y : ℂ) + ((c.1 y : ℕ) : ℂ) / M) =
      ∑ x, ∑ y, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * ((n y : ℂ) + ((c.1 y : ℕ) : ℂ) / M) *
        τ x y :=
    Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * (w x + ((c.2 x : ℕ) : ℂ) / M) =
      ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * ((c.2 x : ℕ) : ℂ) / M +
        ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * w x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2]
  ring

private theorem matrix_norm_eq_lem (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) : ‖matrixSumDef_26 c n‖ = 1 := by
  rw [matrixSumDef_26, Complex.norm_exp]
  simp

private theorem norm_eq_of_matrix_lem_20 (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ)
    (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) :
    ‖matrixDef_426 τ w c n‖ = ‖matrixDef_738 τ w (matrixDef_538 c n)‖ := by
  rw [← matrix_eq_lem_2700, norm_mul, matrix_norm_eq_lem, one_mul, matrix_eq_lem_2992]
  congr 3
  funext j
  simp [polynomialRingsDef_426, matrixDef_538]

private theorem norm_eq_of_matrix_lem_10 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (s : Multiset (Fin g)) (w : Fin g → ℂ) (c : CoreArithmeticNs3768 g M) :
    Summable fun n => ‖matrixDef_272 s (matrixDef_538 c n) * matrixDef_426 τ w c n‖ := by
  refine (norm_eq_of_matrix_lem_6 s hτ (fun j => ((c.1 j : ℕ) : ℝ) / M) w).congr fun n => ?_
  rw [norm_mul, norm_mul, norm_eq_of_matrix_lem_20]
  rfl

section

open Matrix Real

private def contSumDef_10 (u : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, u j • ContinuousLinearMap.proj j

private lemma norm_sum_le_lem_98 (u v : Fin g → ℂ) : contSumDef_10 u v = u ⬝ᵥ v := by
  simp [contSumDef_10, dotProduct]

private lemma cont_matrix_norm_le_lem (u : Fin g → ℂ) : ‖contSumDef_10 u‖ ≤ ∑ j, ‖u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  rw [norm_sum_le_lem_98, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)

private def matrixDef_548 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  Complex.exp (π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j))

private lemma sum_eq_of_matrix_lem_118 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ) (z : Fin g → ℂ) :
    (π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
      2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j)).re =
      -π * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * π * ∑ j, u j * (z j).im := by
  simp [dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma exp_norm_le_of_matrix_lem_28 (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖matrixDef_548 τ u b z‖ ≤
      Real.exp (-(π * lam) * ∑ j, u j ^ 2 + 2 * π * R * ∑ j, |u j|) := by
  rw [matrixDef_548, Complex.norm_exp, sum_eq_of_matrix_lem_118]
  refine Real.exp_le_exp.mpr ?_
  have h_abs_hyp_36 : ∀ j, -(u j * (z j).im) ≤ R * |u j| := fun j => by
    calc -(u j * (z j).im) ≤ |u j * (z j).im| := neg_le_abs _
      _ = |u j| * |(z j).im| := abs_mul _ _
      _ ≤ |u j| * R := mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = R * |u j| := mul_comm _ _
  have h1 : -∑ j, u j * (z j).im ≤ R * ∑ j, |u j| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => h_abs_hyp_36 j
  have h3 := mul_le_mul_of_nonneg_left (hq u) pi_pos.le
  nlinarith [pi_pos]

private lemma matrix_linear_eq_of_matrix_lem_250 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) :
    HasFDerivAt (matrixDef_548 τ u b)
      (matrixDef_548 τ u b z • ((2 * π * Complex.I) • contSumDef_10 fun j => (u j : ℂ))) z := by
  have he : matrixDef_548 τ u b = fun x => Complex.exp ((π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (u j : ℂ)) + 2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ
        fun j => (b j : ℂ))) + ((2 * π * Complex.I) • contSumDef_10 fun j => (u j : ℂ)) x) := by
    funext x
    simp only [matrixDef_548, _root_.smul_apply, norm_sum_le_lem_98, smul_eq_mul,
      dotProduct, mul_add, Finset.sum_add_distrib]
    ring_nf
  rw [he]
  exact (((2 * π * Complex.I) • contSumDef_10 fun j => (u j : ℂ)).hasFDerivAt.const_add _).cexp

private lemma exp_abs_sum_le_lem_2 (u : Fin g → ℝ) (j : Fin g) : |u j| ≤ Real.exp (∑ k, |u k|) := by
  have := Finset.single_le_sum (f := fun k => |u k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  linarith [Real.add_one_le_exp (∑ k, |u k|)]

private lemma exp_norm_le_of_matrix_lem_26 (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖matrixDef_548 τ u b z • ((2 * π * Complex.I) • contSumDef_10 fun j => (u j : ℂ))‖ ≤
      2 * π * Real.exp (-(π * lam) * ∑ j, u j ^ 2 + (2 * π * R + 1) * ∑ j, |u j|) := by
  have hT := exp_norm_le_of_matrix_lem_28 τ hq u b z hz
  have hL : ‖contSumDef_10 fun j => (u j : ℂ)‖ ≤ Real.exp (∑ j, |u j|) := by
    refine (cont_matrix_norm_le_lem _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp (∑ j, |u j|)]
  have h2π : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos pi_pos]
  rw [norm_smul, norm_smul, h2π]
  calc ‖matrixDef_548 τ u b z‖ * (2 * π * ‖contSumDef_10 fun j => (u j : ℂ)‖)
      ≤ Real.exp (-(π * lam) * ∑ j, u j ^ 2 + 2 * π * R * ∑ j, |u j|) *
          (2 * π * Real.exp (∑ j, |u j|)) := by
        gcongr
    _ = 2 * π * Real.exp (-(π * lam) * ∑ j, u j ^ 2 + (2 * π * R + 1) * ∑ j, |u j|) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

private theorem norm_eq_of_matrix_lem_32 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (z : Fin g → ℂ)
    (c : CoreArithmeticNs3768 g M) (j : Fin g) :
    Summable (fun n : Fin g → ℤ => ‖((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) *
        Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => z j + ((c.2 j : ℕ) : ℂ) / M))‖) ∧
      HasSum (fun n : Fin g → ℤ => ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) *
        Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => z j + ((c.2 j : ℕ) : ℂ) / M)))
        (matrixDef_652 M τ z c j) := by
  obtain ⟨lam, val_fld_4140, hq⟩ := Siegel.sum_le_of_matrix_lem_22 hτ
  let shift : Fin g → ℝ := fun j => ((c.2 j : ℕ) : ℝ) / M
  let idx : (Fin g → ℤ) → Fin g → ℝ := fun n j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M
  have h_abs_hyp_36 : ∀ n w, Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => w j + ((c.2 j : ℕ) : ℂ) / M)) = matrixDef_548 τ (idx n) shift w := by
    intro n w
    simp only [matrixDef_548, idx, shift]
    push_cast
    rfl
  have h_step_hyp_44462 : ∀ n : Fin g → ℤ, ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = (idx n j : ℂ) := by
    intro n
    simp only [idx]
    push_cast
    rfl
  simp only [h_abs_hyp_36, h_step_hyp_44462]
  have hθ : (fun w => matrixDef_362 M τ w c) =
      fun w => ∑' n, matrixDef_548 τ (idx n) shift w := by
    funext w
    rw [matrixDef_362]
    exact tsum_congr fun n => h_abs_hyp_36 n w
  obtain ⟨R, h_eq_hyp_7114⟩ : ∃ R : ℝ, R = ‖z‖ + 1 := ⟨_, rfl⟩
  have hR : 0 ≤ R := by rw [h_eq_hyp_7114]; positivity
  have mvpoly_poly_tot_deg_le_lem_206 : Summable fun n : Fin g → ℤ =>
      Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
    refine (exp_abs_sum_eq_lem_4 0 (mul_pos pi_pos val_fld_4140) one_ne_zero (2 * π * R + 1)
      fun j => ((c.1 j : ℕ) : ℝ) / M).congr fun n => ?_
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, idx]
    congr 3 <;> exact Finset.sum_congr rfl fun j _ => by ring_nf
  have hball : ∀ x ∈ Metric.ball z 1, ∀ j, |(x j).im| ≤ R := by
    intro x hx j
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc |(x j).im| ≤ ‖x j‖ := Complex.abs_im_le_norm _
      _ ≤ ‖x‖ := norm_le_pi_norm x j
      _ ≤ ‖z‖ + ‖x - z‖ := norm_le_norm_add_norm_sub' x z
      _ ≤ R := by rw [h_eq_hyp_7114]; linarith
  have hz : z ∈ Metric.ball z 1 := Metric.mem_ball_self one_pos
  have hnorm : ∀ n, ‖matrixDef_548 τ (idx n) shift z‖ ≤
      Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
    intro n
    refine (exp_norm_le_of_matrix_lem_28 τ hq (idx n) shift z (hball z hz)).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ ∑ j, |idx n j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    nlinarith
  have core_arithmetic_eq_zero_lem_46 : Summable fun n => matrixDef_548 τ (idx n) shift z :=
    (mvpoly_poly_tot_deg_le_lem_206.of_nonneg_of_le (fun n => norm_nonneg _) hnorm).of_norm
  have hD := hasFDerivAt_tsum_of_isPreconnected (mvpoly_poly_tot_deg_le_lem_206.mul_left (2 * π)) Metric.isOpen_ball
    (convex_ball z 1).isPreconnected
    (fun n x _ => matrix_linear_eq_of_matrix_lem_250 τ (idx n) shift x)
    (fun n x hx => exp_norm_le_of_matrix_lem_26 τ hq _ _ x (hball x hx)) hz core_arithmetic_eq_zero_lem_46 hz
  have h_eq_hyp_5872 : Summable fun n =>
      matrixDef_548 τ (idx n) shift z •
        ((2 * π * Complex.I) • contSumDef_10 fun j => (idx n j : ℂ)) :=
    Summable.of_norm_bounded (mvpoly_poly_tot_deg_le_lem_206.mul_left (2 * π))
      fun n => exp_norm_le_of_matrix_lem_26 τ hq _ _ z (hball z hz)
  have hA := (h_eq_hyp_5872.hasSum.mapL (ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1))).div_const
    (2 * π * Complex.I)
  have h_ne_zero_hyp_2014 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [pi_ne_zero]
  refine ⟨?_, ?_⟩
  · refine (mvpoly_poly_tot_deg_le_lem_206.mul_left 1).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
    calc |idx n j| * ‖matrixDef_548 τ (idx n) shift z‖
        ≤ Real.exp (∑ k, |idx n k|) *
          Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + 2 * π * R * ∑ j, |idx n j|) :=
          mul_le_mul (exp_abs_sum_le_lem_2 _ j) (exp_norm_le_of_matrix_lem_28 τ hq _ _ z (hball z hz))
            (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
          rw [← Real.exp_add]
          ring_nf
  · rw [matrixDef_652, hθ, hD.fderiv]
    refine hA.congr_fun fun n => ?_
    simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_eq_mul,
      norm_sum_le_lem_98, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp

end

private theorem has_sum_norm_eq_of_matrix_lem_4 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (z : Fin g → ℂ)
    (x : MatrixStruct6 g M) :
    Summable (fun n => ‖matrixDef_86 τ z x n‖) ∧ HasSum (matrixDef_86 τ z x) (matrixDef_202 M τ z x) := by
  rcases x with (c | c) | ⟨c, j⟩
  · have ht : ∀ n, matrixDef_86 τ z (Sum.inl (Sum.inl c)) n = matrixDef_426 τ 0 c n := by
      intro n
      simp only [matrixDef_86, polynomialRingsDef_1232, polynomialRingsDef_840, Sum.elim_inl, id_eq,
        Rat.cast_one, one_mul, Bool.false_eq_true, ite_false]
      rw [polynomial_rings_eq_of_matrix_lem_46 _ (polynomialRingsDef_426 c n), matrix_eq_lem_2700]
    have hs : Summable fun n => ‖matrixDef_426 τ 0 c n‖ := by
      simpa [matrixDef_272] using norm_eq_of_matrix_lem_10 hτ 0 0 c
    have core_arithmetic_eq_lem_15176 : matrixDef_202 M τ z (Sum.inl (Sum.inl c)) = ∑' n, matrixDef_426 τ 0 c n := rfl
    rw [core_arithmetic_eq_lem_15176, show matrixDef_86 τ z (Sum.inl (Sum.inl c)) = matrixDef_426 τ 0 c from funext ht]
    exact ⟨hs, hs.of_norm.hasSum⟩
  · have ht : ∀ n, matrixDef_86 τ z (Sum.inl (Sum.inr c)) n = matrixDef_426 τ z c n := by
      intro n
      simp only [matrixDef_86, polynomialRingsDef_1232, polynomialRingsDef_840, Sum.elim_inl, Sum.elim_inr,
        id_eq, Rat.cast_one, one_mul, ite_true]
      rw [matrix_eq_lem_2700]
    have hs : Summable fun n => ‖matrixDef_426 τ z c n‖ := by
      simpa [matrixDef_272] using norm_eq_of_matrix_lem_10 hτ 0 z c
    have core_arithmetic_eq_lem_15176 : matrixDef_202 M τ z (Sum.inl (Sum.inr c)) = ∑' n, matrixDef_426 τ z c n := rfl
    rw [core_arithmetic_eq_lem_15176, show matrixDef_86 τ z (Sum.inl (Sum.inr c)) = matrixDef_426 τ z c from funext ht]
    exact ⟨hs, hs.of_norm.hasSum⟩
  · have ht : ∀ n, matrixDef_86 τ z (Sum.inr (c, j)) n =
        ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) * matrixDef_426 τ z c n := by
      intro n
      simp only [matrixDef_86, polynomialRingsDef_1232, polynomialRingsDef_840, Sum.elim_inr, ite_true]
      rw [mul_assoc, matrix_eq_lem_2700]
      congr 1
      push_cast [polynomialRingsDef_426]
      rfl
    obtain ⟨h1, h2⟩ := norm_eq_of_matrix_lem_32 hτ z c j
    show _ ∧ HasSum _ (matrixDef_652 M τ z c j)
    refine ⟨h1.congr fun n => ?_, h2.congr_fun fun n => ?_⟩
    · rw [ht]
      rfl
    · rw [ht]
      rfl

private theorem has_sum_norm_eq_of_matrix_lem {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (z : Fin g → ℂ)
    (m : MatrixStruct6 g M →₀ ℕ) :
    Summable (fun n : PolynomialRingsStruct42 m → Fin g → ℤ =>
        ‖(prodDef_162 n : ℂ) * matrixSumDef_34 n *
          matrixDef_388 (matrixDef_694 n) (sumDef_350 n) τ z‖) ∧
      HasSum (fun n : PolynomialRingsStruct42 m → Fin g → ℤ =>
          (prodDef_162 n : ℂ) * matrixSumDef_34 n *
            matrixDef_388 (matrixDef_694 n) (sumDef_350 n) τ z)
        (eval (matrixDef_202 M τ z) (monomial m 1)) := by
  obtain ⟨hs, ha⟩ := has_sum_norm_prod_eq_lem (fun s : PolynomialRingsStruct42 m => matrixDef_86 τ z s.1)
    (fun s => matrixDef_202 M τ z s.1) (fun s => (has_sum_norm_eq_of_matrix_lem_4 hτ z s.1).1)
    (fun s => (has_sum_norm_eq_of_matrix_lem_4 hτ z s.1).2)
  rw [polynomial_rings_prop_of_prod_lem_18]
  simp only [prod_eq_of_matrix_lem] at hs ha
  exact ⟨hs, ha⟩

private theorem matrix_has_sum_norm_eq_lem_2 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (z : Fin g → ℂ)
    (m : MatrixStruct6 g M →₀ ℕ) :
    Summable (fun MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖matrixDef_720 m MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z‖) ∧
      HasSum (fun MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          matrixDef_720 m MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z)
        (eval (matrixDef_202 M τ z) (monomial m 1)) := by
  obtain ⟨hs, ha⟩ := has_sum_norm_eq_of_matrix_lem hτ z m
  have hc : ∀ MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ), matrixDef_720 m MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 =
      ∑' n : {n : PolynomialRingsStruct42 m → Fin g → ℤ // (matrixDef_694 n, sumDef_350 n) = MatrixLinearOneNs2},
        (prodDef_162 n.1 : ℂ) * matrixSumDef_34 n.1 := by
    intro MatrixLinearOneNs2
    rw [matrixDef_720]
    exact (Equiv.tsum_eq (Equiv.subtypeEquivRight fun n => by
      rw [Prod.ext_iff]) (fun n => (prodDef_162 n.1 : ℂ) * matrixSumDef_34 n.1)).symm
  have key := has_sum_norm_sum_eq_lem
    (fun n : PolynomialRingsStruct42 m → Fin g → ℤ => (prodDef_162 n : ℂ) * matrixSumDef_34 n *
      matrixDef_388 (matrixDef_694 n) (sumDef_350 n) τ z)
    (fun n => (prodDef_162 n : ℂ) * matrixSumDef_34 n)
    (fun MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) => matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z)
    (fun n => (matrixDef_694 n, sumDef_350 n)) (fun _ => rfl) hs ha
  simp only [hc]
  exact key

theorem matrix_supp_coeff_mem_lem : IsMvpolyPolyMatrixLtPred6 g M := by
  intro _ Q τ z hτ
  have hQ : ∀ MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      mvpolyPolyDef_1172 Q MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z =
        ∑ m ∈ Q.support, Q.coeff m *
          (matrixDef_720 m MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z) := by
    intro MatrixLinearOneNs2
    simp only [mvpolyPolyDef_1172, Finset.sum_mul, mul_assoc]
  have core_arithmetic_eq_lem_15176 : eval (matrixDef_202 M τ z) Q =
      ∑ m ∈ Q.support, Q.coeff m * eval (matrixDef_202 M τ z) (monomial m 1) := by
    conv_lhs => rw [Q.as_sum]
    simp only [map_sum, eval_monomial, one_mul]
  simp only [hQ, core_arithmetic_eq_lem_15176]
  refine ⟨?_, hasSum_sum fun m _ => (matrix_has_sum_norm_eq_lem_2 hτ z m).2.mul_left _⟩
  refine (summable_sum (s := Q.support)
    fun m _ => ((matrix_has_sum_norm_eq_lem_2 hτ z m).1.mul_left ‖Q.coeff m‖)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun MatrixLinearOneNs2 => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]

end Arithmetic2.AbelianHeights
