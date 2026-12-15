import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Proofs.WittSubspace.TorusFourierNs22MatrixStruct42

namespace ExplicitBounds.TorusFourierNs22

open Complex Matrix Topology Filter

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

theorem matrix_linear_eq_lem_13108 (s t : ℂ) : wittSubspaceDef_304 (s + t) = wittSubspaceDef_304 s * wittSubspaceDef_304 t := by
  unfold wittSubspaceDef_304; rw [mul_add, exp_add]

theorem matrix_linear_ne_zero_lem_794 : wittSubspaceDef_304 0 = 1 := by simp [wittSubspaceDef_304]

theorem matrix_linear_ne_zero_lem_250 (t : ℂ) : wittSubspaceDef_304 t ≠ 0 := exp_ne_zero _

theorem matrix_linear_eq_lem_10804 (N : ℤ) : wittSubspaceDef_304 N = (-1 : ℂ) ^ N := by
  unfold wittSubspaceDef_304; rw [mul_comm, exp_int_mul, exp_pi_mul_I]

theorem sum_prod_mem_lem_124 (N : ℤ) : wittSubspaceDef_304 (2 * N) = 1 := by
  unfold wittSubspaceDef_304
  rw [← exp_int_mul_two_pi_mul_I N]; congr 1; ring

theorem sum_prod_mem_lem_238 {α : Type} (s : Finset α) (t : α → ℂ) :
    wittSubspaceDef_304 (∑ i ∈ s, t i) = ∏ i ∈ s, wittSubspaceDef_304 (t i) := by
  unfold wittSubspaceDef_304; rw [Finset.mul_sum, exp_sum]

theorem diff_exp_norm_eq_lem (t : ℂ) : ‖wittSubspaceDef_304 t‖ = Real.exp (-(Real.pi * t.im)) := by
  unfold wittSubspaceDef_304; rw [norm_exp]; congr 1; simp

theorem diff_eq_lem_22 : Differentiable ℂ wittSubspaceDef_304 := by
  unfold wittSubspaceDef_304; fun_prop

omit [Fintype n] [DecidableEq n] in
theorem matrix_linear_eq_lem_12696 (a b : n → ℝ) :
    matrixDef_856 (a + b) = matrixDef_856 a + matrixDef_856 b := by
  funext i; simp [matrixDef_856]

omit [Fintype n] [DecidableEq n] in
theorem matrix_linear_eq_lem_2420 (a : n → ℝ) : matrixDef_856 (-a) = -matrixDef_856 a := by
  funext i; simp [matrixDef_856]

omit [Fintype n] [DecidableEq n] in
theorem matrix_linear_eq_lem_13950 (c : ℝ) (a : n → ℝ) :
    matrixDef_856 (c • a) = (c : ℂ) • matrixDef_856 a := by
  funext i; simp [matrixDef_856]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_8152 (a b : n → ℝ) :
    matrixDef_856 a ⬝ᵥ matrixDef_856 b = ((a ⬝ᵥ b : ℝ) : ℂ) := by
  simp [matrixDef_856, dotProduct]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_7166 (a b : MatrixStruct42 n) :
    matrixDef_640 Ω (a + b) = matrixDef_640 Ω a + matrixDef_640 Ω b := by
  simp only [matrixDef_640, Prod.fst_add, Prod.snd_add, matrix_linear_eq_lem_12696, mulVec_add]; abel

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_2030 (a : MatrixStruct42 n) : matrixDef_640 Ω (-a) = -matrixDef_640 Ω a := by
  simp only [matrixDef_640, Prod.fst_neg, Prod.snd_neg, matrix_linear_eq_lem_2420, mulVec_neg]; abel

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_10492 (c : ℝ) (a : MatrixStruct42 n) :
    matrixDef_640 Ω (c • a) = (c : ℂ) • matrixDef_640 Ω a := by
  simp only [matrixDef_640, Prod.smul_fst, Prod.smul_snd, matrix_linear_eq_lem_13950, mulVec_smul, smul_add]

omit [DecidableEq n] in
theorem matrix_linear_eq_of_matrix_lem_204 (h : Ω.IsSymm) (x y : n → ℂ) :
    x ⬝ᵥ Ω *ᵥ y = y ⬝ᵥ Ω *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_1098 (h : Ω.IsSymm) (a b : MatrixStruct42 n) :
    matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω b = matrixDef_856 b.1 ⬝ᵥ matrixDef_640 Ω a + wittSubspaceDef_82 a
      b := by
  simp only [matrixDef_640, dotProduct_add, wittSubspaceDef_82, matrix_linear_eq_lem_8152]
  rw [matrix_linear_eq_of_matrix_lem_204 h (matrixDef_856 a.1), dotProduct_comm b.1 a.2]
  push_cast; ring

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_2926 (a b : MatrixStruct42 n) : wittSubspaceDef_82 b a = -wittSubspaceDef_82 a b := by
  simp only [wittSubspaceDef_82]; rw [dotProduct_comm b.1, dotProduct_comm b.2]; ring

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_12140 (a b c : MatrixStruct42 n) :
    wittSubspaceDef_82 (a + b) c = wittSubspaceDef_82 a c + wittSubspaceDef_82 b c := by
  simp only [wittSubspaceDef_82, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_11398 (a b c : MatrixStruct42 n) :
    wittSubspaceDef_82 a (b + c) = wittSubspaceDef_82 a b + wittSubspaceDef_82 a c := by
  simp only [wittSubspaceDef_82, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_7970 (c : ℝ) (a b : MatrixStruct42 n) :
    wittSubspaceDef_82 (c • a) b = c * wittSubspaceDef_82 a b := by
  simp only [wittSubspaceDef_82, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_5358 (c : ℝ) (a b : MatrixStruct42 n) :
    wittSubspaceDef_82 a (c • b) = c * wittSubspaceDef_82 a b := by
  simp only [wittSubspaceDef_82, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_1750 (l l' : (n → ℤ) × (n → ℤ)) :
    wittSubspaceDef_82 (wittSubspaceDef_170 l) (wittSubspaceDef_170 l') =
      ((l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) : ℝ) := by
  simp [wittSubspaceDef_82, wittSubspaceDef_170, dotProduct]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_6356 (x : n → ℝ) (z : n → ℂ) :
    (matrixDef_856 x ⬝ᵥ z).im = x ⬝ᵥ fun i => (z i).im := by
  simp [matrixDef_856, dotProduct]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_6370 (x : n → ℝ) :
    (fun i => ((Ω *ᵥ matrixDef_856 x) i).im) = Ω.map im *ᵥ x := by
  funext i; simp [matrixDef_856, mulVec, dotProduct]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_1992 (h : Ω.IsSymm) (z : n → ℂ) (l : (n → ℤ) × (n → ℤ)) :
    matrixSumMatrixDef_28 Ω (z + matrixDef_640 Ω (wittSubspaceDef_170 l)) =
      wittSubspaceDef_304 (-(matrixDef_856 (wittSubspaceDef_170 l).1 ⬝ᵥ
        (Ω *ᵥ matrixDef_856 (wittSubspaceDef_170 l).1 + 2 • z))) * matrixSumMatrixDef_28 Ω z := by
  unfold matrixSumMatrixDef_28
  conv_rhs => rw [← (Equiv.addRight l.1).tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← matrix_linear_eq_lem_13108]
  have e1 : (fun i => (((Equiv.addRight l.1) m i : ℤ) : ℂ)) =
      (fun i => (m i : ℂ)) + matrixDef_856 (wittSubspaceDef_170 l).1 := by
    funext i; simp [matrixDef_856, wittSubspaceDef_170]
  have e2 : (fun i => (m i : ℂ)) ⬝ᵥ matrixDef_856 (wittSubspaceDef_170 l).2 = ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    simp [matrixDef_856, wittSubspaceDef_170, dotProduct]
  rw [e1]
  have matrix_linear_eq_lem_9940 : (fun i => (m i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i =>
    (m i : ℂ)) + 2 • (z + matrixDef_640 Ω (wittSubspaceDef_170 l))) =
      (-(matrixDef_856 (wittSubspaceDef_170 l).1 ⬝ᵥ (Ω *ᵥ matrixDef_856 (wittSubspaceDef_170 l).1 + 2 • z)) +
      ((fun i => (m i : ℂ)) + matrixDef_856 (wittSubspaceDef_170 l).1) ⬝ᵥ
        (Ω *ᵥ ((fun i => (m i : ℂ)) + matrixDef_856 (wittSubspaceDef_170 l).1) + 2 • z)) + 2 *
          ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [← e2]
    simp only [matrixDef_640, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
    rw [matrix_linear_eq_of_matrix_lem_204 h (matrixDef_856 (wittSubspaceDef_170 l).1) (fun i => (m i : ℂ))]
    ring
  rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_13108, sum_prod_mem_lem_124, mul_one]

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_746 (z : n → ℂ) : matrixSumMatrixDef_28 Ω (-z) = matrixSumMatrixDef_28 Ω z := by
  unfold matrixSumMatrixDef_28
  rw [← (Equiv.neg (n → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  have e1 : (fun i => (((Equiv.neg (n → ℤ)) m i : ℤ) : ℂ)) = -(fun i => (m i : ℂ)) := by
    funext i; simp
  rw [e1]
  congr 1
  simp only [two_smul, mulVec_neg, dotProduct_add, neg_dotProduct, dotProduct_neg, neg_neg]

theorem exp_abs_sum_eq_lem_6 : Summable fun l : n → ℤ => Real.exp (-∑ i, |(l i : ℝ)|) := by
  have h1 : Summable fun k : ℤ => Real.exp (-|(k : ℝ)|) := by
    apply Summable.of_nat_of_neg <;> simpa using Real.summable_exp_neg_nat
  refine summable_of_sum_le (c := ∏ _i : n, ∑' k : ℤ, Real.exp (-|(k : ℝ)|))
    (fun l => (Real.exp_pos _).le) fun s => ?_
  set t : Finset ℤ := s.biUnion fun l => Finset.univ.image l with ht
  have hs : s ⊆ Fintype.piFinset fun _ : n => t := by
    intro l hl
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
  calc ∑ l ∈ s, Real.exp (-∑ i, |(l i : ℝ)|)
      ≤ ∑ l ∈ Fintype.piFinset fun _ : n => t, Real.exp (-∑ i, |(l i : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (Real.exp_pos _).le
    _ = ∏ _i : n, ∑ k ∈ t, Real.exp (-|(k : ℝ)|) := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          fun _ _ => h1.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

omit [DecidableEq n] in
theorem abs_sum_le_of_matrix_lem_2 {Y : Matrix n n ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : n → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : n → ℝ => x ⬝ᵥ Y *ᵥ x := by
    simp only [dotProduct, mulVec]; fun_prop
  obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_forall_le' (a := 0)
    hc.continuousOn fun x hx => by
      have : x ≠ 0 := by rintro rfl; simp at hx
      simpa using h.dotProduct_mulVec_pos this
  set N : ℝ := Fintype.card n + 1 with hN
  have MatrixLinearNs996 : 0 < N := by positivity
  refine ⟨c / N ^ 2, by positivity, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  have abelianHeightsDef_526 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := hc (‖x‖⁻¹ • x) (by simp [norm_smul, abelianHeightsDef_526.ne'])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1
  have h2 : c * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)
    refine this.trans (le_of_eq ?_)
    field_simp
  have h3 : ∑ i, |x i| ≤ N * ‖x‖ := by
    calc ∑ i, |x i| ≤ ∑ _i : n, ‖x‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm x i
      _ = Fintype.card n * ‖x‖ := by simp
      _ ≤ _ := by rw [hN]; nlinarith
  have h4 : (∑ i, |x i|) ^ 2 ≤ (N * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h3 2
  calc c / N ^ 2 * (∑ i, |x i|) ^ 2 ≤ c / N ^ 2 * (N * ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = c * ‖x‖ ^ 2 := by field_simp
    _ ≤ _ := h2

omit [DecidableEq n] in
theorem abs_sum_le_lem_148 (x y : n → ℝ) {R : ℝ} (h : ∀ i, |y i| ≤ R) :
    |x ⬝ᵥ y| ≤ R * ∑ i, |x i| := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

omit [DecidableEq n] in
theorem norm_prod_le_of_mvpoly_poly_lem {Y : Matrix n n ℝ} {c R : ℝ} (c0 : 0 < c)
    (hY : ∀ x : n → ℝ, 2 * c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x)
    (h_step_hyp_61992 : ∀ i j, |(Ω i j).im - Y i j| ≤ c) {z : n → ℂ} (hz : ∀ i, |(z i).im| ≤ R) (l : n → ℤ) :
    ‖wittSubspaceDef_304 ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))‖ ≤
      Real.exp (Real.pi * ((2 * R + 1) ^ 2 / (4 * c))) * Real.exp (-∑ i, |(l i : ℝ)|) := by
  set x : n → ℝ := fun i => l i with hx
  have e : (fun i => (l i : ℂ)) = matrixDef_856 x := by funext i; simp [matrixDef_856, hx]
  rw [e, diff_exp_norm_eq_lem, ← Real.exp_add, Real.exp_le_exp]
  change _ ≤ _ + -∑ i, |x i|
  set s := ∑ i, |x i| with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e2 : (matrixDef_856 x ⬝ᵥ (Ω *ᵥ matrixDef_856 x + 2 • z)).im =
      x ⬝ᵥ Y *ᵥ x + x ⬝ᵥ (Ω.map im - Y) *ᵥ x + 2 * x ⬝ᵥ fun i => (z i).im := by
    rw [two_smul, dotProduct_add, dotProduct_add, add_im, add_im, matrix_linear_eq_lem_6356,
      matrix_linear_eq_lem_6356,
      matrix_linear_eq_lem_6370, sub_mulVec, dotProduct_sub]
    ring
  have h1 := hY x
  have h2 : |x ⬝ᵥ (Ω.map im - Y) *ᵥ x| ≤ c * s * s := by
    refine abs_sum_le_lem_148 _ _ fun i => ?_
    change |(Ω.map im - Y) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact abs_sum_le_lem_148 _ _ fun j => by simpa using h_step_hyp_61992 i j
  have h3 : |x ⬝ᵥ fun i => (z i).im| ≤ R * s := abs_sum_le_lem_148 _ _ hz
  have h4 : s - (2 * R + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 - 2 * R * s := by
    have : 0 ≤ (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (2 * R + 1) * s + (2 * R + 1) ^ 2 / (4 * c) := by field_simp; ring
    rw [e] at this; linarith
  have h5 : s - (2 * R + 1) ^ 2 / (4 * c) ≤
    (matrixDef_856 x ⬝ᵥ (Ω *ᵥ matrixDef_856 x + 2 • z)).im := by
    rw [e2]
    have := (abs_le.1 h2).1
    have := (abs_le.1 h3).1
    rw [← hs] at h1
    nlinarith
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have := mul_le_mul_of_nonneg_left h5 Real.pi_pos.le
  nlinarith

end ExplicitBounds.TorusFourierNs22

namespace ExplicitBounds.TorusFourierNs22

open Matrix MvPolynomial
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r : ℕ} {e : ℚ →
    k} {θ : WittSubspaceStruct296 n → k}

def matrixLinearDef_620 (n : Type) [Fintype n] : WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ wittSubspaceDef_194
  (fun a b c => by simp only [wittSubspaceDef_194, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
  (fun s a b => by
    simp only [wittSubspaceDef_194, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
  (fun a b c => by simp only [wittSubspaceDef_194, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
  fun s a b => by
    simp only [wittSubspaceDef_194, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_10550 (a b : WittSubspaceStruct296 n) :
    wittSubspaceDef_194 a b = matrixLinearDef_620 n a b := rfl

omit [DecidableEq n] in
theorem matrix_linear_eq_lem_3696 (a b : WittSubspaceStruct296 n) :
    matrixLinearDef_620 n a b = -matrixLinearDef_620 n b a := by
  simp only [← matrix_linear_eq_lem_10550, wittSubspaceDef_194, dotProduct_comm a.1,
    dotProduct_comm a.2]; ring

def IsMatrixLinearIffPred24 (z : (n → ℤ) × (n → ℤ)) : WittSubspaceStruct296 n := (fun i => z.1 i, fun i => z.2 i)

omit [Fintype n] [DecidableEq n] in
theorem matrix_linear_iff_lem_1168 {l : WittSubspaceStruct296 n} :
    l ∈ submoduleMatrixPrimeDef n ↔ ∃ z, l = IsMatrixLinearIffPred24 z := by
  simp only [submoduleMatrixPrimeDef, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one]
  constructor
  · rintro ⟨h1, h2⟩
    choose a ha using h1
    choose b hb using h2
    exact ⟨(a, b), Prod.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem matrix_linear_eq_lem_11934 {m : ℕ} (hm : m ≠ 0) (b : CoreArithmeticStruct10 n m) :
    m • wittSubspaceDef_624 b = IsMatrixLinearIffPred24 (fun i => b.1 i, fun i => b.2 i) := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  ext i <;> simp [wittSubspaceDef_624, IsMatrixLinearIffPred24] <;> field_simp

omit [Fintype n] [DecidableEq n] in
theorem matrix_linear_mem_lem_1900 {m : ℕ} (hm : m ≠ 0) (b : CoreArithmeticStruct10 n m) :
    m • wittSubspaceDef_624 b ∈ submoduleMatrixPrimeDef n :=
  matrix_linear_iff_lem_1168.2 ⟨_, matrix_linear_eq_lem_11934 hm b⟩

omit [Fintype n] [DecidableEq n] in
theorem matrix_linear_mem_lem_1838 {a : WittSubspaceStruct296 n} (h : r • a ∈ submoduleMatrixPrimeDef n) :
    r ^ 2 • a ∈ submoduleMatrixPrimeDef n := by
  rw [sq, mul_smul]
  exact nsmul_mem h r

omit [Fintype n] [DecidableEq n] in
theorem matrix_linear_mem_lem_2218 {m : ℕ} (hm : m ≠ 0) {z : (n → ℤ) × (n → ℤ)} {β : WittSubspaceStruct296 n}
    (h : m • β = IsMatrixLinearIffPred24 z) :
    ∃ b : CoreArithmeticStruct10 n m, β - wittSubspaceDef_624 b ∈ submoduleMatrixPrimeDef n ∧ ∀ i,
      ((b.1 i : ℕ) : ℤ) = z.1 i % m ∧
      ((b.2 i : ℕ) : ℤ) = z.2 i % m := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have m1 : (0 : ℤ) < m := by omega
  let f : ℤ → Fin m := fun a => ⟨(a % m).toNat, by have := Int.emod_lt_of_pos a m1; omega⟩
  have hf : ∀ a, ((f a : ℕ) : ℤ) = a % m := fun a => Int.toNat_of_nonneg (Int.emod_nonneg _ m1.ne')
  have k : ∀ (a : ℤ) (x : ℚ), m * x = a → x - ((f a : ℕ) : ℚ) / m = (a / m : ℤ) := fun a x h => by
    have := congrArg (Int.cast : ℤ → ℚ) ((congrArg (· + m * (a / m)) (hf a)).trans
      (Int.emod_add_mul_ediv a m))
    push_cast at this
    field_simp
    linear_combination h - this
  refine ⟨(fun i => f (z.1 i), fun i => f (z.2 i)), matrix_linear_iff_lem_1168.2
    ⟨(fun i => z.1 i / m, fun i => z.2 i / m), ?_⟩, fun i => ⟨hf _, hf _⟩⟩
  ext i
  · exact k _ _ (by simpa [IsMatrixLinearIffPred24] using congrFun (congrArg Prod.fst h) i)
  · exact k _ _ (by simpa [IsMatrixLinearIffPred24] using congrFun (congrArg Prod.snd h) i)

def matrixLinearDef_910 (e : ℚ → k) (θ : WittSubspaceStruct296 n → k) (A β : WittSubspaceStruct296 n) : k :=
  e (wittSubspaceDef_194 β A) * θ (A + β)

variable (h : ArtinGaloisNs1016 r e θ)
include h

theorem matrix_linear_eq_lem_3160 : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem sum_prod_ne_zero_lem_4 (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((h.add t (-t)).symm.trans (by rw [add_neg_cancel, matrix_linear_eq_lem_3160 h]))

theorem sum_prod_mem_lem_200 {J : Type} (s : Finset J) (f : J → ℚ) :
    ∏ j ∈ s, e (f j) = e (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrix_linear_eq_lem_3160 h]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h.add, ih]

theorem matrix_linear_eq_lem_7392 (z : ℤ) : e (2 * z) = 1 := by
  have h2 : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  induction z with
  | zero => simp [matrix_linear_eq_lem_3160 h]
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, h.add, ih, h2, mul_one]
  | pred i ih =>
    have := h.add (2 * ((-i - 1 : ℤ) : ℚ)) 2
    rw [h2, mul_one, show 2 * ((-i - 1 : ℤ) : ℚ) + 2 = 2 * ((-i : ℤ) : ℚ) by
      push_cast; ring] at this
    rw [← this, ih]

theorem matrix_linear_eq_lem_4636 (A β : WittSubspaceStruct296 n) :
    matrixLinearDef_910 e θ (-A) (-β) = matrixLinearDef_910 e θ A β := by
  rw [matrixLinearDef_910, matrixLinearDef_910, ← neg_add, h.even, matrix_linear_eq_lem_10550,
    matrix_linear_eq_lem_10550]
  simp

theorem matrix_linear_exists_lem_340 (β : WittSubspaceStruct296 n) : matrixLinearDef_910 e θ 0 β = θ β := by
  rw [matrixLinearDef_910, matrix_linear_eq_lem_10550, map_zero, matrix_linear_eq_lem_3160 h, zero_add, one_mul]

theorem matrix_linear_exists_lem_1304 {β β' : WittSubspaceStruct296 n} (hl : β - β' ∈ submoduleMatrixPrimeDef n) :
    ∃ u, u ≠ 0 ∧ ∀ A, matrixLinearDef_910 e θ A β = u * matrixLinearDef_910 e θ A β' := by
  obtain ⟨l, rfl⟩ : ∃ l, β = β' + l := ⟨β - β', by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨e (l.1 ⬝ᵥ l.2 + wittSubspaceDef_194 β' l), sum_prod_ne_zero_lem_4 h _, fun A => ?_⟩
  rw [matrixLinearDef_910, matrixLinearDef_910, ← add_assoc, h.convex_measure_exists_lem_240 _ l hl, ← mul_assoc, ← mul_assoc, ← h.add,
    ← h.add]
  simp only [matrix_linear_eq_lem_10550, map_add, LinearMap.add_apply, matrix_linear_eq_lem_3696 l A]
  congr 2
  ring

theorem sum_prod_exists_of_card_lem (hr : r ≠ 0) (h₀ : (r : k) ≠ 0) {J : Type} [Fintype J]
    (matrix_eq_zero_lem_168 : Fintype.card J = 2 * r)
    (β : J → WittSubspaceStruct296 n) (h₁ : ∀ j, r ^ 2 • β j ∈ submoduleMatrixPrimeDef n) (h₂ : r • ∑ j,
      β j ∈ submoduleMatrixPrimeDef n) :
    ∃ (κ : CoreArithmeticStruct10 n r → k) (ι : CoreArithmeticStruct10 n r → J → CoreArithmeticStruct10 n (r ^ 2)),
      ∀ (A : J → WittSubspaceStruct296 n) (B : WittSubspaceStruct296 n),
      ∑ j, A j = r • B → ∏ j, matrixLinearDef_910 e θ (A j) (β j) = ∑ b, κ b * ∏ j,
        matrixLinearDef_910 e θ (A j - B) (wittSubspaceDef_624 (ι b j)) := by
  have abelianHeightsDef_526 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨c, hc⟩ := h.norm_sum_exists_of_card_lem
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = r • δ := ⟨(r : ℚ)⁻¹ • ∑ j, β j, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ abelianHeightsDef_526]⟩
  have : ∀ (b : CoreArithmeticStruct10 n r) j, ∃ i : CoreArithmeticStruct10 n (r ^ 2), ∃ u, ∀ A,
      matrixLinearDef_910 e θ A (β j - δ + wittSubspaceDef_624 b) = u * matrixLinearDef_910 e θ A
        (wittSubspaceDef_624 i) := fun b j => by
    obtain ⟨z, hz⟩ :=
      matrix_linear_iff_lem_1168.1
      (show r ^ 2 • (β j - δ + wittSubspaceDef_624 b) ∈ submoduleMatrixPrimeDef n by
      rw [smul_add, smul_sub]
      exact add_mem (sub_mem (h₁ j) (by
        rwa [sq, mul_smul,
          ← hδ])) (matrix_linear_mem_lem_1838 (matrix_linear_mem_lem_1900 hr b)))
    obtain ⟨i, h1, -⟩ := matrix_linear_mem_lem_2218 (pow_ne_zero 2 hr) hz
    obtain ⟨u, -, hu⟩ := matrix_linear_exists_lem_1304 h h1
    exact ⟨i, u, hu⟩
  choose ι u hu using this
  refine ⟨fun b => ((r : k) ^ Fintype.card n)⁻¹ * e (c b - wittSubspaceDef_194 (wittSubspaceDef_624 b)
    (r • δ)) * ∏ j, u b j, ι,
    fun A B hA => ?_⟩
  let q := (Fintype.equivFinOfCardEq matrix_eq_zero_lem_168).symm
  have s1 : ∀ (A : J → WittSubspaceStruct296 n) B, ∑ j, A j = r • B → ∑ j, (A j - B) = -(r • B) :=
    fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, matrix_eq_zero_lem_168]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(r • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := hc fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s2] at e1
  rw [q.prod_comp fun j => θ (A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)))] at e1
  simp only [fun b => q.prod_comp fun j =>
    θ (A j - B + (β j - δ) + wittSubspaceDef_624 (m := r) b)] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)) = A j + β j := fun j => by
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ abelianHeightsDef_526]
    abel
  simp only [e2] at e1
  simp only [matrixLinearDef_910, Finset.prod_mul_distrib, sum_prod_mem_lem_200 h]
  rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h₀)).2 e1.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have matrix_linear_eq_lem_9940 := Finset.prod_congr (rfl : (Finset.univ : Finset J) = _) fun j _ => hu b j (A j - B)
  simp only [matrixLinearDef_910, Finset.prod_mul_distrib, sum_prod_mem_lem_200 h,
    ← add_assoc] at matrix_linear_eq_lem_9940
  simp only [add_sub_assoc'] at matrix_linear_eq_lem_9940 ⊢
  rw [mul_assoc _ (∏ j, u b j), ← matrix_linear_eq_lem_9940]
  have matrix_linear_eq_lem_662 : ∑ j, wittSubspaceDef_194 (β j) (A j) + (c b + wittSubspaceDef_194 (wittSubspaceDef_624 b)
    (-(r • (B + δ)))) =
      c b - wittSubspaceDef_194 (wittSubspaceDef_624 b) (r • δ) + ∑ j,
        wittSubspaceDef_194 (β j - δ + wittSubspaceDef_624 b) (A j - B) := by
    simp only [matrix_linear_eq_lem_10550, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, matrix_eq_zero_lem_168]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [mul_left_comm, ← mul_assoc (e _), ← h.add, matrix_linear_eq_lem_662, h.add]
  ring

end

end ExplicitBounds.TorusFourierNs22
