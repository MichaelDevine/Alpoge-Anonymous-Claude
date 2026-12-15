import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs2568ModuleUnit
import Proofs.MatrixLinear.CoreArithmeticNs2568AbsLe1148
import Proofs.LinearRecurrence.CoreArithmeticNs2568AbsLe2350

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] (v : Val K)

theorem matrix_linear_le_lem_2270 (a : ℕ) : v.ν (a : K) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) v.sum_le_lem_288

theorem abs_le_lem_412 (a : ℤ) : v.ν (a : K) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simp only [Int.cast_natCast]; exact matrix_linear_le_lem_2270 v m
  · simp only [Int.cast_neg, Int.cast_natCast, AbsoluteValue.map_neg]; exact matrix_linear_le_lem_2270 v m

theorem det_le_lem_18 (L : MatrixMatrixSumStruct n) : (matrix_linear_mem_lem_2370 L K).det = (((matrix_linear_mem_lem_2370 L ℤ).det : ℤ) : K) := (Int.cast_det (matrix_linear_mem_lem_2370 L ℤ)).symm

theorem matrix_linear_le_lem_2060 {c : ℕ} {b : ℝ} (h : ConvexMeasureSitesNs2 L v c b) : 1 ≤ b := by
  have h1 := h.2
  have h2 : v.ν ((2 * c).factorial * (matrix_linear_mem_lem_2370 L K).det) ≤ 1 := by
    rw [det_le_lem_18]; exact_mod_cast abs_le_lem_412 v (((2 * c).factorial : ℤ) * (matrix_linear_mem_lem_2370 L ℤ).det)
  have h3 := v.ν.nonneg ((2 * c).factorial * (matrix_linear_mem_lem_2370 L K).det)
  rcases le_or_gt b 0 with hb | hb
  · nlinarith
  · nlinarith

theorem matrix_linear_le_lem_1532 {c : ℕ} {b : ℝ} (h : ConvexMeasureSitesNs2 L v c b) {a : ℕ} (ha : a ∣ (2 * c).factorial) : v.ν ((a : K)⁻¹) ≤ b := by
  obtain ⟨q, hq⟩ := ha
  have h1 := h.2
  rw [hq, det_le_lem_18, Nat.cast_mul, map_mul, map_mul] at h1
  have e1 := matrix_linear_le_lem_2270 v (K := K) q
  have e2 := abs_le_lem_412 v (K := K) (matrix_linear_mem_lem_2370 L ℤ).det
  have p0 := v.ν.nonneg (a : K)
  have p1 := v.ν.nonneg (q : K)
  have p2 := v.ν.nonneg (((matrix_linear_mem_lem_2370 L ℤ).det : ℤ) : K)
  have hb := matrix_linear_le_lem_2060 L v h
  have polynomial_rings_lt_lem_106 : 1 ≤ b * v.ν (a : K) := by
    calc 1 ≤ b * (v.ν (a : K) * v.ν (q : K) * v.ν (((matrix_linear_mem_lem_2370 L ℤ).det : ℤ) : K)) := h1
      _ ≤ b * (v.ν (a : K) * 1 * 1) := by gcongr
      _ = b * v.ν (a : K) := by ring
  have hpos : 0 < v.ν (a : K) := by
    rcases p0.lt_or_eq with p | p
    · exact p
    · rw [← p] at polynomial_rings_lt_lem_106; simp at polynomial_rings_lt_lem_106; linarith
  rw [map_inv₀, inv_le_iff_one_le_mul₀ hpos]
  linarith [mul_comm b (v.ν (a : K))]

theorem abs_ne_zero_lem_292 {c : ℕ} {b : ℝ} (h : ConvexMeasureSitesNs2 L v c b) {i : ℕ} (hi : i ≤ 2 * c) : v.ν ((i.factorial : K)⁻¹) ≤ b :=
  matrix_linear_le_lem_1532 L v h (Nat.factorial_dvd_factorial hi)

theorem abs_le_lem_1144 {c : ℕ} {b : ℝ} (h : ConvexMeasureSitesNs2 L v c b) {j : ℤ} (h0 : j ≠ 0) (hj : |j| ≤ c) : v.ν ((j : K)⁻¹) ≤ b := by
  have e0 : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
  have hd : j.natAbs ∣ (2 * c).factorial := Nat.dvd_factorial (Int.natAbs_pos.2 h0) (by omega)
  have := matrix_linear_le_lem_1532 L v h hd
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · simpa using this
  · simpa [inv_neg, AbsoluteValue.map_neg] using this
end

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K]

theorem matrix_iff_lem_76 (a : K) (M : CoreArithmeticNs1920 n K) (x : IsPolynomialRingsEqPred490 n K) : (a • M) *ᵥ x = a • (M *ᵥ x) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem matrix_linear_iff_lem_706 {H y : IsPolynomialRingsEqPred490 n K} {i : ℤ} : y ∈ wt L H i ↔ ad L K H *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]

theorem matrix_linear_mem_lem_920 {H x y : IsPolynomialRingsEqPred490 n K} {i j : ℤ} (hx : x ∈ wt L H i) (hy : y ∈ wt L H j) :
    ad L K x *ᵥ y ∈ wt L H (i + j) := by
  rw [matrix_linear_iff_lem_706] at *
  rw [PureShimura.L.matrix_linear_eq_lem_128 (L := L), hx, hy, PureShimura.L.matrix_linear_eq_zero_lem_1314, matrix_iff_lem_76, mulVec_smul, ← add_smul]
  push_cast; rfl

theorem matrix_linear_le_lem_1916 (H : IsPolynomialRingsEqPred490 n K) {i j : ℤ} (h : i ≤ j) : lo L H i ≤ lo L H j :=
  iSup₂_mono' fun k hk => ⟨k, hk.trans h, le_rfl⟩

theorem matrix_linear_le_lem_878 (H : IsPolynomialRingsEqPred490 n K) (i : ℤ) : wt L H i ≤ lo L H i := le_iSup₂_of_le i le_rfl le_rfl

def matrixLinearDef_1058 (y : IsPolynomialRingsEqPred490 n K) : IsPolynomialRingsEqPred490 n K →ₗ[K] IsPolynomialRingsEqPred490 n K where
  toFun x := ad L K x *ᵥ y
  map_add' a b := by simp [PureShimura.L.matrix_linear_eq_lem_7480, add_mulVec]
  map_smul' a b := by simp [PureShimura.L.matrix_linear_eq_zero_lem_1314, matrix_iff_lem_76]

theorem matrix_linear_mem_lem_72 {H x y : IsPolynomialRingsEqPred490 n K} {i j : ℤ} (hx : x ∈ lo L H i) (hy : y ∈ lo L H j) :
    ad L K x *ᵥ y ∈ lo L H (i + j) := by
  have key : ∀ k ≤ i, ∀ x ∈ wt L H k, ad L K x *ᵥ y ∈ lo L H (i + j) := by
    intro k hk x hx
    have : lo L H j ≤ (lo L H (i + j)).comap ((ad L K x).mulVecLin) := by
      refine iSup₂_le fun l hl => ?_
      intro z hz
      exact matrix_linear_le_lem_1916 L H (by omega : k + l ≤ i + j) (matrix_linear_le_lem_878 L H _ (matrix_linear_mem_lem_920 L hx hz))
    exact this hy
  have : lo L H i ≤ (lo L H (i + j)).comap (matrixLinearDef_1058 L y) := iSup₂_le fun k hk z hz => key k hk z hz
  exact this hx

theorem matrix_eq_lem_1070 (H : IsPolynomialRingsEqPred490 n K) (i : ℤ) : wt L (-H) i = wt L H (-i) := by
  ext y
  rw [matrix_linear_iff_lem_706, matrix_linear_iff_lem_706, PureShimura.L.matrix_linear_eq_lem_11984, Matrix.neg_mulVec, Int.cast_neg, neg_smul, neg_eq_iff_eq_neg]

theorem matrix_linear_eq_lem_7674 {c : ℕ} {H : IsPolynomialRingsEqPred490 n K} (h : MatrixLinearNs2588 L c H) : MatrixLinearNs2588 L c (-H) := by
  refine eq_top_iff.2 (h.symm.le.trans (iSup₂_le fun i hi => ?_))
  have : wt L H i = wt L (-H) (-i) := by rw [matrix_eq_lem_1070, neg_neg]
  rw [this]
  exact le_iSup₂_of_le (-i) (by simp only [Set.mem_Icc] at hi ⊢; omega) le_rfl

theorem matrix_eq_lem_2320 {A B : CoreArithmeticNs1920 n K} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using h x)

variable [CharZero K]

theorem matrix_linear_eq_zero_lem_610 (H : IsPolynomialRingsEqPred490 n K) : iSupIndep (wt L H) :=
  (Module.End.eigenspaces_iSupIndep (ad L K H).mulVecLin).comp Int.cast_injective

theorem matrix_linear_eq_zero_lem_734 {H x : IsPolynomialRingsEqPred490 n K} {i : ℤ} (h1 : x ∈ wt L H i) (h2 : x ∈ lo L H (i - 1)) : x = 0 := by
  have d := (matrix_linear_eq_zero_lem_610 L H).disjoint_biSup (x := i) (y := {j | j ≤ i - 1}) (by simp)
  exact (Submodule.disjoint_def.1 d) x h1 h2

theorem matrix_linear_eq_lem_9976 {c : ℕ} {H : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c H) {k : ℤ} (hk : k ∉ Set.Icc (-c : ℤ) c) : wt L H k = ⊥ := by
  have d := (matrix_linear_eq_zero_lem_610 L H).disjoint_biSup hk
  rw [show (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L H i) = ⊤ from hz, disjoint_top] at d
  exact d

theorem matrix_linear_eq_lem_13256 {c : ℕ} {H : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c H) {j : ℤ} (hj : j < -c) : lo L H j = ⊥ := by
  refine eq_bot_iff.2 (iSup₂_le fun k hk => ?_)
  rw [matrix_linear_eq_lem_9976 L hz (by simp only [Set.mem_Icc]; omega)]

theorem matrix_linear_mem_lem_364 {c : ℕ} {H : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c H) : lo L H c = ⊤ :=
  eq_top_iff.2 (hz.symm.le.trans (iSup₂_le fun i hi => le_iSup₂_of_le i hi.2 le_rfl))

theorem matrix_linear_mem_lem_2262 {H y : IsPolynomialRingsEqPred490 n K} (hy : y ∈ lo L H (-1)) (k : ℕ) {x : IsPolynomialRingsEqPred490 n K} {l : ℤ} (hx : x ∈ lo L H l) :
    (ad L K y ^ k) *ᵥ x ∈ lo L H (l - k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have := matrix_linear_mem_lem_72 L hy ih
    convert this using 2; push_cast; ring

theorem matrix_linear_eq_zero_lem_1146 {c : ℕ} {H y : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c H) (hy : y ∈ lo L H (-1)) : ad L K y ^ (2 * c + 1) = 0 := by
  refine matrix_eq_lem_2320 fun x => ?_
  have hx : x ∈ lo L H c := by rw [matrix_linear_mem_lem_364 L hz]; trivial
  have := matrix_linear_mem_lem_2262 L hy (2 * c + 1) hx
  rw [matrix_linear_eq_lem_13256 L hz (by push_cast; omega)] at this
  simpa using this
end

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem matrix_sum_mem_lem_18 (q : ℚ) (M : CoreArithmeticNs1920 n K) (x : IsPolynomialRingsEqPred490 n K) : (q • M) *ᵥ x = (q : K) • (M *ᵥ x) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Rat.smul_def, mul_assoc]

theorem sum_mem_lem_862 {ι : Type} (s : Finset ι) (M : ι → CoreArithmeticNs1920 n K) (x : IsPolynomialRingsEqPred490 n K) :
    (∑ i ∈ s, M i) *ᵥ x = ∑ i ∈ s, M i *ᵥ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]

theorem sum_mem_lem_378 {A : CoreArithmeticNs1920 n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) :
    IsNilpotent.exp A - 1 = ∑ i ∈ Finset.range (N - 1), ((i + 1).factorial : ℚ)⁻¹ • A ^ (i + 1) := by
  rw [IsNilpotent.exp_eq_sum hN]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.add_sub_cancel]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, add_sub_cancel_right]

theorem matrix_linear_mem_of_submodule_lem_54 {A : CoreArithmeticNs1920 n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) {W W' : Submodule K (IsPolynomialRingsEqPred490 n K)}
    (hW : ∀ i : ℕ, ∀ x ∈ W, A ^ (i + 1) *ᵥ x ∈ W') {x : IsPolynomialRingsEqPred490 n K} (hx : x ∈ W) : (IsNilpotent.exp A - 1) *ᵥ x ∈ W' := by
  rw [sum_mem_lem_378 hN h1, sum_mem_lem_862]
  exact Submodule.sum_mem _ fun i _ => by rw [matrix_sum_mem_lem_18]; exact W'.smul_mem _ (hW i x hx)

omit [CharZero K] in
theorem matrix_linear_le_of_matrix_lem_60 {ι κ : Type} {A : Matrix ι κ K} {r s : ℝ} (h : MatrixLinearNs2280 v r A) (hs : r ≤ s) : MatrixLinearNs2280 v s A :=
  fun i j => (h i j).trans hs

omit [CharZero K] in
theorem matrix_linear_le_lem_1488 {ι : Type} {x : ι → K} {r s : ℝ} (h : ConvexMeasureSitesNs v r x) (hs : r ≤ s) : ConvexMeasureSitesNs v s x :=
  fun i => (h i).trans hs

omit [CharZero K] in
theorem abs_eq_zero_lem_32 {A : CoreArithmeticNs1920 n K} {R : ℝ} (h : MatrixLinearNs2280 v R A) (h0 : 0 ≤ R) (i : ℕ) : MatrixLinearNs2280 v (R ^ i) (A ^ i) := by
  induction i with
  | zero => simpa using (mvpoly_poly_matrix_le_lem_16 : MatrixLinearNs2280 v 1 (1 : CoreArithmeticNs1920 n K))
  | succ i ih => rw [pow_succ, pow_succ]; exact ih.mul h (pow_nonneg h0 i) h0

theorem matrix_linear_prop_lem_438 {A : CoreArithmeticNs1920 n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) {R B b : ℝ} (hA : MatrixLinearNs2280 v R A) (h0 : 0 ≤ R)
    (h_le_hyp_8554 : R ≤ B) (hB : 1 ≤ B) (hb : 0 ≤ b) (hf : ∀ i, i < N → v.ν ((i.factorial : K)⁻¹) ≤ b) :
    MatrixLinearNs2280 v (b * B ^ N * R) (IsNilpotent.exp A - 1) := by
  rw [sum_mem_lem_378 hN h1]
  intro j k
  rw [Matrix.sum_apply]
  refine sum_le_lem_10 _ (mul_nonneg (mul_nonneg hb (pow_nonneg (by linarith) _)) h0) fun i hi => ?_
  have hi' : i + 1 < N := by simp at hi; omega
  rw [Matrix.smul_apply, Rat.smul_def, map_mul]
  have e1 : v.ν (((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K)) ≤ b := by push_cast; exact hf _ hi'
  have e2 := abs_eq_zero_lem_32 v hA h0 (i + 1) j k
  have matrix_linear_eq_lem_9940 : R ^ (i + 1) ≤ B ^ N * R := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ h0 h_le_hyp_8554 i).trans (pow_le_pow_right₀ hB (by omega))) h0
  calc _ ≤ b * R ^ (i + 1) := mul_le_mul e1 e2 (v.ν.nonneg _) hb
    _ ≤ b * (B ^ N * R) := by gcongr
    _ = _ := by ring

omit [CharZero K] in
theorem matrix_le_lem_42 {y : IsPolynomialRingsEqPred490 n K} {R : ℝ} (h : ConvexMeasureSitesNs v R y) (h0 : 0 ≤ R) : MatrixLinearNs2280 v R (ad L K y) := by
  intro j k
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine sum_le_lem_10 _ h0 fun i _ => ?_
  rw [map_mul]
  calc _ ≤ R * 1 := mul_le_mul (h i) (abs_le_lem_412 v _) (v.ν.nonneg _) h0
    _ = R := mul_one R
end

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem matrix_linear_mem_of_submodule_lem_228 {V : Submodule K (IsPolynomialRingsEqPred490 n K)} (hV : Lie.Sub L V) {y : IsPolynomialRingsEqPred490 n K} (hy : y ∈ V) (k : ℕ) {x : IsPolynomialRingsEqPred490 n K}
    (hx : x ∈ V) : (ad L K y ^ k) *ᵥ x ∈ V := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hV y hy _ ih

theorem submodule_mem_lem_120 (g : GL (Fin n) K) (x : IsPolynomialRingsEqPred490 n K) : g.1 *ᵥ x = x + (g.1 - 1) *ᵥ x := by
  rw [sub_mulVec, one_mulVec, add_sub_cancel]

theorem matrix_linear_mem_of_submodule_lem_248 {c : ℕ} {V : Submodule K (IsPolynomialRingsEqPred490 n K)} (hV : Lie.Sub L V) {H y : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c H)
    (hy : y ∈ V ⊓ lo L H (-1)) {g : GL (Fin n) K} (hg : WittSubspaceNs304 L y g) {x : IsPolynomialRingsEqPred490 n K} (hx : x ∈ V) : g.1 *ᵥ x ∈ V := by
  rw [submodule_mem_lem_120, hg.2]
  exact V.add_mem hx (matrix_linear_mem_of_submodule_lem_54 (matrix_linear_eq_zero_lem_1146 L hz hy.2) (by omega) (fun i x hx => matrix_linear_mem_of_submodule_lem_228 L hV hy.1 _ hx) hx)

theorem matrix_linear_mem_lem_120 {c : ℕ} {H y : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c H) (hy : y ∈ lo L H (-1)) {g : GL (Fin n) K} (hg : WittSubspaceNs304 L y g)
    {i : ℤ} {x : IsPolynomialRingsEqPred490 n K} (hx : x ∈ lo L H i) : g.1 *ᵥ x - x ∈ lo L H (i - 1) := by
  rw [submodule_mem_lem_120, add_sub_cancel_left, hg.2]
  refine matrix_linear_mem_of_submodule_lem_54 (matrix_linear_eq_zero_lem_1146 L hz hy) (by omega) (W := lo L H i) (fun k x hx => ?_) hx
  exact matrix_linear_le_lem_1916 L H (by push_cast; omega) (matrix_linear_mem_lem_2262 L hy (k + 1) hx)

theorem matrix_linear_mem_lem_1572 {c : ℕ} {H y : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c H) (hy : y ∈ lo L H (-1)) {g : GL (Fin n) K} (hg : WittSubspaceNs304 L y g)
    {i : ℤ} {x : IsPolynomialRingsEqPred490 n K} (hx : x ∈ lo L H i) : g.1 *ᵥ x ∈ lo L H i := by
  have := matrix_linear_le_lem_1916 L H (by omega : i - 1 ≤ i) (matrix_linear_mem_lem_120 L hz hy hg hx)
  simpa using (lo L H i).add_mem hx this

theorem matrix_linear_eq_lem_1388 {y : IsPolynomialRingsEqPred490 n K} {g : GL (Fin n) K} (hg : WittSubspaceNs304 L y g) : WittSubspaceNs304 L (-y) g⁻¹ := by
  have hn : IsNilpotent (ad L K (-y)) := by rw [PureShimura.L.matrix_linear_eq_lem_11984]; exact hg.1.neg
  refine ⟨hn, Units.inv_eq_of_mul_eq_one_right ?_⟩
  rw [hg.2, PureShimura.L.matrix_linear_eq_lem_11984, ← IsNilpotent.exp_add_of_commute (Commute.neg_right (Commute.refl _)) hg.1 hg.1.neg,
    add_neg_cancel, IsNilpotent.exp_zero]

variable (c : ℕ) (V : Submodule K (IsPolynomialRingsEqPred490 n K)) (H : IsPolynomialRingsEqPred490 n K)
def IsMatrixLinearExistsPred264 (r : ℝ) (s : List (GL (Fin n) K)) : Prop := ∀ g ∈ s, ∃ y ∈ V ⊓ lo L H (-1), ConvexMeasureSitesNs v r y ∧ WittSubspaceNs304 L y g
variable {c V H}

theorem matrix_linear_mem_lem_354 (hV : Lie.Sub L V) (hz : MatrixLinearNs2588 L c H) {r : ℝ} {s : List (GL (Fin n) K)} (hs : IsMatrixLinearExistsPred264 L v V H r s)
    {x : IsPolynomialRingsEqPred490 n K} (hx : x ∈ V) : s.prod.1 *ᵥ x ∈ V := by
  induction s generalizing x with
  | nil => simpa using hx
  | cons g s ih =>
    obtain ⟨y, hy, -, hg⟩ := hs g (by simp)
    rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec]
    exact matrix_linear_mem_of_submodule_lem_248 L hV hz hy hg (ih (fun g' h' => hs g' (by simp [h'])) hx)

theorem matrix_linear_mem_lem_2570 (hz : MatrixLinearNs2588 L c H) {r : ℝ} {s : List (GL (Fin n) K)} (hs : IsMatrixLinearExistsPred264 L v V H r s) {i : ℤ}
    {x : IsPolynomialRingsEqPred490 n K} (hx : x ∈ lo L H i) : s.prod.1 *ᵥ x - x ∈ lo L H (i - 1) := by
  induction s with
  | nil => simp
  | cons g s ih =>
    obtain ⟨y, hy, -, hg⟩ := hs g (by simp)
    have ih' := ih (fun g' h' => hs g' (by simp [h']))
    rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec]
    have e : g.1 *ᵥ (s.prod.1 *ᵥ x) - x = g.1 *ᵥ (s.prod.1 *ᵥ x - x) + (g.1 *ᵥ x - x) := by
      rw [mulVec_sub]; abel
    rw [e]
    exact (lo L H (i - 1)).add_mem (matrix_linear_mem_lem_1572 L hz hy.2 hg ih') (matrix_linear_mem_lem_120 L hz hy.2 hg hx)

theorem matrix_linear_mem_lem_1600 {r : ℝ} {s : List (GL (Fin n) K)} (hs : IsMatrixLinearExistsPred264 L v V H r s) : s.prod ∈ IsSubmoduleAbsExistsPred80 L K :=
  (IsSubmoduleAbsExistsPred80 L K).list_prod_mem fun g hg => Subgroup.subset_closure (by
    obtain ⟨y, -, -, e⟩ := hs g hg; exact ⟨y, e⟩)

theorem matrix_linear_prop_lem_482 {r : ℝ} {s : List (GL (Fin n) K)} (hs : IsMatrixLinearExistsPred264 L v V H r s) :
    IsMatrixLinearExistsPred264 L v V H r (s.map (·⁻¹)).reverse := by
  intro g hg
  simp only [List.mem_reverse, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  obtain ⟨y, hy, hl, he⟩ := hs g' hg'
  refine ⟨-y, ⟨V.neg_mem hy.1, (lo L H (-1)).neg_mem hy.2⟩, fun i => ?_, matrix_linear_eq_lem_1388 L he⟩
  simpa [AbsoluteValue.map_neg] using hl i

theorem matrix_linear_prop_lem_780 (hz : MatrixLinearNs2588 L c H) {b r : ℝ} (h_step_hyp_7150 : ConvexMeasureSitesNs2 L v c b) (h0 : 0 ≤ r) (hr : r ≤ b) {s : List (GL (Fin n) K)}
    (hs : IsMatrixLinearExistsPred264 L v V H r s) : MatrixLinearNs2280 v (b ^ ((2 * c + 3) * s.length) * r) (s.prod.1 - 1) := by
  have hb := matrix_linear_le_lem_2060 L v h_step_hyp_7150
  induction s with
  | nil => intro i j; simpa using h0
  | cons g s ih =>
    obtain ⟨y, hy, hl, hg⟩ := hs g (by simp)
    have ih' := ih (fun g' h' => hs g' (by simp [h']))
    have e1 : MatrixLinearNs2280 v (b * b ^ (2 * c + 1) * r) (g.1 - 1) := by
      rw [hg.2]
      exact matrix_linear_prop_lem_438 v (matrix_linear_eq_zero_lem_1146 L hz hy.2) (by omega) (matrix_le_lem_42 L v hl h0) h0 hr hb (by linarith)
        (fun i hi => abs_ne_zero_lem_292 L v h_step_hyp_7150 (by omega))
    have e2 : MatrixLinearNs2280 v (b ^ (2 * c + 3)) g.1 := by
      have : g.1 = (g.1 - 1) + 1 := by abel
      rw [this]
      refine MatrixLinearNs2280.add (matrix_linear_le_of_matrix_lem_60 v e1 ?_) (matrix_linear_le_of_matrix_lem_60 v mvpoly_poly_matrix_le_lem_16 ?_)
      · calc b * b ^ (2 * c + 1) * r ≤ b * b ^ (2 * c + 1) * b := by gcongr
          _ = b ^ (2 * c + 3) := by ring
      · exact one_le_pow₀ hb
    rw [List.prod_cons, Units.val_mul, List.length_cons]
    have e : g.1 * s.prod.1 - 1 = g.1 * (s.prod.1 - 1) + (g.1 - 1) := by noncomm_ring
    rw [e]
    have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
    refine MatrixLinearNs2280.add (matrix_linear_le_of_matrix_lem_60 v (e2.mul ih' (by linarith [hp (2 * c + 3)]) (mul_nonneg (pow_nonneg (by linarith) _) h0)) ?_)
      (matrix_linear_le_of_matrix_lem_60 v e1 ?_)
    · apply le_of_eq; rw [show (2 * c + 3) * (s.length + 1) = (2 * c + 3) + (2 * c + 3) * s.length by ring, pow_add]; ring
    · rw [show b * b ^ (2 * c + 1) = b ^ (2 * c + 2) by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by have := Nat.zero_le s.length; nlinarith)) h0

theorem matrix_linear_eq_lem_1784 {c : ℕ} {H : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c H) {w : GL (Fin n) K} (hm : PureShimura.L.MatrixLinearNs2814 L w.1) (hH : w.1 *ᵥ H = H)
    (hl : ∀ i x, x ∈ lo L H i → w.1 *ᵥ x - x ∈ lo L H (i - 1)) : w = 1 := by
  have key : ∀ i, wt L H i ≤ LinearMap.ker (w.1.mulVecLin - LinearMap.id) := by
    intro i x hx
    have h1 : w.1 *ᵥ x ∈ wt L H i := by
      rw [matrix_linear_iff_lem_706] at hx ⊢
      have := congrArg (· *ᵥ x) (hm H)
      simp only [← mulVec_mulVec, hH] at this
      rw [← this, hx, mulVec_smul]
    have h2 := matrix_linear_eq_zero_lem_734 L ((wt L H i).sub_mem h1 hx) (hl i x (matrix_linear_le_lem_878 L H i hx))
    simpa [sub_eq_zero] using h2
  have : (⊤ : Submodule K (IsPolynomialRingsEqPred490 n K)) ≤ LinearMap.ker (w.1.mulVecLin - LinearMap.id) :=
    hz.symm.le.trans (iSup₂_le fun i _ => key i)
  refine Units.ext (matrix_eq_lem_2320 fun x => ?_)
  have := this (Submodule.mem_top (x := x))
  simpa [sub_eq_zero] using this
end

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem matrix_linear_mem_lem_788 {H y : IsPolynomialRingsEqPred490 n K} {j : ℤ} (hy : y ∈ lo L H j) (k : ℕ) {x : IsPolynomialRingsEqPred490 n K} {l : ℤ} (hx : x ∈ lo L H l) :
    (ad L K y ^ k) *ᵥ x ∈ lo L H (l + k * j) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have := matrix_linear_mem_lem_72 L hy ih
    convert this using 2; push_cast; ring

theorem matrix_linear_eq_lem_9256 {A : CoreArithmeticNs1920 n K} {N : ℕ} (hN : A ^ N = 0) (h2 : 2 ≤ N) {x z : IsPolynomialRingsEqPred490 n K} (h1 : A *ᵥ x = z)
    (hz : A *ᵥ z = 0) : (IsNilpotent.exp A - 1) *ᵥ x = z := by
  rw [sum_mem_lem_378 hN (by omega), sum_mem_lem_862]
  obtain ⟨M, hM⟩ : ∃ M, N - 1 = M + 1 := ⟨N - 2, by omega⟩
  rw [hM, Finset.sum_range_succ']
  have : ∀ i ∈ Finset.range M, (((i + 1 + 1).factorial : ℚ)⁻¹ • A ^ (i + 1 + 1)) *ᵥ x = 0 := by
    intro i _
    rw [matrix_sum_mem_lem_18, pow_succ, ← mulVec_mulVec, h1, pow_succ, ← mulVec_mulVec, hz, mulVec_zero, smul_zero]
  rw [Finset.sum_eq_zero this, zero_add, matrix_sum_mem_lem_18]
  simp [h1]

theorem matrix_linear_mem_lem_2590 {H : IsPolynomialRingsEqPred490 n K} {π : CoreArithmeticNs1920 n K} {j : ℤ}
    (hπ : ∀ i, ∀ y ∈ wt L H i, (i ∈ ({j} : Set ℤ) → π *ᵥ y = y) ∧ (i ∉ ({j} : Set ℤ) → π *ᵥ y = 0))
    {e : IsPolynomialRingsEqPred490 n K} (he : e ∈ lo L H j) : π *ᵥ e ∈ wt L H j ∧ e - π *ᵥ e ∈ lo L H (j - 1) := by
  let W : Submodule K (IsPolynomialRingsEqPred490 n K) := (wt L H j).comap π.mulVecLin ⊓ (lo L H (j - 1)).comap (1 - π).mulVecLin
  have key : lo L H j ≤ W := by
    refine iSup₂_le fun l hl x hx => ?_
    simp only [W, Submodule.mem_inf, Submodule.mem_comap, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec]
    rcases hl.lt_or_eq with hl | hl
    · rw [(hπ l x hx).2 (by simp; omega)]
      exact ⟨Submodule.zero_mem _, by simpa using matrix_linear_le_lem_1916 L H (by omega) (matrix_linear_le_lem_878 L H l hx)⟩
    · subst hl
      rw [(hπ l x hx).1 (Set.mem_singleton _)]; exact ⟨hx, by simp⟩
  have := key he
  simp only [W, Submodule.mem_inf, Submodule.mem_comap, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec] at this
  exact this

theorem matrix_linear_mem_of_submodule_lem_180 {V : Submodule K (IsPolynomialRingsEqPred490 n K)} {A π : CoreArithmeticNs1920 n K} (hA : ∀ x ∈ V, A *ᵥ x ∈ V)
    (hπ : π ∈ Algebra.adjoin ℚ {A}) {x : IsPolynomialRingsEqPred490 n K} (hx : x ∈ V) : π *ᵥ x ∈ V := by
  induction hπ using Algebra.adjoin_induction generalizing x with
  | mem a ha => rw [Set.mem_singleton_iff.1 ha]; exact hA x hx
  | algebraMap q => rw [Algebra.algebraMap_eq_smul_one, matrix_sum_mem_lem_18, one_mulVec]; exact V.smul_mem _ hx
  | add a b _ _ iha ihb => rw [add_mulVec]; exact V.add_mem (iha hx) (ihb hx)
  | mul a b _ _ iha ihb => rw [← mulVec_mulVec]; exact iha (ihb hx)

omit [CharZero K] in
theorem matrix_linear_eq_lem_7106 {x : IsPolynomialRingsEqPred490 n K} {r : ℝ} (h : ConvexMeasureSitesNs v r x) : ConvexMeasureSitesNs v r (-x) := fun i => by
  simpa [AbsoluteValue.map_neg] using h i

omit [CharZero K] in
theorem matrix_linear_le_lem_1256 {x y : IsPolynomialRingsEqPred490 n K} {r : ℝ} (hx : ConvexMeasureSitesNs v r x) (hy : ConvexMeasureSitesNs v r y) : ConvexMeasureSitesNs v r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (matrix_linear_eq_lem_7106 v hy)

omit [CharZero K] in
theorem matrix_linear_prop_lem_720 {a : K} {x : IsPolynomialRingsEqPred490 n K} {s r : ℝ} (ha : v.ν a ≤ s) (h : ConvexMeasureSitesNs v r x) (hs : 0 ≤ s) :
    ConvexMeasureSitesNs v (s * r) (a • x) := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, map_mul]; exact mul_le_mul ha (h i) (v.ν.nonneg _) hs

theorem matrix_linear_prop_of_submodule_lem_60 {V : Submodule K (IsPolynomialRingsEqPred490 n K)} {H : IsPolynomialRingsEqPred490 n K} {r r' : ℝ} {s : List (GL (Fin n) K)}
    (hs : IsMatrixLinearExistsPred264 L v V H r s) (h : r ≤ r') : IsMatrixLinearExistsPred264 L v V H r' s := fun g hg => by
  obtain ⟨y, hy, hl, he⟩ := hs g hg; exact ⟨y, hy, matrix_linear_le_lem_1488 v hl h, he⟩

def matrixLinearDef_938 (c IsLogSumLePred8 d : ℕ) : ℕ := 3 + (2 + IsLogSumLePred8 + d) * (2 * c + 1) + IsLogSumLePred8 + 2 * d
def IsSubmoduleExistsPred6 (c IsLogSumLePred8 k : ℕ) : ℕ := (matrixLinearDef_938 c IsLogSumLePred8)^[k] 0
end

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem matrix_linear_eq_of_submodule_lem_140 {c IsLogSumLePred8 : ℕ} {b r : ℝ} (h_step_hyp_7150 : ConvexMeasureSitesNs2 L v c b) {V : Submodule K (IsPolynomialRingsEqPred490 n K)} (hV : Lie.Sub L V)
    {h : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c (-h)) (val_fld_5230 : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V)
    (h_step_hyp_30096 : ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K (-h)}, MatrixLinearNs2280 v (b ^ IsLogSumLePred8) π ∧
      ∀ i, ∀ y ∈ wt L (-h) i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = 0))
    (h0 : 0 ≤ r) (hr : r ≤ b) {m : IsPolynomialRingsEqPred490 n K} (hm : m ∈ V ⊓ lo L (-h) (-1)) (h_le_hyp_10594 : ConvexMeasureSitesNs v r m) :
    ∃ s : List (GL (Fin n) K), s.length = c ∧ IsMatrixLinearExistsPred264 L v V (-h) (b ^ (1 + IsLogSumLePred8 + IsSubmoduleExistsPred6 c IsLogSumLePred8 c) * r) s ∧
      s.prod.1 *ᵥ h = h + m := by
  have hb := matrix_linear_le_lem_2060 L v h_step_hyp_7150
  have hc : 2 ≤ c := by have := h_step_hyp_7150.1; omega
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have hF : ∀ d, d ≤ matrixLinearDef_938 c IsLogSumLePred8 d := fun d => by unfold matrixLinearDef_938; omega
  have hDs : ∀ k, IsSubmoduleExistsPred6 c IsLogSumLePred8 (k + 1) = matrixLinearDef_938 c IsLogSumLePred8 (IsSubmoduleExistsPred6 c IsLogSumLePred8 k) := fun k => by
    simp only [IsSubmoduleExistsPred6, Function.iterate_succ_apply']
  have h_eq_hyp_8532 : ∀ k ≤ c, IsSubmoduleExistsPred6 c IsLogSumLePred8 k ≤ IsSubmoduleExistsPred6 c IsLogSumLePred8 c := fun k hk =>
    (monotone_nat_of_le_succ fun k => by rw [hDs]; exact hF _) hk
  have inv : ∀ k, k ≤ c → ∃ s : List (GL (Fin n) K), ∃ e, s.length = k ∧
      IsMatrixLinearExistsPred264 L v V (-h) (b ^ (1 + IsLogSumLePred8 + IsSubmoduleExistsPred6 c IsLogSumLePred8 c) * r) s ∧ e ∈ V ∧ e ∈ lo L (-h) (-(k : ℤ) - 1) ∧
      ConvexMeasureSitesNs v (b ^ IsSubmoduleExistsPred6 c IsLogSumLePred8 k * r) e ∧ s.prod.1 *ᵥ h = h + m - e := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], m, rfl, fun g hg => by simp at hg, hm.1, by simpa using hm.2, by simpa [IsSubmoduleExistsPred6] using h_le_hyp_10594, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨s, e, hs1, det_eq_lem_132, he1, matrix_linear_eq_lem_6442, h_eq_hyp_1590, h_lt_hyp_2108⟩ := ih (by omega)
      set j : ℤ := -(k : ℤ) - 1 with hj
      obtain ⟨π, h_step_hyp_15080, h_sum_hyp_280, h_step_hyp_19342⟩ := h_step_hyp_30096 {j}
      have h_step_hyp_45388 : π *ᵥ e ∈ V := matrix_linear_mem_of_submodule_lem_180 val_fld_5230 h_step_hyp_15080 he1
      obtain ⟨h_eq_hyp_6708, matrix_linear_eq_lem_8968⟩ := matrix_linear_mem_lem_2590 L h_step_hyp_19342 matrix_linear_eq_lem_6442
      have combinatorics_graph_ne_zero_lem_98 : ConvexMeasureSitesNs v (b ^ IsLogSumLePred8 * (b ^ IsSubmoduleExistsPred6 c IsLogSumLePred8 k * r)) (π *ᵥ e) :=
        h_sum_hyp_280.suppCoeffDef h_eq_hyp_1590 (hp0 _) (mul_nonneg (hp0 _) h0)
      have hj0 : j ≠ 0 := by omega
      have h_step_hyp_49746 : v.ν ((j : K)⁻¹) ≤ b := abs_le_lem_1144 L v h_step_hyp_7150 hj0 (abs_le.2 ⟨by omega, by omega⟩)
      set p := π *ᵥ e with h_step_hyp_13888
      set y : IsPolynomialRingsEqPred490 n K := (j : K)⁻¹ • p with h_step_hyp_12596
      have h_step_hyp_45132 : (j : K) ≠ 0 := Int.cast_ne_zero.2 hj0
      have h_step_hyp_25694 : (j : K) • y = p := by rw [h_step_hyp_12596, smul_smul, mul_inv_cancel₀ h_step_hyp_45132, one_smul]
      have hyw : y ∈ wt L (-h) j := (wt L (-h) j).smul_mem _ h_eq_hyp_6708
      have hyv : y ∈ V := V.smul_mem _ h_step_hyp_45388
      have artin_galois_eq_lem_3756 : y ∈ lo L (-h) (-1) := matrix_linear_le_lem_1916 L (-h) (by omega) (matrix_linear_le_lem_878 L (-h) j hyw)
      set idealDerivDef_2 := IsSubmoduleExistsPred6 c IsLogSumLePred8 k
      set TensorLiouvilleNs130 : ℝ := b ^ (1 + IsLogSumLePred8 + idealDerivDef_2) * r with h_le_hyp_2508
      have h_step_hyp_21018 : ConvexMeasureSitesNs v TensorLiouvilleNs130 y := by
        have := matrix_linear_prop_lem_720 v h_step_hyp_49746 combinatorics_graph_ne_zero_lem_98 (by linarith)
        refine matrix_linear_le_lem_1488 v this (le_of_eq ?_)
        rw [h_le_hyp_2508, pow_add, pow_add, pow_one]; ring
      have hN := matrix_linear_eq_zero_lem_1146 L hz artin_galois_eq_lem_3756
      let g : GL (Fin n) K := (IsNilpotent.isUnit_exp ⟨2 * c + 1, hN⟩).unit
      have hg : WittSubspaceNs304 L y g := ⟨⟨2 * c + 1, hN⟩, IsUnit.unit_spec _⟩
      have hyh : ad L K y *ᵥ h = p := by
        rw [PureShimura.L.matrix_eq_lem_1910, ← Matrix.neg_mulVec, ← PureShimura.L.matrix_linear_eq_lem_11984, (matrix_linear_iff_lem_706 L).1 hyw, h_step_hyp_25694]
      have hyp : ad L K y *ᵥ p = 0 := by rw [← h_step_hyp_25694, mulVec_smul, PureShimura.L.matrix_linear_eq_zero_lem_986, smul_zero]
      have hgh : (g.1 - 1) *ᵥ h = p := by rw [hg.2]; exact matrix_linear_eq_lem_9256 hN (by omega) hyh hyp
      have h_step_hyp_3144 : m - e ∈ lo L (-h) (-1) :=
        (lo L (-h) (-1)).sub_mem hm.2 (matrix_linear_le_lem_1916 L (-h) (by omega) matrix_linear_eq_lem_6442)
      have hX : (g.1 - 1) *ᵥ (m - e) ∈ lo L (-h) (j - 1) := by
        rw [hg.2]
        refine matrix_linear_mem_of_submodule_lem_54 hN (by omega) (W := lo L (-h) (-1)) (fun i x hx => ?_) h_step_hyp_3144
        refine matrix_linear_le_lem_1916 L (-h) ?_ (matrix_linear_mem_lem_788 L (matrix_linear_le_lem_878 L (-h) j hyw) (i + 1) hx)
        push_cast
        have : (0 : ℤ) ≤ i := by positivity
        nlinarith
      have h_step_hyp_14060 : (g.1 - 1) *ᵥ (m - e) ∈ V := by
        rw [sub_mulVec, one_mulVec]
        have h_eventually_hyp_214 : m - e ∈ V := V.sub_mem hm.1 he1
        exact V.sub_mem (matrix_linear_mem_of_submodule_lem_248 L hV hz ⟨hyv, artin_galois_eq_lem_3756⟩ hg h_eventually_hyp_214) h_eventually_hyp_214
      set B : ℝ := b ^ (2 + IsLogSumLePred8 + idealDerivDef_2) with hB
      have h_le_hyp_8554 : TensorLiouvilleNs130 ≤ B := by
        rw [h_le_hyp_2508, hB, show 2 + IsLogSumLePred8 + idealDerivDef_2 = (1 + IsLogSumLePred8 + idealDerivDef_2) + 1 by ring, pow_succ]
        exact mul_le_mul_of_nonneg_left (by linarith) (hp0 _)
      have hgb : MatrixLinearNs2280 v (b * B ^ (2 * c + 1) * TensorLiouvilleNs130) (g.1 - 1) := by
        rw [hg.2]
        exact matrix_linear_prop_lem_438 v hN (by omega) (matrix_le_lem_42 L v h_step_hyp_21018 (mul_nonneg (hp0 _) h0)) (mul_nonneg (hp0 _) h0)
          h_le_hyp_8554 (hp _) (by linarith) (fun i hi => abs_ne_zero_lem_292 L v h_step_hyp_7150 (by omega))
      have h_step_hyp_23574 : ConvexMeasureSitesNs v (b ^ idealDerivDef_2 * r) (m - e) :=
        matrix_linear_le_lem_1256 v (matrix_linear_le_lem_1488 v h_le_hyp_10594 (by nlinarith [hp idealDerivDef_2])) h_eq_hyp_1590
      have h_le_hyp_11880 := hgb.suppCoeffDef h_step_hyp_23574 (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by rw [hB]; exact hp0 _) _))
        (mul_nonneg (hp0 _) h0)) (mul_nonneg (hp0 _) h0)
      set F := matrixLinearDef_938 c IsLogSumLePred8 idealDerivDef_2 with h_step_hyp_33128
      have mvpoly_poly_eq_lem_1986 : b ^ idealDerivDef_2 * r ≤ b ^ F * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (hF _)) h0
      have polynomial_rings_eq_lem_4406 : b ^ IsLogSumLePred8 * (b ^ idealDerivDef_2 * r) ≤ b ^ F * r := by
        rw [← mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by rw [h_step_hyp_33128]; unfold matrixLinearDef_938; omega)) h0
      have polynomial_rings_eq_lem_3516 : b * B ^ (2 * c + 1) * TensorLiouvilleNs130 * (b ^ idealDerivDef_2 * r) ≤ b ^ F * r := by
        have : b * B ^ (2 * c + 1) * TensorLiouvilleNs130 * (b ^ idealDerivDef_2 * r) ≤ b * B ^ (2 * c + 1) * TensorLiouvilleNs130 * (b ^ idealDerivDef_2 * b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (hp0 _))
            (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by rw [hB]; exact hp0 _) _)) (mul_nonneg (hp0 _) h0))
        refine this.trans (le_of_eq ?_)
        rw [hB, h_le_hyp_2508, h_step_hyp_33128]; unfold matrixLinearDef_938
        rw [← pow_mul]
        ring
      refine ⟨g :: s, e - p - (g.1 - 1) *ᵥ (m - e), by simp [hs1], ?_, ?_, ?_, ?_, ?_⟩
      · intro g' hg'
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact ⟨y, ⟨hyv, artin_galois_eq_lem_3756⟩, matrix_linear_le_lem_1488 v h_step_hyp_21018 (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hb (by have := h_eq_hyp_8532 k (by omega); omega)) h0), hg⟩
        · exact det_eq_lem_132 g' hg'
      · exact V.sub_mem (V.sub_mem he1 h_step_hyp_45388) h_step_hyp_14060
      · have e0 : (-((k + 1 : ℕ) : ℤ) - 1) = j - 1 := by rw [hj]; push_cast; ring
        rw [e0]
        exact (lo L (-h) (j - 1)).sub_mem matrix_linear_eq_lem_8968 hX
      · rw [hDs]
        exact matrix_linear_le_lem_1256 v (matrix_linear_le_lem_1256 v (matrix_linear_le_lem_1488 v h_eq_hyp_1590 mvpoly_poly_eq_lem_1986) (matrix_linear_le_lem_1488 v combinatorics_graph_ne_zero_lem_98 polynomial_rings_eq_lem_4406)) (matrix_linear_le_lem_1488 v h_le_hyp_11880 polynomial_rings_eq_lem_3516)
      · rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec, h_lt_hyp_2108, submodule_mem_lem_120,
          show h + m - e = h + (m - e) by abel, mulVec_add, hgh]
        abel
  obtain ⟨s, e, hs1, det_eq_lem_132, -, matrix_linear_eq_lem_6442, -, h_lt_hyp_2108⟩ := inv c le_rfl
  rw [matrix_linear_eq_lem_13256 L hz (by omega : -(c : ℤ) - 1 < -c), Submodule.mem_bot] at matrix_linear_eq_lem_6442
  exact ⟨s, hs1, det_eq_lem_132, by rw [h_lt_hyp_2108, matrix_linear_eq_lem_6442, sub_zero]⟩
end

theorem matrix_linear_eq_lem_1730 (hG : IsFinrankEqPred26) (hE : IsArtinGaloisExistsPred356) : IsArtinGaloisExistsPred586 := by
  intro c
  obtain ⟨IsLogSumLePred8, h_step_hyp_55322⟩ := hG c
  obtain ⟨polynomialRingsDef_178, hCE⟩ := hE c
  refine ⟨max (1 + IsLogSumLePred8 + IsSubmoduleExistsPred6 c IsLogSumLePred8 c) ((2 * c + 3) * c), ?_⟩
  intro n L K _ _ v b h_step_hyp_7150 V h r hz hh hV h_le_hyp_3440 h0 hr
  have hb := matrix_linear_le_lem_2060 L v h_step_hyp_7150
  have hz' := matrix_linear_eq_lem_7674 L hz
  have val_fld_5230 : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V := fun x hx => by
    rw [PureShimura.L.matrix_linear_eq_lem_11984, Matrix.neg_mulVec]; exact V.neg_mem (hV h h_le_hyp_3440 x hx)
  have h_step_hyp_30096 := h_step_hyp_55322 n L K v b h_step_hyp_7150 (-h) hz' (matrix_linear_eq_lem_7106 v hh)
  obtain ⟨h_det_hyp_70, -, -⟩ := hCE n L K v b h_step_hyp_7150
  refine ⟨fun m hm h_le_hyp_10594 => ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs1, det_eq_lem_132, h_le_hyp_13608⟩ := matrix_linear_eq_of_submodule_lem_140 L v h_step_hyp_7150 hV hz' val_fld_5230 h_step_hyp_30096 h0 hr hm h_le_hyp_10594
    exact ⟨s.prod, ⟨s, hs1.le, rfl, matrix_linear_prop_of_submodule_lem_60 L v det_eq_lem_132
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (le_max_left _ _)) h0)⟩, h_le_hyp_13608⟩
  obtain ⟨s, hs1, rfl, det_eq_lem_132⟩ := hu
  have h_step_hyp_5602 : IsMatrixLinearExistsPred264 L v V (-h) r s := det_eq_lem_132
  have hinv : IsMatrixLinearExistsPred264 L v V (-h) r (s.map (·⁻¹)).reverse := matrix_linear_prop_lem_482 L v h_step_hyp_5602
  have hpi : s.prod⁻¹ = ((s.map (·⁻¹)).reverse).prod := List.prod_inv_reverse s
  refine ⟨matrix_linear_mem_lem_1600 L v h_step_hyp_5602, ?_, ⟨(s.map (·⁻¹)).reverse, by simpa using hs1, hpi, hinv⟩, ?_,
    fun i y hy => matrix_linear_mem_lem_2570 L v hz' h_step_hyp_5602 hy, ?_⟩
  · refine matrix_linear_le_of_matrix_lem_60 v (matrix_linear_prop_lem_780 L v hz' h_step_hyp_7150 h0 hr h_step_hyp_5602) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb ((Nat.mul_le_mul_left _ hs1).trans (le_max_right _ _))) h0)
  · refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => matrix_linear_mem_lem_354 L v hV hz' h_step_hyp_5602 hx) fun x hx => ?_
    refine Submodule.mem_map.2 ⟨(s.prod⁻¹).1 *ᵥ x, ?_, ?_⟩
    · rw [hpi]; exact matrix_linear_mem_lem_354 L v hV hz' hinv hx
    · rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  · intro r' u' hu' he
    obtain ⟨s', -, rfl, hs'⟩ := hu'
    have hs'' : IsMatrixLinearExistsPred264 L v V (-h) r' s' := hs'
    have hw : s.prod⁻¹ * s'.prod = 1 := by
      have hmem : s.prod⁻¹ * s'.prod ∈ IsSubmoduleAbsExistsPred80 L K :=
        (IsSubmoduleAbsExistsPred80 L K).mul_mem ((IsSubmoduleAbsExistsPred80 L K).inv_mem (matrix_linear_mem_lem_1600 L v h_step_hyp_5602)) (matrix_linear_mem_lem_1600 L v hs'')
      have hm : PureShimura.L.MatrixLinearNs2814 L (s.prod⁻¹ * s'.prod).1 := ((Submonoid.mem_units_iff _ _).1 (h_det_hyp_70 hmem).1).1
      refine matrix_linear_eq_lem_1784 L hz' hm ?_ ?_
      · rw [Matrix.mulVec_neg, Units.val_mul, ← mulVec_mulVec, ← he, mulVec_mulVec, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mulVec]
      · intro i x hx
        have h1 := matrix_linear_mem_lem_2570 L v hz' hs'' hx
        have h2 : (s.prod⁻¹).1 *ᵥ x - x ∈ lo L (-h) (i - 1) := by rw [hpi]; exact matrix_linear_mem_lem_2570 L v hz' hinv hx
        have h3 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1) := by
          have h4 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) - (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1 - 1) := by
            rw [hpi]; exact matrix_linear_mem_lem_2570 L v hz' hinv h1
          have := (lo L (-h) (i - 1)).add_mem h1 (matrix_linear_le_lem_1916 L (-h) (by omega) h4)
          simpa using this
        have e : (s.prod⁻¹ * s'.prod).1 *ᵥ x - x = (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) + ((s.prod⁻¹).1 *ᵥ x - x) := by
          rw [Units.val_mul, ← mulVec_mulVec, mulVec_sub]; abel
        rw [e]
        exact (lo L (-h) (i - 1)).add_mem h3 h2
    exact (inv_mul_eq_one.1 hw)

theorem matrix_linear_eq_lem_12698 : IsArtinGaloisExistsPred586 := matrix_linear_eq_lem_1730 matrix_linear_eq_lem_3164 linear_recurrence_eq_lem_24

end PureShimura.CoreArithmeticNs2568
