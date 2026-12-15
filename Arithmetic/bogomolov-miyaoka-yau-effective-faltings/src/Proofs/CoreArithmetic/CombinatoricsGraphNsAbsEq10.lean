import Proofs.MatrixLinear.CombinatoricsGraphNsCoreArithmeticNs186

noncomputable section

namespace Arithmetic2.Parshin.CombinatoricsGraphNs

open Module

namespace index

variable {N : Type} [AddCommGroup N] [Module ℚ N]

lemma abs_eq_lem_10 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (x y : N) :
    B (r • x) y = (r : ℝ) * B x y := by
  rw [map_smul, LinearMap.smul_apply, Rat.smul_def]

lemma finrank_submodule_le_lem (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (x y : N) :
    B x (r • y) = (r : ℝ) * B x y := by
  rw [map_smul, Rat.smul_def]

lemma artin_galois_eq_lem_40 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (z x y : N) :
    B z (x + r • y) = B z x + (r : ℝ) * B z y := by
  rw [map_add, finrank_submodule_le_lem]

lemma core_arithmetic_eq_lem_24288 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (hs : ∀ D D', B D D' = B D' D) (r : ℚ) (x y : N) :
    B (x + r • y) (x + r • y) = B x x + 2 * (r : ℝ) * B x y + (r : ℝ) ^ 2 * B y y := by
  simp only [map_add, LinearMap.add_apply, abs_eq_lem_10, finrank_submodule_le_lem]
  rw [hs y x]
  ring

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] (Z : CoreArithmeticNs2644 K W N)

lemma polynomial_rings_lt_lem_40 (IsConvexMeasureExistsPred82 : Z.CoreArithmeticNs134) : 0 < Z.B Z.f Z.H := by
  rcases IsConvexMeasureExistsPred82.matrix_linear_eq_of_mvpoly_poly_lem_274.2.lt_or_eq with h | h
  · exact h
  · have := IsConvexMeasureExistsPred82.submoduleMatrixAbsDef Z.H h.symm
    linarith [IsConvexMeasureExistsPred82.matrix_linear_eq_of_mvpoly_poly_lem_274.1]

lemma core_arithmetic_le_lem_226 (IsConvexMeasureExistsPred82 : Z.CoreArithmeticNs134) (s : ℝ) (hs : 0 ≤ s) (D : N) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤ (Z.B Z.H D + s * Z.B Z.f D) ^ 2 := by
  have he := polynomial_rings_lt_lem_40 Z IsConvexMeasureExistsPred82
  obtain ⟨t, ht⟩ := IsConvexMeasureExistsPred82.rat D
  obtain ⟨p, hp⟩ := IsConvexMeasureExistsPred82.rat Z.H
  have hp0 : (p : ℝ) ≠ 0 := by rw [← hp]; exact he.ne'
  set r : ℚ := t / p with hr
  have matrix_linear_mem_lem_1702 : (t : ℝ) = (r : ℝ) * p := by
    rw [hr, Rat.cast_div]; field_simp
  have hf : Z.B Z.f (D + (-r) • Z.H) = 0 := by
    rw [artin_galois_eq_lem_40, ht, hp, matrix_linear_mem_lem_1702]; push_cast; ring
  have ha := IsConvexMeasureExistsPred82.submoduleMatrixAbsDef _ hf
  rw [core_arithmetic_eq_lem_24288 Z.B IsConvexMeasureExistsPred82.symm] at ha
  have hb := artin_galois_eq_lem_40 Z.B (-r) Z.H D Z.H
  rw [IsConvexMeasureExistsPred82.symm D Z.H] at ha
  rw [ht, matrix_linear_mem_lem_1702, ← hp]
  push_cast at ha
  have hh : 0 ≤ Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H := by nlinarith [IsConvexMeasureExistsPred82.matrix_linear_eq_of_mvpoly_poly_lem_274.1]
  nlinarith [sq_nonneg (Z.B Z.H D - r * Z.B Z.H Z.H - r * s * Z.B Z.f Z.H),
    mul_nonneg hh (by linarith : 0 ≤ -(Z.B D D + 2 * (-(r : ℝ)) * Z.B Z.H D
      + (-(r : ℝ)) ^ 2 * Z.B Z.H Z.H))]

lemma cone_2 (IsConvexMeasureExistsPred82 : Z.CoreArithmeticNs134) (P D : N) (hP : 0 < Z.B P P) (hfP : 0 < Z.B Z.f P)
    (hD : 0 < Z.B D D) (h_step_hyp_56208 : 0 ≤ Z.B P D) : 0 < Z.B Z.f D := by
  obtain ⟨t, ht⟩ := IsConvexMeasureExistsPred82.rat D
  obtain ⟨p, hp⟩ := IsConvexMeasureExistsPred82.rat P
  rcases lt_trichotomy (Z.B Z.f D) 0 with h | h | h
  · have hp0 : (p : ℝ) ≠ 0 := by rw [← hp]; exact hfP.ne'
    set r : ℚ := -t / p with hr
    have hrp : (r : ℝ) * p = -t := by rw [hr, Rat.cast_div]; field_simp; push_cast; ring
    have hr0 : 0 < (r : ℝ) := by
      rw [hr, Rat.cast_div]; push_cast
      exact div_pos (by rw [← ht]; linarith) (by rw [← hp]; exact hfP)
    have hf : Z.B Z.f (D + r • P) = 0 := by
      rw [artin_galois_eq_lem_40, ht, hp]; linarith
    have hE := IsConvexMeasureExistsPred82.submoduleMatrixAbsDef _ hf
    rw [core_arithmetic_eq_lem_24288 Z.B IsConvexMeasureExistsPred82.symm, IsConvexMeasureExistsPred82.symm D P] at hE
    nlinarith [mul_pos hr0 hr0, mul_nonneg hr0.le h_step_hyp_56208]
  · have := IsConvexMeasureExistsPred82.submoduleMatrixAbsDef D h
    linarith
  · exact h

lemma core_arithmetic_le_lem_6676 (IsConvexMeasureExistsPred82 : Z.CoreArithmeticNs134) (D : N) : 0 ≤ q Z D := by
  have := core_arithmetic_le_lem_226 Z IsConvexMeasureExistsPred82 0 le_rfl D
  unfold q
  simp only [mul_zero, zero_mul, add_zero] at this
  linarith

def matrix_linear_eq_of_mvpoly_poly_lem_274 (x y : N) : ℝ := Z.B Z.H x * Z.B Z.H y - Z.B Z.H Z.H * Z.B x y

lemma core_arithmetic_eq_lem_16788 (IsConvexMeasureExistsPred82 : Z.CoreArithmeticNs134) (r : ℚ) (x y : N) :
    q Z (x + r • y) = q Z y * ((r : ℝ) * r) + 2 * matrix_linear_eq_of_mvpoly_poly_lem_274 Z x y * r + q Z x := by
  unfold q matrix_linear_eq_of_mvpoly_poly_lem_274
  rw [core_arithmetic_eq_lem_24288 Z.B IsConvexMeasureExistsPred82.symm, artin_galois_eq_lem_40]
  ring

lemma core_arithmetic_le_lem (IsConvexMeasureExistsPred82 : Z.CoreArithmeticNs134) (x y : N) : matrix_linear_eq_of_mvpoly_poly_lem_274 Z x y ^ 2 ≤ q Z x * q Z y := by
  have key : ∀ r : ℝ, 0 ≤ q Z y * (r * r) + 2 * matrix_linear_eq_of_mvpoly_poly_lem_274 Z x y * r + q Z x := by
    intro r
    refine Rat.denseRange_cast.induction_on r ?_ ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · intro a
      rw [← core_arithmetic_eq_lem_16788 Z IsConvexMeasureExistsPred82]
      exact core_arithmetic_le_lem_6676 Z IsConvexMeasureExistsPred82 _
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

lemma core_arithmetic_le_lem_3304 (IsConvexMeasureExistsPred82 : Z.CoreArithmeticNs134) (x y : N) (u v : ℝ) (hu : 0 ≤ u) (core_arithmetic_eq_lem_15176 : 0 ≤ v)
    (hx : q Z x ≤ u ^ 2) (hy : q Z y ≤ v ^ 2) : q Z (x + y) ≤ (u + v) ^ 2 := by
  have e := core_arithmetic_eq_lem_16788 Z IsConvexMeasureExistsPred82 1 x y
  simp only [one_smul, Rat.cast_one, mul_one] at e
  have hc := core_arithmetic_le_lem Z IsConvexMeasureExistsPred82 x y
  have hxy : q Z x * q Z y ≤ u ^ 2 * v ^ 2 :=
    mul_le_mul hx hy (core_arithmetic_le_lem_6676 Z IsConvexMeasureExistsPred82 y) (sq_nonneg u)
  have huv : 0 ≤ u * v := mul_nonneg hu core_arithmetic_eq_lem_15176
  have hb : matrix_linear_eq_of_mvpoly_poly_lem_274 Z x y ≤ u * v := by
    rcases le_or_gt (matrix_linear_eq_of_mvpoly_poly_lem_274 Z x y) (u * v) with h | h
    · exact h
    · nlinarith
  rw [e]
  nlinarith

lemma core_arithmetic_prop_lem_8 (IsConvexMeasureExistsPred82 : Z.CoreArithmeticNs134) : ∀ (m : ℕ) (D : Fin m → N) (b : Fin m → ℝ),
    (∀ i, 0 ≤ b i ∧ q Z (D i) ≤ b i ^ 2) → q Z (∑ i, D i) ≤ (∑ i, b i) ^ 2 := by
  intro m
  induction m with
  | zero => intro D b _; simp [q]
  | succ m ih =>
    intro D b hb
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact core_arithmetic_le_lem_3304 Z IsConvexMeasureExistsPred82 _ _ _ _ (hb 0).1
      (Finset.sum_nonneg fun i _ => (hb i.succ).1) (hb 0).2
      (ih (fun i => D i.succ) (fun i => b i.succ) fun i => hb i.succ)

end index

theorem index : MatrixLinearNs550 := by
  intro K W N _ _ _ _ _ Z IsConvexMeasureExistsPred82
  exact ⟨index.polynomial_rings_lt_lem_40 Z IsConvexMeasureExistsPred82, index.core_arithmetic_le_lem_226 Z IsConvexMeasureExistsPred82, index.cone_2 Z IsConvexMeasureExistsPred82, index.core_arithmetic_prop_lem_8 Z IsConvexMeasureExistsPred82⟩

end Arithmetic2.Parshin.CombinatoricsGraphNs
