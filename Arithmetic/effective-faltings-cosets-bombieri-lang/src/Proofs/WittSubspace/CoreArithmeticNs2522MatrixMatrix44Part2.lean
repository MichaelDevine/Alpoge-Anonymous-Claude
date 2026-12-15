import Proofs.ConvexMeasure.ConvexMeasureNs1662DiffDiffOn
import Proofs.MatrixLinear.TorusFourierNs22MatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticUnitPart9

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open MvPolynomial NumberField Height Module Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def matrixMatrixDef_44 (M : ℕ) (Ω : Matrix ν ν ℂ) (b : CoreArithmeticStruct10 ν M) : ℂ :=
  matrixDef_518 Ω (matrixDef_680 b)

noncomputable def matrixSumMatrixDef_26 (Ω : Matrix ν ν ℂ) (a : MatrixStruct42 ν) (j : Option ν) : ℂ :=
  ∑' l : ν → ℤ, j.elim 1 (fun i => (l i : ℂ) + a.1 i) *
    wittSubspaceDef_304 ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) + (fun i =>
      2 * (l i : ℂ) + a.1 i) ⬝ᵥ matrixDef_856 a.2)

noncomputable def matrixDef_10 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : MatrixStruct42 ν) :
    Matrix (CoreArithmeticStruct10 ν N) (Option ν) ℂ :=
  of fun b j => wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 b) a) * matrixSumMatrixDef_26 Ω
    (a + matrixDef_680 b) j

noncomputable def core_arithmetic_nonempty_lem (N : ℕ) (Ω : Matrix ν ν ℂ) (a : MatrixStruct42 ν) (b : CoreArithmeticStruct10 ν N) : ℂ :=
  matrixDef_10 N Ω a b none

noncomputable def tangent_2 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : MatrixStruct42 ν) (I : Option ν →
    CoreArithmeticStruct10 ν N) : ℂ :=
  ((matrixDef_10 N Ω a).submatrix I id).det

noncomputable def core_arithmetic_eq_lem_118 (M : ℕ) (l : (ν → ℤ) × (ν → ℤ)) : MatrixStruct42 ν :=
  (M : ℝ)⁻¹ • wittSubspaceDef_170 l

end

def PolynomialRingsRepresentsNs {L ι : Type} [Field L] (i : L →+* ℂ) (y : ι → L) (v : ι → ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ v = κ • (i ∘ y)

structure WittSubspaceNs800 (g M : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  i : L →+* ℂ
  y : CoreArithmeticStruct10 (Fin g) M → L
  absDef_314 : ComplexAnalyticNs12 Ω
  root : ∃ ζ, i ζ = wittSubspaceDef_304 (1 / M ^ 2)
  core_arithmetic_prop_of_matrix_lem_110 : PolynomialRingsRepresentsNs i y (matrixMatrixDef_44 M Ω)

def CoreArithmeticNs1016 (g M : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (z : WittSubspaceNs800 g M L),
  logHeight z.y ≤ C (finrank ℚ L) * (1 + Real.log |(discr L : ℝ)|)

def IsWittSubspaceNeZeroPred26 (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop := ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ CoreArithmeticNs1016 g (M g) (C g)

def IsMatrixNeZeroPred2 (g N : ℕ) : Prop :=
  ∀ Ω : Matrix (Fin g) (Fin g) ℂ, ComplexAnalyticNs12 Ω → ∀ a, tangent_2 N Ω a ≠ 0

def LogHeightFinrankStruct6 (g N M c : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (z : WittSubspaceNs800 g M L) l w,
  PolynomialRingsRepresentsNs z.i w (tangent_2 N z.Ω (core_arithmetic_eq_lem_118 M l)) →
    (g + 2) * logHeight z.y ≤ logHeight w + c * finrank ℚ L

def IsComputableExistsPred72 : Prop := ∃ (N : ℕ → ℕ) (c : ℕ → ℕ → ℕ), Computable N ∧ Computable₂ c ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ IsMatrixNeZeroPred2 g (N g) ∧ ∀ M ≠ 0, N g ∣ M → LogHeightFinrankStruct6 g (N g) M (c g M)

def IsMvpolyPolyMatrixNeZeroPred10 : Prop :=
  ∀ (g N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (Q : MvPolynomial (CoreArithmeticStruct10 (Fin g) N) ℂ),
  ComplexAnalyticNs12 Ω →
  Q.IsHomogeneous k → (∀ a, eval (core_arithmetic_nonempty_lem N Ω a) Q = 0) →
    ∀ a j, ∑ b, eval (core_arithmetic_nonempty_lem N Ω a) (pderiv b Q) * matrixDef_10 N Ω a b j = 0

def IsLogHeightExistsPred : Prop :=
  ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : WittSubspaceNs800 g M L), M ≠ 0 → N ∣ M →
  ∀ l, ∃ x, PolynomialRingsRepresentsNs z.i x (core_arithmetic_nonempty_lem N z.Ω (core_arithmetic_eq_lem_118 M l)) ∧ logHeight x ≤ logHeight z.y

def AbelianHeightsNs196 : Prop := ∀ (g N M k r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (S : Finset (MvPolynomial (Fin r × CoreArithmeticStruct10 (Fin g) N) ℂ)), ComplexAnalyticNs12 Ω → Even N → M ≠ 0 →
    N * k.factorial ∣ M →
  ∑ H ∈ S, H.totalDegree ≤ k →
  (∀ H ∈ S, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
    ∃ a : Fin r → MatrixStruct42 (Fin g), eval (fun v => core_arithmetic_nonempty_lem N Ω (a v.1) v.2) H ≠ 0) →
  ∃ l : Fin r → _, ∀ H ∈ S, eval (fun v => core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M (l v.1)) v.2) H ≠ 0

def PolynomialRingsNs504 (k : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : WittSubspaceNs800 g M L),
  Even N → IsMatrixNeZeroPred2 g N → M ≠ 0 → N * (k g N).factorial ∣ M →
  ∃ (f : Option (Fin g) → CoreArithmeticStruct10 (Fin g) N) (d : ℕ) (ρ : CoreArithmeticStruct10 (Fin g) N →
    (Fin d → Option (Option (Fin g))) → L), d ≤ k g N ∧
    (∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (core_arithmetic_nonempty_lem N z.Ω a ∘ f) Q = 0) → Q = 0) ∧
    logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ k g N * (logHeight z.y + finrank ℚ L) ∧
    ∀ b ∉ Set.range f, let Q : MvPolynomial _ ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b f)
      (∀ a, eval (core_arithmetic_nonempty_lem N z.Ω a) Q = 0) ∧ ∃ a, eval (core_arithmetic_nonempty_lem N z.Ω a) (pderiv b Q) ≠ 0

def PolynomialRingsNs70 : Prop := ∀ (e : ℕ → ℕ) (k : ℕ → ℕ → ℕ), ∃ m r : ℕ → ℕ → ℕ,
  (Computable e → Computable₂ k → Computable₂ m ∧ Computable₂ r) ∧ ∀ C, WittSubspaceNs424.PolynomialRingsNs780 e C →
    IsMvpolyPolyMatrixNeZeroPred10 →
    IsLogHeightExistsPred → AbelianHeightsNs196 → PolynomialRingsNs504 k → ∀ g N c, N ≠ 0 → Even N → IsMatrixNeZeroPred2 g N →
      LogHeightFinrankStruct6 g N (N * (m g N + 1)) c →
        CoreArithmeticNs1016 g (N * (m g N + 1)) fun d => r g N * (c + 1) * d + ∑ n ∈ Finset.range (r g N), C n d

def IsComputableEqPred : Prop := ∀ e C, WittSubspaceNs424.PolynomialRingsNs780 e C →
  (∃ M C', IsWittSubspaceNeZeroPred26 M C' ∧ (Computable₂ C → ∀ g, Computable (C' g))) ∧
    (Computable e → Computable₂ C → ∃ M C', Computable M ∧ Computable₂ C' ∧ IsWittSubspaceNeZeroPred26 M C')

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

def IsIdealCardAbsExistsPred (a : MatrixStruct42 ν) (l : ν → ℤ) (i : ν) : ℂ := (l i : ℂ) + a.1 i

noncomputable def term (Ω : Matrix ν ν ℂ) (a : MatrixStruct42 ν) (l : ν → ℤ) : ℂ :=
  wittSubspaceDef_304 (IsIdealCardAbsExistsPred a l ⬝ᵥ Ω *ᵥ IsIdealCardAbsExistsPred a l + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ matrixDef_856 a.2)

omit [DecidableEq ν] in
theorem sum_eq_lem_1990 (a : MatrixStruct42 ν) (j : Option ν) :
    matrixSumMatrixDef_26 Ω a j = ∑' l, j.elim 1 (IsIdealCardAbsExistsPred a l) * term Ω a l := rfl

omit [DecidableEq ν] in
theorem exp_norm_eq_lem_48 (a : MatrixStruct42 ν) (l : ν → ℤ) : ‖term Ω a l‖ =
    Real.exp (-(Real.pi * ((fun i => (l i : ℝ) + a.1 i) ⬝ᵥ Ω.map im *ᵥ fun i =>
      (l i : ℝ) + a.1 i))) := by
  have e : IsIdealCardAbsExistsPred a l = matrixDef_856 fun i => (l i : ℝ) + a.1 i := by
    funext i; simp [IsIdealCardAbsExistsPred, matrixDef_856]
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = matrixDef_856 fun i => 2 * (l i : ℝ) + a.1 i := by
    funext i; simp [matrixDef_856]
  rw [term, diff_exp_norm_eq_lem, e, e', matrix_linear_eq_lem_8152, add_im, ofReal_im, add_zero,
    matrix_linear_eq_lem_6356, matrix_linear_eq_lem_6370]

omit [DecidableEq ν] in
theorem exp_norm_le_of_matrix_lem_8 (h : (Ω.map im).PosDef) (a : MatrixStruct42 ν) (R : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix ν ν ℂ,
    (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ l : ν → ℤ,
      Real.exp (R * ∑ i, |(l i : ℝ)|) * ‖term W a l‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨c, c0, hc⟩ := abs_sum_le_of_matrix_lem_2 h
  refine ⟨c / 2, by
    positivity, Real.exp ((|R| + 1) * ∑ i, |a.1 i| + (|R| + 1) ^ 2 / (4 * c)), fun W hW l => ?_⟩
  rw [exp_norm_eq_lem_48, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  set x : ν → ℝ := fun i => (l i : ℝ) + a.1 i with hx
  have h1 := hc x
  have h2 : |x ⬝ᵥ (W.map im - Ω.map im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
    refine abs_sum_le_lem_148 _ _ fun i => ?_
    change |(W.map im - Ω.map im) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact abs_sum_le_lem_148 _ _ fun j => (abs_im_le_norm (W i j - Ω i j)).trans (hW i j)
  have h3 : ∑ i, |(l i : ℝ)| ≤ ∑ i, |x i| + ∑ i, |a.1 i| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simpa [hx] using abs_sub (x i) (a.1 i)
  have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [sub_mulVec, dotProduct_sub] at h2
  generalize ∑ i, |x i| = s at h1 h2 h3
  have h4 : (|R| + 1) * s - (|R| + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 := by
    have : 0 ≤ (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (|R| + 1) * s + (|R| + 1) ^ 2 / (4 * c) := by field_simp; ring
    linarith
  have h5 : c / 2 * s ^ 2 ≤ x ⬝ᵥ W.map im *ᵥ x := by nlinarith [(abs_le.1 h2).1]
  have core_arithmetic_eq_lem_23628 := mul_le_mul Real.two_le_pi h5 (by positivity) Real.pi_pos.le
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ |R| + 1 by positivity)
  have h_dvd_hyp_98 := mul_le_mul_of_nonneg_right (le_abs_self R) t0
  linarith

omit [DecidableEq ν] in
theorem exp_norm_abs_le_lem_20 (a : MatrixStruct42 ν) (m : List ν) : ∃ K : ℝ, ∀ l : ν → ℤ,
    ‖(m.map (IsIdealCardAbsExistsPred a l)).prod‖ ≤ K * Real.exp (m.length * ∑ i, |(l i : ℝ)|) := by
  induction m with
  | nil => exact ⟨1, by simp⟩
  | cons i m ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨(1 + |a.1 i|) * K, fun l => ?_⟩
    have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : |(l i : ℝ)| ≤ ∑ i, |(l i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(l i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := Real.add_one_le_exp (∑ i, |(l i : ℝ)|)
    have h3 : ‖IsIdealCardAbsExistsPred a l i‖ ≤ (1 + |a.1 i|) * Real.exp (∑ i, |(l i : ℝ)|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_intCast, norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (a.1 i)]
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, Nat.cast_succ,
      add_mul (m.length : ℝ), one_mul,
      Real.exp_add]
    exact (mul_le_mul h3 (hK l) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem norm_eq_lem_406 (h : (Ω.map im).PosDef) (a : MatrixStruct42 ν) (m : List ν) :
    Summable fun l => ‖(m.map (IsIdealCardAbsExistsPred a l)).prod * term Ω a l‖ := by
  obtain ⟨K, hK⟩ := exp_norm_abs_le_lem_20 a m
  obtain ⟨ε, ε0, K', hK'⟩ := exp_norm_le_of_matrix_lem_8 h a m.length
  refine (exp_abs_sum_eq_lem_6.mul_left (|K| * K')).of_nonneg_of_le (fun _ =>
    norm_nonneg _) fun l => ?_
  rw [norm_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK' Ω (fun i j => by
    simpa using ε0.le) l) (abs_nonneg K))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hK l).trans
    (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)) (norm_nonneg _)

theorem norm_eq_lem_266 (h : (Ω.map im).PosDef) (a : MatrixStruct42 ν) (j : Option ν) :
    Summable fun l => ‖j.elim 1 (IsIdealCardAbsExistsPred a l) * term Ω a l‖ := by
  simpa using norm_eq_lem_406 h a j.toList |>.congr fun l => by cases j <;> simp

omit [DecidableEq ν] in
theorem witt_subspace_eq_lem_2744 (h : Ω.IsSymm) (a : MatrixStruct42 ν) : matrixSumMatrixDef_26 Ω a none = matrixDef_518 Ω a := by
  rw [sum_eq_lem_1990, matrixDef_518, matrixSumMatrixDef_28, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : IsIdealCardAbsExistsPred a l = (fun i => (l i : ℂ)) + matrixDef_856 a.1 := rfl
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = (fun i => (l i : ℂ)) + (fun i =>
    (l i : ℂ)) + matrixDef_856 a.1 := by
    funext i; simp [matrixDef_856, two_mul]
  rw [Option.elim_none, one_mul, term, ← matrix_linear_eq_lem_13108, e, e']
  simp only [matrixDef_640, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
  rw [matrix_linear_eq_of_matrix_lem_204 h (matrixDef_856 a.1) (fun i => (l i : ℂ))]
  congr 1
  ring

omit [DecidableEq ν] in
theorem witt_subspace_eq_lem_2892 (a : MatrixStruct42 ν) (l : (ν → ℤ) × (ν → ℤ)) (j : Option ν) :
    matrixSumMatrixDef_26 Ω (a + wittSubspaceDef_170 l) j = wittSubspaceDef_304 ((l.1 ⬝ᵥ l.2 : ℤ) + wittSubspaceDef_82 a
      (wittSubspaceDef_170 l)) * matrixSumMatrixDef_26 Ω a j := by
  rw [sum_eq_lem_1990, sum_eq_lem_1990, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    j.elim 1 (IsIdealCardAbsExistsPred a n) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : IsIdealCardAbsExistsPred (a + wittSubspaceDef_170 l) n = IsIdealCardAbsExistsPred a (n + l.1) := by
    funext i; simp [IsIdealCardAbsExistsPred, wittSubspaceDef_170]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + wittSubspaceDef_170 l).1 i) ⬝ᵥ matrixDef_856
    (a + wittSubspaceDef_170 l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + wittSubspaceDef_82 a (wittSubspaceDef_170 l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ matrixDef_856 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, wittSubspaceDef_82, matrixDef_856, wittSubspaceDef_170, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← matrix_linear_eq_lem_13108, ← add_assoc,
    matrix_linear_eq_lem_13108 _ (2 * _),
    sum_prod_mem_lem_124, mul_one, add_left_comm]

end CoreArithmeticNs2522

end

section

open ExplicitBounds.ConvexMeasureNs1662 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem analytic_eq_of_diff_on_diff_lem_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E}
    (hU : IsOpen U) {W : E → Matrix ν ν ℂ} (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U)
    (h : ∀ u ∈ U, ((W u).map im).PosDef) (a : MatrixStruct42 ν) (j : Option ν) :
      AnalyticOnNhd ℂ (fun u => matrixSumMatrixDef_26 (W u) a j) U := by
  simp only [sum_eq_lem_1990]
  refine analytic_sum_eq_of_diff_on_diff_lem_2 hU (fun l =>
    DifferentiableOn.const_mul (diff_eq_lem_22.comp_differentiableOn ?_) _) fun u hu => ?_
  · simp only [dotProduct, mulVec]
    exact (DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul
      (DifferentiableOn.fun_sum fun j _ => (hW i j).mul_const _) _).add_const _
  · obtain ⟨ε, hε, K, hK⟩ := exp_norm_le_of_matrix_lem_8 (h u hu) a j.toList.length
    obtain ⟨K', hK'⟩ := exp_norm_abs_le_lem_20 a j.toList
    have h1 : ∀ᶠ x in 𝓝 u, ∀ i j, ‖W x i j - W u i j‖ ≤ ε := by
      simp only [Filter.eventually_all]
      intro i j
      filter_upwards [Metric.tendsto_nhds.1 ((hW i j).continuousOn.continuousAt
        (hU.mem_nhds hu)).tendsto ε hε]
        with x hx using ((dist_eq_norm _ _).symm.trans_lt hx).le
    refine ⟨fun l => |K'| * (K * Real.exp (-∑ i, |(l i : ℝ)|)),
      (exp_abs_sum_eq_lem_6.mul_left _).mul_left _, ?_⟩
    filter_upwards [h1] with x hx l
    have h2 : ‖j.elim 1 (IsIdealCardAbsExistsPred a l)‖ ≤ |K'| * Real.exp (j.toList.length * ∑ i, |(l i : ℝ)|) :=
      (le_of_eq (by cases j <;> simp)).trans ((hK' l).trans (by gcongr; exact le_abs_self _))
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hK _ hx l) (abs_nonneg _)))

theorem has_deriv_sum_eq_of_norm_lem_2 {ι : Type} {c t : ι → ℂ} {u : ι →
    ℝ} {r : ℝ} (hr : 0 < r) (hu : Summable u)
    (hb : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) r, ‖wittSubspaceDef_304 (s * c l) * t l‖ ≤ u l) :
    HasDerivAt (fun s => ∑' l, wittSubspaceDef_304 (s * c l) * t l) (Real.pi * I * ∑' l, c l * t l) 0 := by
  have hd : ∀ l, DifferentiableOn ℂ (fun s => wittSubspaceDef_304 (s * c l) * t l) (Metric.ball 0 r) := fun l =>
    ((diff_eq_lem_22.comp (by fun_prop)).mul_const _).differentiableOn
  have h1 := (differentiableOn_tsum_of_summable_norm hu hd Metric.isOpen_ball hb).differentiableAt
    (Metric.ball_mem_nhds 0 hr)
  have h2 := hasSum_deriv_of_summable_norm hu hd Metric.isOpen_ball hb (Metric.mem_ball_self hr)
  have h3 : ∀ l, deriv (fun s => wittSubspaceDef_304 (s * c l) * t l) 0 = Real.pi * I * (c l * t l) :=
    fun l => by
    have := ((((hasDerivAt_id (0 : ℂ)).mul_const (c l)).const_mul (Real.pi * I)).cexp.mul_const
      (t l)).deriv
    simpa [wittSubspaceDef_304, mul_assoc] using this
  simp only [h3] at h2
  rw [← tsum_mul_left, h2.tsum_eq]
  exact h1.hasDerivAt

theorem has_deriv_sum_eq_of_matrix_lem_6 (h : (Ω.map im).PosDef) (D : Matrix ν ν ℂ) (a : MatrixStruct42 ν) :
    HasDerivAt (fun s : ℂ => matrixSumMatrixDef_26 (Ω + s • D) a none)
      (Real.pi * I * ∑' l, (IsIdealCardAbsExistsPred a l ⬝ᵥ D *ᵥ IsIdealCardAbsExistsPred a l) * term Ω a l) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := exp_norm_le_of_matrix_lem_8 h a 0
  have e : ∀ (s : ℂ) l, term (Ω + s • D) a l = wittSubspaceDef_304 (s * (IsIdealCardAbsExistsPred a l ⬝ᵥ D *ᵥ IsIdealCardAbsExistsPred a l)) * term
    Ω a l := fun s l => by
    rw [term, term, ← matrix_linear_eq_lem_13108, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : ν × ν, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [sum_eq_lem_1990, Option.elim, one_mul, e]
  refine has_deriv_sum_eq_of_norm_lem_2 (div_pos hε h0) (exp_abs_sum_eq_lem_6.mul_left K) fun l s hs =>
    ?_
  rw [mem_ball_zero_iff, lt_div_iff₀ h0] at hs
  simpa [e] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : ν × ν => ‖D p.1 p.2‖) (fun _ _ =>
      norm_nonneg _) (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.le) l

theorem sum_eq_lem_550 (h : Ω.IsSymm) (c a : MatrixStruct42 ν) :
    complex_analytic_prop_lem_48 1 c (matrixDef_518 Ω) a =
    wittSubspaceDef_304 (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a) * ∑' l,
      wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred c l ⬝ᵥ matrixDef_640 Ω a)) * term Ω c l := by
  rw [complex_analytic_prop_lem_48, ← witt_subspace_eq_lem_2744 h, sum_eq_lem_1990, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e₁ : IsIdealCardAbsExistsPred (a + c) l = matrixDef_856 a.1 + IsIdealCardAbsExistsPred c l :=
    funext fun i => by simp [IsIdealCardAbsExistsPred, matrixDef_856]; ring
  have e₂ : ∀ b : MatrixStruct42 ν,
    (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • IsIdealCardAbsExistsPred b l - matrixDef_856 b.1 := fun b =>
    funext fun i => by simp [IsIdealCardAbsExistsPred, matrixDef_856]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [Option.elim, one_mul, ← matrix_linear_eq_lem_13108, wittSubspaceDef_82, matrixDef_640, ofReal_sub,
    ← matrix_linear_eq_lem_8152, ofReal_one,
    Prod.fst_add, Prod.snd_add, matrix_linear_eq_lem_12696, mulVec_add, add_dotProduct, dotProduct_add,
      two_smul, sub_dotProduct,
    matrix_linear_eq_of_matrix_lem_204 h (matrixDef_856 a.1) (IsIdealCardAbsExistsPred c l),
      dotProduct_comm (matrixDef_856 c.2)]
  congr 1
  ring

theorem has_deriv_deriv_eq_of_diff_lem_6 (h : (Ω.map im).PosDef) (c : MatrixStruct42 ν) (z : ν → ℂ) :
    HasDerivAt (fun s : ℂ => ∑' l, wittSubspaceDef_304 (s * (2 * (IsIdealCardAbsExistsPred c l ⬝ᵥ z))) * term Ω c l)
      (2 * Real.pi * I * ((fun i => matrixSumMatrixDef_26 Ω c (some i)) ⬝ᵥ z)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := exp_norm_le_of_matrix_lem_8 h c (Real.pi * (2 * ‖z‖))
  have h1 := has_deriv_sum_eq_of_norm_lem_2 (c := fun l => 2 * (IsIdealCardAbsExistsPred c l ⬝ᵥ z)) (t := term Ω c) one_pos
    ((exp_abs_sum_eq_lem_6.mul_left K).mul_left (Real.exp (Real.pi * (2 * ‖z‖) * ∑ i,
      |c.1 i|))) fun l s hs => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by
        simpa using hε.le) l) (Real.exp_pos _).le)
      rw [norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, diff_exp_norm_eq_lem, ← mul_add,
        ← Finset.sum_add_distrib,
        mul_assoc, ← mul_neg]
      gcongr
      have h2 : ‖IsIdealCardAbsExistsPred c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, mul_comm, add_comm]
        exact mul_le_mul (norm_le_pi_norm z i) ((norm_add_le _ _).trans (by
          simp)) (norm_nonneg _) (norm_nonneg _)
      refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
      exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  convert h1 using 1
  have h3 : HasSum (fun l => ∑ i, IsIdealCardAbsExistsPred c l i * term Ω c l * z i) ((fun i =>
    matrixSumMatrixDef_26 Ω c (some i)) ⬝ᵥ z) :=
    hasSum_sum fun i _ => (norm_eq_lem_266 h c (some i)).of_norm.hasSum.mul_right _
  rw [← h3.tsum_eq, mul_comm 2, mul_right_comm _ 2, mul_assoc _ 2, ← tsum_mul_left (a := 2)]
  congr 2
  funext l
  rw [dotProduct, mul_assoc, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

theorem has_deriv_eq_lem_10 (h : ComplexAnalyticNs12 Ω) (c a : MatrixStruct42 ν) :
    HasDerivAt (fun t : ℝ => complex_analytic_prop_lem_48 1 c (matrixDef_518 Ω) (t • a))
    (2 * Real.pi * I * ((fun i => matrixSumMatrixDef_26 Ω c (some i)) ⬝ᵥ matrixDef_640 Ω a)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => wittSubspaceDef_304 (s * s * (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a))) 0
    0 := by
    simpa [wittSubspaceDef_304] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const
      (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := HasDerivAt.comp_ofReal (z := 0) (h1.mul (has_deriv_deriv_eq_of_diff_lem_6 h.2 c (matrixDef_640 Ω a)))
  convert h2 using 1
  · funext t
    simp only [sum_eq_lem_550 h.1, matrix_linear_eq_lem_10492, Prod.smul_fst, matrix_linear_eq_lem_13950,
      smul_dotProduct, dotProduct_smul,
      smul_eq_mul, Pi.mul_apply, mul_assoc, mul_left_comm (t : ℂ) 2]
  · simp [wittSubspaceDef_304]

end CoreArithmeticNs2522

end
