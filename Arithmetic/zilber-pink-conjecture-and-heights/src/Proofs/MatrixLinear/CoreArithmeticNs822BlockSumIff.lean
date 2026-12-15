module

public import Proofs.MatrixLinear.CoreArithmeticNs822Congr
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.Round
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MatrixLinearNs1754.CoreArithmeticNs822

open Matrix

def sum_iff_lem {R : Type*} {g : ℕ} (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => R) (Fin.cases (motive := fun _ => R) a u j)
      (fun i' => Fin.cases (motive := fun _ => R) (v i') (B i') j) i

section Block

variable {R : Type*} {g : ℕ}

@[simp] theorem matrix_linear_eq_of_matrix_lem_1410 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    sum_iff_lem a u v B 0 0 = a := by simp [sum_iff_lem]

@[simp] theorem matrix_linear_eq_of_matrix_lem_246 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (j : Fin g) :
    sum_iff_lem a u v B 0 j.succ = u j := by simp [sum_iff_lem]

@[simp] theorem matrix_linear_eq_of_matrix_lem_1448 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (i : Fin g) :
    sum_iff_lem a u v B i.succ 0 = v i := by simp [sum_iff_lem]

@[simp] theorem matrix_linear_eq_of_matrix_lem_480 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (i j : Fin g) :
    sum_iff_lem a u v B i.succ j.succ = B i j := by simp [sum_iff_lem]

theorem matrix_linear_eq_of_matrix_lem_1378 {A B : Matrix (Fin (g + 1)) (Fin (g + 1)) R} (h_step_hyp_49946 : A 0 0 = B 0 0)
    (h0s : ∀ j : Fin g, A 0 j.succ = B 0 j.succ) (hs0 : ∀ i : Fin g, A i.succ 0 = B i.succ 0)
    (hss : ∀ i j : Fin g, A i.succ j.succ = B i.succ j.succ) : A = B := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact h_step_hyp_49946
  · exact h0s j
  · exact hs0 i
  · exact hss i j

@[simp] theorem matrix_linear_eq_of_matrix_lem_440 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (sum_iff_lem a u v B).submatrix Fin.succ Fin.succ = B := by
  ext i j; simp

theorem matrix_linear_eq_of_matrix_lem_292 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (sum_iff_lem a u v B)ᵀ = sum_iff_lem a v u Bᵀ := by
  apply matrix_linear_eq_of_matrix_lem_1378 <;> intros <;> simp

theorem matrix_linear_eq_of_matrix_lem_1196 {S : Type*} (f : R → S) (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (sum_iff_lem a u v B).map f = sum_iff_lem (f a) (fun j => f (u j)) (fun i => f (v i)) (B.map f) := by
  apply matrix_linear_eq_of_matrix_lem_1378 <;> intros <;> simp

theorem matrix_linear_eq_of_matrix_lem_680 [CommRing R] (a a' : R) (u v u' v' : Fin g → R) (B B' : Matrix (Fin g) (Fin g) R) :
    sum_iff_lem a u v B * sum_iff_lem a' u' v' B' =
      sum_iff_lem (a * a' + u ⬝ᵥ v') (a • u' + u ᵥ* B') (a' • v + B *ᵥ v') (vecMulVec v u' + B * B') := by
  apply matrix_linear_eq_of_matrix_lem_1378 <;> intros <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct, vecMul, mulVec, vecMulVec_apply]; try ring)

theorem det_eq_of_matrix_lem_44 [CommRing R] (a : R) (u : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (sum_iff_lem a u 0 B).det = a * B.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove_zero]

theorem matrix_eq_lem_220 [CommRing R] : (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) R) = sum_iff_lem 1 0 0 1 := by
  apply matrix_linear_eq_of_matrix_lem_1378
  · simp
  · intro j; simp [one_apply, (Fin.succ_ne_zero j).symm]
  · intro i; simp [one_apply, Fin.succ_ne_zero i]
  · intro i j; simp [one_apply]

theorem matrix_linear_eq_lem_13678 [CommRing R] (y : R) (d : Fin g → R) :
    diagonal (Fin.cons y d : Fin (g + 1) → R) = sum_iff_lem y 0 0 (diagonal d) := by
  apply matrix_linear_eq_of_matrix_lem_1378
  · simp
  · intro j; simp [(Fin.succ_ne_zero j).symm]
  · intro i; simp [Fin.succ_ne_zero i]
  · intro i j; simp [diagonal_apply]

end Block

theorem det_eq_of_matrix_lem_26 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := by
  have h := RingHom.map_det (Int.castRingHom ℝ) U
  simpa [RingHom.mapMatrix_apply] using h.symm

theorem matrix_linear_eq_of_matrix_lem_620 {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) :
    (U * W).map ((↑) : ℤ → ℝ) = U.map ((↑) : ℤ → ℝ) * W.map ((↑) : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

theorem matrix_linear_eq_of_matrix_lem_1250 {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    congr (U * W) Y = congr W (congr U Y) := by
  simp only [congr, matrix_linear_eq_of_matrix_lem_620, transpose_mul, Matrix.mul_assoc]

theorem matrix_linear_prop_of_matrix_det_lem_6 {n : ℕ} {P Y : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) (hY : Y.PosDef) :
    (Pᵀ * Y * P).PosDef := by
  have hinj : Function.Injective P.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hP)
  simpa [conjTranspose_eq_transpose_of_trivial] using hY.conjTranspose_mul_mul_same hinj

theorem matrix_linear_prop_of_matrix_det_lem_8 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosDef) : (congr U Y).PosDef := by
  have diff_det_eq_of_matrix_lem_6 : IsUnit (U.map ((↑) : ℤ → ℝ)).det := by
    rw [det_eq_of_matrix_lem_26]; simpa using hU.map (Int.castRingHom ℝ)
  exact matrix_linear_prop_of_matrix_det_lem_6 diff_det_eq_of_matrix_lem_6 hY

def matrixMatrixDef_250 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℤ) : ℝ :=
  (fun i => (x i : ℝ)) ⬝ᵥ Y *ᵥ (fun i => (x i : ℝ))

theorem matrix_linear_eq_of_matrix_lem_610 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    congr U Y i i = matrixMatrixDef_250 Y (fun k => U k i) := by
  simp only [congr, matrixMatrixDef_250, Matrix.mul_apply, transpose_apply, map_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem norm_le_of_matrix_lem_38 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : Fin n → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : Fin n → ℝ => x ⬝ᵥ Y *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1, one_pos, fun x => by simp [Subsingleton.elim x 0]⟩
  · obtain ⟨x0, hx0, artin_galois_exists_of_submodule_matrix_lem⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
    have h_norm_hyp_142 : ‖x0‖ = 1 := by simpa using hx0
    have h_ne_zero_hyp_268 : x0 ≠ 0 := fun h => by simp [h] at h_norm_hyp_142
    have hpos : 0 < x0 ⬝ᵥ Y *ᵥ x0 := by simpa using hY.dotProduct_mulVec_pos h_ne_zero_hyp_268
    refine ⟨_, hpos, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
    have h1 := isMinOn_iff.mp artin_galois_exists_of_submodule_matrix_lem _ hu
    have key : (‖x‖⁻¹ • x) ⬝ᵥ Y *ᵥ (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
      simp [Matrix.mulVec_smul, smul_eq_mul]; ring
    simp only [key] at h1
    calc (x0 ⬝ᵥ Y *ᵥ x0) * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = x ⬝ᵥ Y *ᵥ x := by field_simp

theorem matrix_det_le_lem_42 {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hY : Y.PosDef) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U.det ∧
      ∀ U' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U'.det → congr U Y 0 0 ≤ congr U' Y 0 0 := by
  obtain ⟨m, hm, h_witt_hyp_30⟩ := norm_le_of_matrix_lem_38 Y hY
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = congr 1 Y 0 0 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = ⌈1 + B / m⌉ := ⟨_, rfl⟩
  let s : Set (Fin (n + 1) → ℤ) :=
    {x | (∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U.det ∧ (fun k => U k 0) = x) ∧ matrixMatrixDef_250 Y x ≤ B}
  have hfin : s.Finite := by
    refine (Fintype.piFinset fun _ => Finset.Icc (-K) K).finite_toSet.subset ?_
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h1 : m * ‖(fun k => (x k : ℝ))‖ ^ 2 ≤ B := le_trans (h_witt_hyp_30 _) hx.2
    have h2 : |(x i : ℝ)| ≤ ‖(fun k => (x k : ℝ))‖ := by
      have := norm_le_pi_norm (fun k => (x k : ℝ)) i
      simpa [Real.norm_eq_abs] using this
    have h3 : ‖(fun k => (x k : ℝ))‖ ^ 2 ≤ B / m := by
      rw [le_div_iff₀ hm]; linarith
    have h4 : |(x i : ℝ)| ≤ 1 + B / m := by
      nlinarith [abs_nonneg (x i : ℝ), norm_nonneg (fun k => (x k : ℝ))]
    have h5 : |(x i : ℝ)| ≤ (K : ℝ) := by rw [hK]; exact h4.trans (Int.le_ceil _)
    have core_arithmetic_eq_lem_23628 : |x i| ≤ K := by exact_mod_cast h5
    exact abs_le.mp core_arithmetic_eq_lem_23628
  have coeff_ne_zero_of_val_lem : s.Nonempty :=
    ⟨fun k => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) k 0, ⟨1, by simp, rfl⟩,
      by rw [hB, matrix_linear_eq_of_matrix_lem_610]⟩
  obtain ⟨a, ⟨⟨U, hU, rfl⟩, h_step_hyp_15194⟩, h_step_hyp_40030⟩ := Set.exists_min_image s (matrixMatrixDef_250 Y) hfin coeff_ne_zero_of_val_lem
  refine ⟨U, hU, fun U' hU' => ?_⟩
  rw [matrix_linear_eq_of_matrix_lem_610, matrix_linear_eq_of_matrix_lem_610]
  by_cases h : matrixMatrixDef_250 Y (fun k => U' k 0) ≤ B
  · exact h_step_hyp_40030 _ ⟨⟨U', hU', rfl⟩, h⟩
  · linarith [not_le.mp h]

def IsMatrixDetAbsExistsPred12 (g : ℕ) : Prop :=
  ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      ∃ (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, N i i = 1) ∧ (∀ i j, j < i → N i j = 0) ∧
        (∀ i j, i < j → |N i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧
        (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧ congr U Y = Nᵀ * diagonal d * N

theorem matrix_eq_zero_lem_284 : IsMatrixDetAbsExistsPred12 0 := by
  intro Y _
  refine ⟨1, by simp, 1, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, ?_⟩
  ext i; exact i.elim0

theorem matrix_linear_eq_of_matrix_lem_494 {g : ℕ} (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ) (hN1 : ∀ i, N i i = 1)
    (hN2 : ∀ i j, j < i → N i j = 0) (j : Fin g) (hj : (j : ℕ) = 0) :
    (Nᵀ * diagonal d * N) j j = d j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [mul_diagonal, hN1]
  · intro k _ hk
    have hlt : j < k := by
      rw [Fin.lt_def, hj]
      exact Nat.pos_of_ne_zero fun h => hk (Fin.ext (h.trans hj.symm))
    simp [mul_diagonal, hN2 k j hlt]
  · simp

theorem matrix_linear_eq_lem_2004 (g : ℕ) (ih : IsMatrixDetAbsExistsPred12 g) : IsMatrixDetAbsExistsPred12 (g + 1) := by
  intro Y hY
  obtain ⟨IsArtinGaloisEqPred1428, h_le_hyp_6554, artin_galois_exists_of_submodule_matrix_lem⟩ := matrix_det_le_lem_42 Y hY
  obtain ⟨MatrixLinearNs1718, h_step_hyp_20976⟩ : ∃ MatrixLinearNs1718, MatrixLinearNs1718 = congr IsArtinGaloisEqPred1428 Y := ⟨_, rfl⟩
  have h_le_hyp_11368 : MatrixLinearNs1718.PosDef := by rw [h_step_hyp_20976]; exact matrix_linear_prop_of_matrix_det_lem_8 IsArtinGaloisEqPred1428 h_le_hyp_6554 hY
  obtain ⟨y, h_step_hyp_61354⟩ : ∃ y, y = MatrixLinearNs1718 0 0 := ⟨_, rfl⟩
  obtain ⟨r, h_step_hyp_7974⟩ : ∃ r : Fin g → ℝ, r = fun j => MatrixLinearNs1718 0 j.succ := ⟨_, rfl⟩
  obtain ⟨T, h_step_hyp_58650⟩ : ∃ T, T = MatrixLinearNs1718.submatrix Fin.succ Fin.succ := ⟨_, rfl⟩
  have hy : 0 < y := by rw [h_step_hyp_61354]; exact h_le_hyp_11368.diag_pos
  have hsym : ∀ i j, MatrixLinearNs1718 j i = MatrixLinearNs1718 i j := fun i j => by simpa using h_le_hyp_11368.isHermitian.apply i j
  have h_step_hyp_60082 : MatrixLinearNs1718 = sum_iff_lem y r r T := by
    apply matrix_linear_eq_of_matrix_lem_1378
    · simp [h_step_hyp_61354]
    · intro j; simp [h_step_hyp_7974]
    · intro i; simp [h_step_hyp_7974, hsym 0 i.succ]
    · intro i j; simp [h_step_hyp_58650]
  obtain ⟨S, h_step_hyp_29150⟩ : ∃ S : Matrix (Fin g) (Fin g) ℝ, S = T - vecMulVec (y⁻¹ • r) r := ⟨_, rfl⟩
  have hcan : y • (y⁻¹ • r) = r := smul_inv_smul₀ hy.ne' r
  have h_eq_hyp_8100 : (sum_iff_lem 1 (-(y⁻¹ • r)) 0 1)ᵀ * MatrixLinearNs1718 * sum_iff_lem 1 (-(y⁻¹ • r)) 0 1 = sum_iff_lem y 0 0 S := by
    rw [h_step_hyp_60082, matrix_linear_eq_of_matrix_lem_292, matrix_linear_eq_of_matrix_lem_680, matrix_linear_eq_of_matrix_lem_680]
    have hz : y • -(y⁻¹ • r) + r = 0 := by rw [smul_neg, hcan, neg_add_cancel]
    congr 1
    · simp
    · simp [smul_neg, hcan]
    · simp [smul_neg, hcan]
    · rw [h_step_hyp_29150]
      simp only [transpose_one, one_mulVec, smul_neg, hcan,
        neg_add_cancel, Matrix.mul_one, Matrix.one_mul]
      ext i j; simp [vecMulVec_apply]; ring
  have h_eq_hyp_1322 : (sum_iff_lem y 0 0 S).PosDef := by
    rw [← h_eq_hyp_8100]
    refine matrix_linear_prop_of_matrix_det_lem_6 ?_ h_le_hyp_11368
    rw [det_eq_of_matrix_lem_44, det_one, mul_one]; exact isUnit_one
  have hS : S.PosDef := by simpa using h_eq_hyp_1322.submatrix (Fin.succ_injective g)
  obtain ⟨V, hV, N', d', h_le_hyp_7014, h_le_hyp_12070, h_card_le_hyp_52, h_le_hyp_2170, h_step_hyp_58124, h_mem_hyp_4116⟩ := ih S hS
  obtain ⟨MatrixLinearNs2262, hVr⟩ : ∃ MatrixLinearNs2262, MatrixLinearNs2262 = V.map ((↑) : ℤ → ℝ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = r ᵥ* MatrixLinearNs2262 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin g → ℤ, t = fun j => round (-(y⁻¹ * w j)) := ⟨_, rfl⟩
  obtain ⟨tr, matrix_linear_mem_lem_1702⟩ : ∃ tr : Fin g → ℝ, tr = fun j => (t j : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, h_step_hyp_57984⟩ : ∃ n : Fin g → ℝ, n = tr + y⁻¹ • w := ⟨_, rfl⟩
  have hn : ∀ j, |n j| ≤ 1 / 2 := by
    intro j
    have h := abs_sub_round (-(y⁻¹ * w j))
    have he : n j = -(-(y⁻¹ * w j) - (round (-(y⁻¹ * w j)) : ℝ)) := by
      simp [h_step_hyp_57984, matrix_linear_mem_lem_1702, ht]
    rw [he, abs_neg]; exact h
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, W = sum_iff_lem 1 t 0 V := ⟨_, rfl⟩
  have h_det_hyp_52 : IsUnit W.det := by rw [hW, det_eq_of_matrix_lem_44, one_mul]; exact hV
  have h_step_hyp_19772 : IsUnit (IsArtinGaloisEqPred1428 * W).det := by rw [det_mul]; exact h_le_hyp_6554.mul h_det_hyp_52
  have hWr : W.map ((↑) : ℤ → ℝ) = sum_iff_lem 1 tr 0 MatrixLinearNs2262 := by
    rw [hW, hVr, matrix_linear_mem_lem_1702]
    apply matrix_linear_eq_of_matrix_lem_1378 <;> intros <;> simp
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ, N = sum_iff_lem 1 n 0 N' := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin (g + 1) → ℝ, d = Fin.cons y d' := ⟨_, rfl⟩
  have hQ : N'ᵀ * diagonal d' * N' = MatrixLinearNs2262ᵀ * T * MatrixLinearNs2262 - vecMulVec (y⁻¹ • w) w := by
    rw [← h_mem_hyp_4116, congr, ← hVr, h_step_hyp_29150, Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul,
      mulVec_transpose, hw]
    congr 2
    ext j; simp [vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  have h_step_hyp_38058 : Nᵀ * diagonal d * N = sum_iff_lem y (y • n) (y • n) (vecMulVec (y • n) n + N'ᵀ * diagonal d' * N') := by
    rw [hN, hd, matrix_linear_eq_lem_13678, matrix_linear_eq_of_matrix_lem_292, matrix_linear_eq_of_matrix_lem_680, matrix_linear_eq_of_matrix_lem_680]
    congr 1
    · simp
    · simp
    · simp
    · ext i j; simp [vecMulVec_apply]
  have h_zmod_eq_hyp_14 : congr (IsArtinGaloisEqPred1428 * W) Y = Nᵀ * diagonal d * N := by
    rw [matrix_linear_eq_of_matrix_lem_1250, ← h_step_hyp_20976, h_step_hyp_38058]
    change (W.map ((↑) : ℤ → ℝ))ᵀ * MatrixLinearNs1718 * W.map ((↑) : ℤ → ℝ) = _
    rw [hWr, h_step_hyp_60082, matrix_linear_eq_of_matrix_lem_292, matrix_linear_eq_of_matrix_lem_680, matrix_linear_eq_of_matrix_lem_680, hQ]
    have h_step_hyp_41738 : y • n = y • tr + w := by rw [h_step_hyp_57984, smul_add, smul_inv_smul₀ hy.ne']
    congr 1
    · simp
    · rw [h_step_hyp_41738, hw]; simp
    · rw [h_step_hyp_41738, hw]; simp [mulVec_transpose]
    · rw [Matrix.add_mul, vecMulVec_mul, mulVec_transpose, ← hw]
      ext i j
      simp [vecMulVec_apply, h_step_hyp_57984]
      field_simp
      ring
  refine ⟨IsArtinGaloisEqPred1428 * W, h_step_hyp_19772, N, d, ?_, ?_, ?_, ?_, ?_, h_zmod_eq_hyp_14⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hN]
    · simp [hN, h_le_hyp_7014]
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · exact absurd hij (Fin.not_lt_zero _)
    · simp [hN]
    · simp only [hN, matrix_linear_eq_of_matrix_lem_480]; exact h_le_hyp_12070 i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · simp only [hN, matrix_linear_eq_of_matrix_lem_246]; exact hn j
    · exact absurd hij (Fin.not_lt_zero _)
    · simp only [hN, matrix_linear_eq_of_matrix_lem_480]; exact h_card_le_hyp_52 i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [hd] using hy
    · simpa [hd] using h_le_hyp_2170 i
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · simp at hij
    · have hj : (j : ℕ) = 0 := by simp [Fin.val_succ] at hij; omega
      have hle : congr IsArtinGaloisEqPred1428 Y 0 0 ≤ congr (IsArtinGaloisEqPred1428 * W) Y j.succ j.succ := by
        have h := artin_galois_exists_of_submodule_matrix_lem ((IsArtinGaloisEqPred1428 * W).submatrix id (Equiv.swap 0 j.succ)) (by
          rw [det_permute']; exact IsUnit.mul (by simp) h_step_hyp_19772)
        rw [matrix_linear_eq_of_matrix_lem_610, matrix_linear_eq_of_matrix_lem_610]      at h
        rw [matrix_linear_eq_of_matrix_lem_610, matrix_linear_eq_of_matrix_lem_610]
        simpa [Matrix.submatrix_apply, Equiv.swap_apply_left] using h
      rw [← h_step_hyp_20976, ← h_step_hyp_61354, h_zmod_eq_hyp_14, h_step_hyp_38058, matrix_linear_eq_of_matrix_lem_480, Matrix.add_apply, vecMulVec_apply,
        matrix_linear_eq_of_matrix_lem_494 N' d' h_le_hyp_7014 h_le_hyp_12070 j hj] at hle
      have hnj := hn j
      have hsq : n j * n j ≤ 1 / 4 := by
        have := abs_mul_abs_self (n j)
        nlinarith [abs_nonneg (n j)]
      have h_eq_hyp_6644 := h_le_hyp_2170 j
      simp only [hd, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at hle ⊢
      nlinarith [mul_le_mul_of_nonneg_left hsq hy.le]
    · simp [Fin.val_succ] at hij
    · simp only [hd, Fin.cons_succ]
      exact h_step_hyp_58124 i j (by simpa [Fin.val_succ] using hij)

theorem abs_eq_lem_272 : IsMatrixDetAbsExistsPred10 := by
  intro g
  induction g with
  | zero => exact matrix_eq_zero_lem_284
  | succ g ih => exact matrix_linear_eq_lem_2004 g ih

end MatrixLinearNs1754.CoreArithmeticNs822
