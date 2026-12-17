module

public import Proofs.Matrix.MatrixDetComplex57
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

namespace AuxNs4386.AuxNs1531

open Matrix

def aux_decl_411 {R : Type*} {g : ℕ} (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => R) (Fin.cases (motive := fun _ => R) a u j)
      (fun i' => Fin.cases (motive := fun _ => R) (v i') (B i') j) i

section Block

variable {R : Type*} {g : ℕ}

@[simp] theorem eq_of_matrix_lem_931 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    aux_decl_411 a u v B 0 0 = a := by simp [aux_decl_411]

@[simp] theorem eq_of_matrix_lem_161 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (j : Fin g) :
    aux_decl_411 a u v B 0 j.succ = u j := by simp [aux_decl_411]

@[simp] theorem eq_of_matrix_lem_949 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (i : Fin g) :
    aux_decl_411 a u v B i.succ 0 = v i := by simp [aux_decl_411]

@[simp] theorem eq_of_matrix_lem_316 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (i j : Fin g) :
    aux_decl_411 a u v B i.succ j.succ = B i j := by simp [aux_decl_411]

theorem eq_of_matrix_lem_907 {A B : Matrix (Fin (g + 1)) (Fin (g + 1)) R} (h_step_44196 : A 0 0 = B 0 0)
    (h0s : ∀ j : Fin g, A 0 j.succ = B 0 j.succ) (hs0 : ∀ i : Fin g, A i.succ 0 = B i.succ 0)
    (hss : ∀ i j : Fin g, A i.succ j.succ = B i.succ j.succ) : A = B := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact h_step_44196
  · exact h0s j
  · exact hs0 i
  · exact hss i j

@[simp] theorem eq_of_matrix_lem_284 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (aux_decl_411 a u v B).submatrix Fin.succ Fin.succ = B := by
  ext i j; simp

theorem eq_of_matrix_lem_187 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (aux_decl_411 a u v B)ᵀ = aux_decl_411 a v u Bᵀ := by
  apply eq_of_matrix_lem_907 <;> intros <;> simp

theorem eq_of_matrix_lem_791 {S : Type*} (f : R → S) (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (aux_decl_411 a u v B).map f = aux_decl_411 (f a) (fun j => f (u j)) (fun i => f (v i)) (B.map f) := by
  apply eq_of_matrix_lem_907 <;> intros <;> simp

theorem aux_lem_15618 [CommRing R] (a a' : R) (u v u' v' : Fin g → R) (B B' : Matrix (Fin g) (Fin g) R) :
    aux_decl_411 a u v B * aux_decl_411 a' u' v' B' =
      aux_decl_411 (a * a' + u ⬝ᵥ v') (a • u' + u ᵥ* B') (a' • v + B *ᵥ v') (vecMulVec v u' + B * B') := by
  apply eq_of_matrix_lem_907 <;> intros <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct, vecMul, mulVec, vecMulVec_apply]; try ring)

theorem det_eq_of_matrix_lem_10 [CommRing R] (a : R) (u : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (aux_decl_411 a u 0 B).det = a * B.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove_zero]

theorem matrix_eq_lem_29 [CommRing R] : (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) R) = aux_decl_411 1 0 0 1 := by
  apply eq_of_matrix_lem_907
  · simp
  · intro j; simp [one_apply, (Fin.succ_ne_zero j).symm]
  · intro i; simp [one_apply, Fin.succ_ne_zero i]
  · intro i j; simp [one_apply]

theorem aux_eq_lem_16178 [CommRing R] (y : R) (d : Fin g → R) :
    diagonal (Fin.cons y d : Fin (g + 1) → R) = aux_decl_411 y 0 0 (diagonal d) := by
  apply eq_of_matrix_lem_907
  · simp
  · intro j; simp [(Fin.succ_ne_zero j).symm]
  · intro i; simp [Fin.succ_ne_zero i]
  · intro i j; simp [diagonal_apply]

end Block

theorem det_eq_of_matrix_lem_7 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := by
  have h := RingHom.map_det (Int.castRingHom ℝ) U
  simpa [RingHom.mapMatrix_apply] using h.symm

theorem eq_of_matrix_lem_397 {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) :
    (U * W).map ((↑) : ℤ → ℝ) = U.map ((↑) : ℤ → ℝ) * W.map ((↑) : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

theorem eq_of_matrix_lem_828 {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    congr (U * W) Y = congr W (congr U Y) := by
  simp only [congr, eq_of_matrix_lem_397, transpose_mul, Matrix.mul_assoc]

theorem of_matrix_det_lem_6 {n : ℕ} {P Y : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) (hY : Y.PosDef) :
    (Pᵀ * Y * P).PosDef := by
  have hinj : Function.Injective P.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hP)
  simpa [conjTranspose_eq_transpose_of_trivial] using hY.conjTranspose_mul_mul_same hinj

theorem of_matrix_det_lem_7 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosDef) : (congr U Y).PosDef := by
  have aux_sym_6395 : IsUnit (U.map ((↑) : ℤ → ℝ)).det := by
    rw [det_eq_of_matrix_lem_7]; simpa using hU.map (Int.castRingHom ℝ)
  exact of_matrix_det_lem_6 aux_sym_6395 hY

def aux_sym_9137 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℤ) : ℝ :=
  (fun i => (x i : ℝ)) ⬝ᵥ Y *ᵥ (fun i => (x i : ℝ))

theorem eq_of_matrix_lem_390 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    congr U Y i i = aux_sym_9137 Y (fun k => U k i) := by
  simp only [congr, aux_sym_9137, Matrix.mul_apply, transpose_apply, map_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem norm_le_of_matrix_lem_7 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : Fin n → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : Fin n → ℝ => x ⬝ᵥ Y *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1, one_pos, fun x => by simp [Subsingleton.elim x 0]⟩
  · obtain ⟨x0, hx0, aux_sym_2099⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
    have h_step_47415 : ‖x0‖ = 1 := by simpa using hx0
    have h_step_8317 : x0 ≠ 0 := fun h => by simp [h] at h_step_47415
    have hpos : 0 < x0 ⬝ᵥ Y *ᵥ x0 := by simpa using hY.dotProduct_mulVec_pos h_step_8317
    refine ⟨_, hpos, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
    have h1 := isMinOn_iff.mp aux_sym_2099 _ hu
    have key : (‖x‖⁻¹ • x) ⬝ᵥ Y *ᵥ (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
      simp [Matrix.mulVec_smul, smul_eq_mul]; ring
    simp only [key] at h1
    calc (x0 ⬝ᵥ Y *ᵥ x0) * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = x ⬝ᵥ Y *ᵥ x := by field_simp

theorem matrix_det_le_lem_33 {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hY : Y.PosDef) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U.det ∧
      ∀ U' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U'.det → congr U Y 0 0 ≤ congr U' Y 0 0 := by
  obtain ⟨m, hm, h_step_50965⟩ := norm_le_of_matrix_lem_7 Y hY
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = congr 1 Y 0 0 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = ⌈1 + B / m⌉ := ⟨_, rfl⟩
  let s : Set (Fin (n + 1) → ℤ) :=
    {x | (∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U.det ∧ (fun k => U k 0) = x) ∧ aux_sym_9137 Y x ≤ B}
  have hfin : s.Finite := by
    refine (Fintype.piFinset fun _ => Finset.Icc (-K) K).finite_toSet.subset ?_
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h1 : m * ‖(fun k => (x k : ℝ))‖ ^ 2 ≤ B := le_trans (h_step_50965 _) hx.2
    have h2 : |(x i : ℝ)| ≤ ‖(fun k => (x k : ℝ))‖ := by
      have := norm_le_pi_norm (fun k => (x k : ℝ)) i
      simpa [Real.norm_eq_abs] using this
    have h3 : ‖(fun k => (x k : ℝ))‖ ^ 2 ≤ B / m := by
      rw [le_div_iff₀ hm]; linarith
    have h4 : |(x i : ℝ)| ≤ 1 + B / m := by
      nlinarith [abs_nonneg (x i : ℝ), norm_nonneg (fun k => (x k : ℝ))]
    have h5 : |(x i : ℝ)| ≤ (K : ℝ) := by rw [hK]; exact h4.trans (Int.le_ceil _)
    have aux_sym_10106 : |x i| ≤ K := by exact_mod_cast h5
    exact abs_le.mp aux_sym_10106
  have aux_sym_8036 : s.Nonempty :=
    ⟨fun k => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) k 0, ⟨1, by simp, rfl⟩,
      by rw [hB, eq_of_matrix_lem_390]⟩
  obtain ⟨a, ⟨⟨U, hU, rfl⟩, h_step_13424⟩, h_step_35323⟩ := Set.exists_min_image s (aux_sym_9137 Y) hfin aux_sym_8036
  refine ⟨U, hU, fun U' hU' => ?_⟩
  rw [eq_of_matrix_lem_390, eq_of_matrix_lem_390]
  by_cases h : aux_sym_9137 Y (fun k => U' k 0) ≤ B
  · exact h_step_35323 _ ⟨⟨U', hU', rfl⟩, h⟩
  · linarith [not_le.mp h]

def matrixDetDef_32 (g : ℕ) : Prop :=
  ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      ∃ (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, N i i = 1) ∧ (∀ i j, j < i → N i j = 0) ∧
        (∀ i j, i < j → |N i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧
        (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧ congr U Y = Nᵀ * diagonal d * N

theorem aux_lem_31237 : matrixDetDef_32 0 := by
  intro Y _
  refine ⟨1, by simp, 1, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, ?_⟩
  ext i; exact i.elim0

theorem eq_of_matrix_lem_330 {g : ℕ} (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ) (hN1 : ∀ i, N i i = 1)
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

theorem aux_lem_4772 (g : ℕ) (ih : matrixDetDef_32 g) : matrixDetDef_32 (g + 1) := by
  intro Y hY
  obtain ⟨aux_sym_7338, h_step_23455, aux_sym_2099⟩ := matrix_det_le_lem_33 Y hY
  obtain ⟨aux_sym_6754, h_step_18555⟩ : ∃ aux_sym_6754, aux_sym_6754 = congr aux_sym_7338 Y := ⟨_, rfl⟩
  have h_step_40752 : aux_sym_6754.PosDef := by rw [h_step_18555]; exact of_matrix_det_lem_7 aux_sym_7338 h_step_23455 hY
  obtain ⟨y, h_step_54288⟩ : ∃ y, y = aux_sym_6754 0 0 := ⟨_, rfl⟩
  obtain ⟨r, h_step_7004⟩ : ∃ r : Fin g → ℝ, r = fun j => aux_sym_6754 0 j.succ := ⟨_, rfl⟩
  obtain ⟨T, h_step_51921⟩ : ∃ T, T = aux_sym_6754.submatrix Fin.succ Fin.succ := ⟨_, rfl⟩
  have hy : 0 < y := by rw [h_step_54288]; exact h_step_40752.diag_pos
  have hsym : ∀ i j, aux_sym_6754 j i = aux_sym_6754 i j := fun i j => by simpa using h_step_40752.isHermitian.apply i j
  have h_step_53186 : aux_sym_6754 = aux_decl_411 y r r T := by
    apply eq_of_matrix_lem_907
    · simp [h_step_54288]
    · intro j; simp [h_step_7004]
    · intro i; simp [h_step_7004, hsym 0 i.succ]
    · intro i j; simp [h_step_51921]
  obtain ⟨S, h_step_25761⟩ : ∃ S : Matrix (Fin g) (Fin g) ℝ, S = T - vecMulVec (y⁻¹ • r) r := ⟨_, rfl⟩
  have hcan : y • (y⁻¹ • r) = r := smul_inv_smul₀ hy.ne' r
  have h_step_46470 : (aux_decl_411 1 (-(y⁻¹ • r)) 0 1)ᵀ * aux_sym_6754 * aux_decl_411 1 (-(y⁻¹ • r)) 0 1 = aux_decl_411 y 0 0 S := by
    rw [h_step_53186, eq_of_matrix_lem_187, aux_lem_15618, aux_lem_15618]
    have hz : y • -(y⁻¹ • r) + r = 0 := by rw [smul_neg, hcan, neg_add_cancel]
    congr 1
    · simp
    · simp [smul_neg, hcan]
    · simp [smul_neg, hcan]
    · rw [h_step_25761]
      simp only [transpose_one, one_mulVec, smul_neg, hcan,
        neg_add_cancel, Matrix.mul_one, Matrix.one_mul]
      ext i j; simp [vecMulVec_apply]; ring
  have h_step_7666 : (aux_decl_411 y 0 0 S).PosDef := by
    rw [← h_step_46470]
    refine of_matrix_det_lem_6 ?_ h_step_40752
    rw [det_eq_of_matrix_lem_10, det_one, mul_one]; exact isUnit_one
  have hS : S.PosDef := by simpa using h_step_7666.submatrix (Fin.succ_injective g)
  obtain ⟨V, hV, N', d', h_step_25149, h_step_43383, h_step_8465, h_step_7978, h_step_51426, h_step_52900⟩ := ih S hS
  obtain ⟨aux_sym_8656, hVr⟩ : ∃ aux_sym_8656, aux_sym_8656 = V.map ((↑) : ℤ → ℝ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = r ᵥ* aux_sym_8656 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin g → ℤ, t = fun j => round (-(y⁻¹ * w j)) := ⟨_, rfl⟩
  obtain ⟨tr, aux_sym_6778⟩ : ∃ tr : Fin g → ℝ, tr = fun j => (t j : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, h_step_51294⟩ : ∃ n : Fin g → ℝ, n = tr + y⁻¹ • w := ⟨_, rfl⟩
  have hn : ∀ j, |n j| ≤ 1 / 2 := by
    intro j
    have h := abs_sub_round (-(y⁻¹ * w j))
    have he : n j = -(-(y⁻¹ * w j) - (round (-(y⁻¹ * w j)) : ℝ)) := by
      simp [h_step_51294, aux_sym_6778, ht]
    rw [he, abs_neg]; exact h
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, W = aux_decl_411 1 t 0 V := ⟨_, rfl⟩
  have h_step_26508 : IsUnit W.det := by rw [hW, det_eq_of_matrix_lem_10, one_mul]; exact hV
  have h_step_17504 : IsUnit (aux_sym_7338 * W).det := by rw [det_mul]; exact h_step_23455.mul h_step_26508
  have hWr : W.map ((↑) : ℤ → ℝ) = aux_decl_411 1 tr 0 aux_sym_8656 := by
    rw [hW, hVr, aux_sym_6778]
    apply eq_of_matrix_lem_907 <;> intros <;> simp
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ, N = aux_decl_411 1 n 0 N' := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin (g + 1) → ℝ, d = Fin.cons y d' := ⟨_, rfl⟩
  have hQ : N'ᵀ * diagonal d' * N' = aux_sym_8656ᵀ * T * aux_sym_8656 - vecMulVec (y⁻¹ • w) w := by
    rw [← h_step_52900, congr, ← hVr, h_step_25761, Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul,
      mulVec_transpose, hw]
    congr 2
    ext j; simp [vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  have h_step_33604 : Nᵀ * diagonal d * N = aux_decl_411 y (y • n) (y • n) (vecMulVec (y • n) n + N'ᵀ * diagonal d' * N') := by
    rw [hN, hd, aux_eq_lem_16178, eq_of_matrix_lem_187, aux_lem_15618, aux_lem_15618]
    congr 1
    · simp
    · simp
    · simp
    · ext i j; simp [vecMulVec_apply]
  have h_step_12015 : congr (aux_sym_7338 * W) Y = Nᵀ * diagonal d * N := by
    rw [eq_of_matrix_lem_828, ← h_step_18555, h_step_33604]
    change (W.map ((↑) : ℤ → ℝ))ᵀ * aux_sym_6754 * W.map ((↑) : ℤ → ℝ) = _
    rw [hWr, h_step_53186, eq_of_matrix_lem_187, aux_lem_15618, aux_lem_15618, hQ]
    have h_step_36821 : y • n = y • tr + w := by rw [h_step_51294, smul_add, smul_inv_smul₀ hy.ne']
    congr 1
    · simp
    · rw [h_step_36821, hw]; simp
    · rw [h_step_36821, hw]; simp [mulVec_transpose]
    · rw [Matrix.add_mul, vecMulVec_mul, mulVec_transpose, ← hw]
      ext i j
      simp [vecMulVec_apply, h_step_51294]
      field_simp
      ring
  refine ⟨aux_sym_7338 * W, h_step_17504, N, d, ?_, ?_, ?_, ?_, ?_, h_step_12015⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hN]
    · simp [hN, h_step_25149]
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · exact absurd hij (Fin.not_lt_zero _)
    · simp [hN]
    · simp only [hN, eq_of_matrix_lem_316]; exact h_step_43383 i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · simp only [hN, eq_of_matrix_lem_161]; exact hn j
    · exact absurd hij (Fin.not_lt_zero _)
    · simp only [hN, eq_of_matrix_lem_316]; exact h_step_8465 i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [hd] using hy
    · simpa [hd] using h_step_7978 i
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · simp at hij
    · have hj : (j : ℕ) = 0 := by simp [Fin.val_succ] at hij; omega
      have hle : congr aux_sym_7338 Y 0 0 ≤ congr (aux_sym_7338 * W) Y j.succ j.succ := by
        have h := aux_sym_2099 ((aux_sym_7338 * W).submatrix id (Equiv.swap 0 j.succ)) (by
          rw [det_permute']; exact IsUnit.mul (by simp) h_step_17504)
        rw [eq_of_matrix_lem_390, eq_of_matrix_lem_390]      at h
        rw [eq_of_matrix_lem_390, eq_of_matrix_lem_390]
        simpa [Matrix.submatrix_apply, Equiv.swap_apply_left] using h
      rw [← h_step_18555, ← h_step_54288, h_step_12015, h_step_33604, eq_of_matrix_lem_316, Matrix.add_apply, vecMulVec_apply,
        eq_of_matrix_lem_330 N' d' h_step_25149 h_step_43383 j hj] at hle
      have hnj := hn j
      have hsq : n j * n j ≤ 1 / 4 := by
        have := abs_mul_abs_self (n j)
        nlinarith [abs_nonneg (n j)]
      have h_step_38186 := h_step_7978 j
      simp only [hd, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at hle ⊢
      nlinarith [mul_le_mul_of_nonneg_left hsq hy.le]
    · simp [Fin.val_succ] at hij
    · simp only [hd, Fin.cons_succ]
      exact h_step_51426 i j (by simpa [Fin.val_succ] using hij)

theorem aux_lem_5291 : matrixDetDef_28 := by
  intro g
  induction g with
  | zero => exact aux_lem_31237
  | succ g ih => exact aux_lem_4772 g ih

end AuxNs4386.AuxNs1531
