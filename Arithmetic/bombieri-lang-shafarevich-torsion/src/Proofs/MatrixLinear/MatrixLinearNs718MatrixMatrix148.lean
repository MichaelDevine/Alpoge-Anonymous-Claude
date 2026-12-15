import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

set_option linter.unusedSectionVars false
open Module Matrix ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K.MatrixLinearNs718

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def matrixMatrixDef_148 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ := U.map Int.cast

def matrixMatrixDef_288 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ Y *ᵥ x

theorem matrix_eq_lem_2200 {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) : matrixMatrixDef_148 (U * W) = matrixMatrixDef_148 U * matrixMatrixDef_148 W := by
  ext i j
  simp [matrixMatrixDef_148, Matrix.mul_apply]

theorem matrix_linear_eq_of_matrix_lem_1240 {n : ℕ} (Y A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    matrixMatrixDef_288 (Aᵀ * Y * A) x = matrixMatrixDef_288 Y (A *ᵥ x) := by
  unfold matrixMatrixDef_288
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem matrix_linear_eq_of_matrix_lem_1254 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    matrixMatrixDef_288 Y (Pi.single i 1) = Y i i := by
  simp [matrixMatrixDef_288]

def IsMatrixMatrixLePred6 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Prop :=
  ∀ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U → ∀ i, μ ≤ matrixMatrixDef_288 Y (matrixMatrixDef_148 U *ᵥ Pi.single i 1)

def matrixMatrixDef_92 (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons 1 s) fun i => Fin.cons 0 (W i))

theorem matrix_det_eq_lem_238 (s : Fin g → ℤ) {W : Matrix (Fin g) (Fin g) ℤ} (w : IsUnit W) : IsUnit (matrixMatrixDef_92 s W) := by
  rw [Matrix.isUnit_iff_isUnit_det] at w ⊢
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have e : (matrixMatrixDef_92 s W).submatrix (Fin.succAbove 0) Fin.succ = W := by
    ext i j
    simp [matrixMatrixDef_92]
  rw [e]
  simpa [matrixMatrixDef_92] using w

theorem matrix_linear_eq_of_matrix_lem_60 (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) (a : ℝ) (y : Fin g → ℝ) :
    matrixMatrixDef_148 (matrixMatrixDef_92 s W) *ᵥ (Fin.cons a y : Fin (g + 1) → ℝ) =
      Fin.cons (a + (fun j => (s j : ℝ)) ⬝ᵥ y) (matrixMatrixDef_148 W *ᵥ y) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [matrixMatrixDef_148, matrixMatrixDef_92, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def matrixMatrixDef_90 (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Fin g → ℝ := fun j => Y 0 j.succ / Y 0 0

def matrixMatrixDef_64 (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  Y.submatrix Fin.succ Fin.succ - Y 0 0 • Matrix.vecMulVec (matrixMatrixDef_90 Y) (matrixMatrixDef_90 Y)

theorem matrix_ne_zero_lem_30 {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) : (matrixMatrixDef_64 Y).IsSymm := by
  ext i j
  simp [matrixMatrixDef_64, Matrix.vecMulVec_apply, s.apply, mul_comm]

theorem matrix_linear_eq_of_matrix_lem_270 {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) (m : Y 0 0 ≠ 0) (a : ℝ)
    (y : Fin g → ℝ) : matrixMatrixDef_288 Y (Fin.cons a y) = Y 0 0 * (a + matrixMatrixDef_90 Y ⬝ᵥ y) ^ 2 + matrixMatrixDef_288 (matrixMatrixDef_64 Y) y := by
  have e₁ : matrixMatrixDef_288 (matrixMatrixDef_64 Y) y = matrixMatrixDef_288 (Y.submatrix Fin.succ Fin.succ) y - Y 0 0 * (matrixMatrixDef_90 Y ⬝ᵥ y) ^ 2 := by
    unfold matrixMatrixDef_288 matrixMatrixDef_64
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
      op_smul_eq_smul, dotProduct_smul, dotProduct_comm y (matrixMatrixDef_90 Y)]
    simp only [smul_eq_mul]
    ring
  have e₂ : Y 0 0 * (matrixMatrixDef_90 Y ⬝ᵥ y) = ∑ j, Y 0 j.succ * y j := by
    unfold dotProduct matrixMatrixDef_90
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have e₃ : matrixMatrixDef_288 Y (Fin.cons a y) = Y 0 0 * a ^ 2 + 2 * a * (∑ j, Y 0 j.succ * y j) +
      matrixMatrixDef_288 (Y.submatrix Fin.succ Fin.succ) y := by
    have : ∑ j, y j * (Y j.succ 0 * a) = a * ∑ j, Y 0 j.succ * y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [s.apply 0 j.succ]
      ring
    simp only [matrixMatrixDef_288, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Matrix.submatrix_apply, mul_add, Finset.sum_add_distrib]
    rw [this]
    ring
  rw [e₁, e₃, ← e₂]
  ring

theorem matrix_abs_exists_lem_4 {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) (m : Y 0 0 ≠ 0)
    {W : Matrix (Fin g) (Fin g) ℤ} (w : IsUnit W) :
    ∃ (U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) (t : Fin g → ℝ), IsUnit U ∧ (∀ j, |t j| ≤ 1 / 2) ∧
      ∀ a y, matrixMatrixDef_288 Y (matrixMatrixDef_148 U *ᵥ (Fin.cons a y : Fin (g + 1) → ℝ)) =
        Y 0 0 * (a + t ⬝ᵥ y) ^ 2 + matrixMatrixDef_288 (matrixMatrixDef_64 Y) (matrixMatrixDef_148 W *ᵥ y) := by
  refine ⟨matrixMatrixDef_92 (fun j => -round ((matrixMatrixDef_90 Y ᵥ* matrixMatrixDef_148 W) j)) W,
    (fun j => ((-round ((matrixMatrixDef_90 Y ᵥ* matrixMatrixDef_148 W) j) : ℤ) : ℝ)) + matrixMatrixDef_90 Y ᵥ* matrixMatrixDef_148 W, matrix_det_eq_lem_238 _ w, fun j => ?_,
    fun a y => ?_⟩
  · have := abs_sub_round ((matrixMatrixDef_90 Y ᵥ* matrixMatrixDef_148 W) j)
    simpa [sub_eq_neg_add] using this
  · rw [matrix_linear_eq_of_matrix_lem_60, matrix_linear_eq_of_matrix_lem_270 s m, add_dotProduct, Matrix.dotProduct_mulVec, add_assoc]

theorem matrix_linear_le_of_abs_lem_24 {t : Fin g → ℝ} (h : ∀ j, |t j| ≤ 1 / 2) (y : Fin g → ℝ) :
    (t ⬝ᵥ y) ^ 2 ≤ g / 4 * y ⬝ᵥ y := by
  have a := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t y
  have b : ∑ j, t j ^ 2 ≤ (g : ℝ) / 4 := by
    calc ∑ j, t j ^ 2 ≤ ∑ _j : Fin g, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ => by
          have := h j
          nlinarith [abs_nonneg (t j), sq_abs (t j)]
      _ = g / 4 := by simp; ring
  have c : y ⬝ᵥ y = ∑ j, y j ^ 2 := by simp [dotProduct, sq]
  rw [c]
  exact a.trans (mul_le_mul_of_nonneg_right b (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem matrix_le_lem_64 (ih : ∀ (Y : Matrix (Fin g) (Fin g) ℝ), Y.IsSymm → ∀ μ, 0 < μ → IsMatrixMatrixLePred6 Y μ →
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x, μ * x ⬝ᵥ x ≤ (g + 1) ^ g * matrixMatrixDef_288 Y (matrixMatrixDef_148 U *ᵥ x))
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) {μ : ℝ} (p : 0 < μ) (h : IsMatrixMatrixLePred6 Y μ)
    (a : μ ≤ Y 0 0) (b : Y 0 0 ≤ 2 * μ) :
    ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U ∧
      ∀ x, μ * x ⬝ᵥ x ≤ (g + 2) ^ (g + 1) * matrixMatrixDef_288 Y (matrixMatrixDef_148 U *ᵥ x) := by
  have m : Y 0 0 ≠ 0 := (p.trans_le a).ne'
  have h' : IsMatrixMatrixLePred6 (matrixMatrixDef_64 Y) (μ / 2) := fun W w i => by
    obtain ⟨U, t, u, ht, e⟩ := matrix_abs_exists_lem_4 s m w
    have k := h U u i.succ
    have : (Pi.single i.succ 1 : Fin (g + 1) → ℝ) = Fin.cons 0 (Pi.single i 1) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [Pi.single_apply, (Fin.succ_ne_zero i).symm]
    rw [this, e] at k
    simp only [dotProduct_single, zero_add, mul_one] at k
    have t2 : t i ^ 2 ≤ 1 / 4 := by
      have := ht i
      nlinarith [abs_nonneg (t i), sq_abs (t i)]
    nlinarith [mul_le_mul_of_nonneg_left t2 (p.trans_le a).le]
  obtain ⟨W, w, k⟩ := ih _ (matrix_ne_zero_lem_30 s) _ (half_pos p) h'
  obtain ⟨U, t, u, ht, e⟩ := matrix_abs_exists_lem_4 s m w
  refine ⟨U, u, fun x => ?_⟩
  rw [← Fin.cons_self_tail x, e]
  generalize x 0 = c
  generalize Fin.tail x = y
  have d : (Fin.cons c y : Fin (g + 1) → ℝ) ⬝ᵥ Fin.cons c y = c ^ 2 + y ⬝ᵥ y := by
    simp [dotProduct, Fin.sum_univ_succ, sq]
  rw [d]
  have k := k y
  have cs := matrix_linear_le_of_abs_lem_24 ht y
  have sumDef_200 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have matrixLinearDef_936 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have C1 : (1 : ℝ) ≤ (g + 1) ^ g := one_le_pow₀ (by linarith)
  have ArtinGaloisNs674 : ((g : ℝ) + 1) ^ g ≤ (g + 2) ^ g := pow_le_pow_left₀ (by linarith) (by linarith) g
  generalize matrixMatrixDef_288 (matrixMatrixDef_64 Y) (matrixMatrixDef_148 W *ᵥ y) = q at k ⊢
  generalize y ⬝ᵥ y = n at *
  generalize t ⬝ᵥ y = z at *
  have q0 : 0 ≤ q := by
    by_contra hq
    have := mul_neg_of_pos_of_neg (lt_of_lt_of_le one_pos C1) (not_le.1 hq)
    nlinarith [mul_nonneg (half_pos p).le sumDef_200]
  have A : c ^ 2 ≤ 2 * (c + z) ^ 2 + g / 2 * n := by nlinarith [sq_nonneg (c + 2 * z)]
  have B : μ * (c + z) ^ 2 ≤ Y 0 0 * (c + z) ^ 2 := mul_le_mul_of_nonneg_right a (sq_nonneg _)
  have constantZero : 0 ≤ Y 0 0 * (c + z) ^ 2 := mul_nonneg (p.trans_le a).le (sq_nonneg _)
  have D : μ / 2 * n ≤ (g + 2) ^ g * q := k.trans (mul_le_mul_of_nonneg_right ArtinGaloisNs674 q0)
  have D' := mul_le_mul_of_nonneg_left D (by linarith : (0 : ℝ) ≤ g + 2)
  have E : (2 : ℝ) ≤ (g + 2) ^ g * (g + 2) := by nlinarith
  have E' := mul_le_mul_of_nonneg_right E constantZero
  have A' := mul_le_mul_of_nonneg_left A p.le
  rw [pow_succ ((g : ℝ) + 2)]
  nlinarith

theorem matrix_le_lem_234 (g : ℕ) : ∀ (Y : Matrix (Fin g) (Fin g) ℝ), Y.IsSymm → ∀ μ, 0 < μ → IsMatrixMatrixLePred6 Y μ →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x, μ * x ⬝ᵥ x ≤ (g + 1) ^ g * matrixMatrixDef_288 Y (matrixMatrixDef_148 U *ᵥ x) := by
  induction g with
  | zero => exact fun Y _ μ _ _ => ⟨1, isUnit_one, fun x => by simp [matrixMatrixDef_288, dotProduct]⟩
  | succ g ih =>
    intro Y s μ p h
    let S : Set ℝ := {v | ∃ (U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) (i : _), IsUnit U ∧
      v = matrixMatrixDef_288 Y (matrixMatrixDef_148 U *ᵥ Pi.single i 1)}
    have ne : S.Nonempty := ⟨_, 1, 0, isUnit_one, rfl⟩
    have lb : ∀ v ∈ S, μ ≤ v := by
      rintro _ ⟨U, i, u, rfl⟩
      exact h U u i
    have l : μ ≤ sInf S := le_csInf ne lb
    have h₀ : IsMatrixMatrixLePred6 Y (sInf S) := fun U u i => csInf_le ⟨μ, lb⟩ ⟨U, i, u, rfl⟩
    obtain ⟨_, ⟨U, i, u, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ne (by linarith : sInf S < 2 * sInf S)
    let U₁ := U.submatrix id (Equiv.swap 0 i)
    have u₁ : IsUnit U₁ := by
      rw [Matrix.isUnit_iff_isUnit_det] at u ⊢
      rw [Matrix.det_permute']
      exact (Units.isUnit _).mul u
    have e : matrixMatrixDef_148 U₁ *ᵥ Pi.single 0 1 = matrixMatrixDef_148 U *ᵥ Pi.single i 1 := by
      funext j
      simp [matrixMatrixDef_148, U₁]
    have e₀ : ((matrixMatrixDef_148 U₁)ᵀ * Y * matrixMatrixDef_148 U₁) 0 0 = matrixMatrixDef_288 Y (matrixMatrixDef_148 U *ᵥ Pi.single i 1) := by
      rw [← e, ← matrix_linear_eq_of_matrix_lem_1240, matrix_linear_eq_of_matrix_lem_1254]
    have s₁ : ((matrixMatrixDef_148 U₁)ᵀ * Y * matrixMatrixDef_148 U₁).IsSymm := by
      unfold Matrix.IsSymm
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, s.eq, Matrix.mul_assoc]
    have h₁ : IsMatrixMatrixLePred6 ((matrixMatrixDef_148 U₁)ᵀ * Y * matrixMatrixDef_148 U₁) (sInf S) := fun W w j => by
      rw [matrix_linear_eq_of_matrix_lem_1240, Matrix.mulVec_mulVec, ← matrix_eq_lem_2200]
      exact h₀ _ (u₁.mul w) j
    obtain ⟨W, w, k⟩ := matrix_le_lem_64 ih s₁ (p.trans_le l) h₁ (by rw [e₀]; exact h₀ U u i) (by rw [e₀]; exact lt.le)
    refine ⟨U₁ * W, u₁.mul w, fun x => ?_⟩
    have k := k x
    rw [matrix_linear_eq_of_matrix_lem_1240, Matrix.mulVec_mulVec, ← matrix_eq_lem_2200] at k
    have x0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have c : ((g + 1 : ℕ) : ℝ) + 1 = g + 2 := by push_cast; ring
    rw [c]
    exact (mul_le_mul_of_nonneg_right l x0).trans k

theorem matrix_le_lem_204 (g : ℕ) (Y : Matrix (Fin g) (Fin g) ℝ) (s : Y.IsSymm) (μ : ℝ) (m : 0 < μ)
    (h : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U → ∀ i,
      μ ≤ ((U.map Int.cast)ᵀ * Y * U.map Int.cast : Matrix _ _ ℝ) i i) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x : Fin g → ℝ,
      μ * x ⬝ᵥ x ≤ (g + 1) ^ g * x ⬝ᵥ ((U.map Int.cast)ᵀ * Y * U.map Int.cast : Matrix _ _ ℝ) *ᵥ x := by
  obtain ⟨U, u, k⟩ := matrix_le_lem_234 g Y s μ m fun U u i => by
    rw [← matrix_linear_eq_of_matrix_lem_1240, matrix_linear_eq_of_matrix_lem_1254]
    exact h U u i
  refine ⟨U, u, fun x => ?_⟩
  have k := k x
  rw [← matrix_linear_eq_of_matrix_lem_1240] at k
  exact k

end CoreArithmeticNs1650.K.MatrixLinearNs718

end
