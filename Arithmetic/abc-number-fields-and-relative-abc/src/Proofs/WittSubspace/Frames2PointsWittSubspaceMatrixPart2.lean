import Proofs.WittSubspace.Frames2WittTeichmullerMatrixPart4
import Proofs.WittSubspace.Frames2WittTeichmullerMatrixPart5

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace WittSubspacePointsNs2

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_prop_of_matrix_det_lem {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (WittSubspaceNs46 p)}
    (hM : IsUnit M.det) : IsFrame M := by
  have diff_det_eq_of_matrix_lem_6 : IsUnit ((WittVector.constantCoeff : WittSubspaceNs46 p →+* MatrixLinearNs370.AlgClosureLoc6 p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 diff_det_eq_of_matrix_lem_6)
  unfold IsFrame
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem matrix_prop_lem {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → WittSubspaceNs46 p}
    (hd : ∀ r, IsUnit (d r)) :
    IsFrame (Matrix.diagonal d) :=
  witt_subspace_prop_of_matrix_det_lem (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)

theorem witt_coeff_eq_lem_22 {v : WittSubspaceNs46 p} (core_arithmetic_eq_lem_15176 : (p : WittSubspaceNs46 p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := core_arithmetic_eq_lem_15176
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero

theorem matrix_ne_lem_14 {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : core_arithmetic_eq_of_matrix_lem_476 f (m + c) ≤ core_arithmetic_eq_of_matrix_lem_476 f m := by
  unfold core_arithmetic_eq_of_matrix_lem_476
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]

theorem matrix_eq_lem_2854 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y)
    (s : WittSubspaceNs46 p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (WittSubspaceNs46 p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → WittSubspaceNs46 p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases h_step_hyp_21018 : l = y
      · subst h_step_hyp_21018; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, h_step_hyp_21018, Ne.symm hl, Ne.symm h_step_hyp_21018]
  · simp [Matrix.transvection, hr, Ne.symm hr]

def matrixDef_586 {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (WittSubspaceNs46 p)ˣ) : ρ → WittSubspaceNs46 p :=
  fun r => if r = x then (v : WittSubspaceNs46 p) else if r = y then ((v⁻¹ : (WittSubspaceNs46 p)ˣ) : WittSubspaceNs46 p) else 1

theorem matrix_eq_lem_2898 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y)
    (v : (WittSubspaceNs46 p)ˣ) :
    Matrix.diagonal (matrixDef_586 x y v) = Matrix.transvection x y (v : WittSubspaceNs46 p) *
      (Matrix.transvection y x (-((v⁻¹ : (WittSubspaceNs46 p)ˣ) : WittSubspaceNs46 p)) *
          (Matrix.transvection x y (v : WittSubspaceNs46 p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y
            (-1))))) := by
  rw [show Matrix.transvection x y (-1 : WittSubspaceNs46 p) *
      (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 *
          (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have core_arithmetic_eq_lem_15176 : (v : WittSubspaceNs46 p) * ((v⁻¹ : (WittSubspaceNs46 p)ˣ) : WittSubspaceNs46 p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, matrixDef_586,
          Matrix.diagonal_apply]
    by_cases h_step_hyp_15620 : l = x
    · rw [h_step_hyp_15620]; simp [hxy.symm]
    · by_cases h_step_hyp_21018 : l = y
      · rw [h_step_hyp_21018]; simp [hxy, core_arithmetic_eq_lem_15176]
      · simp [Ne.symm h_step_hyp_15620, Ne.symm h_step_hyp_21018]
  · by_cases h_step_hyp_59334 : r = y
    · rw [h_step_hyp_59334]
      simp only [Matrix.transvection_mul_apply_same,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, matrixDef_586,
            Matrix.diagonal_apply]
      by_cases h_step_hyp_15620 : l = x
      · rw [h_step_hyp_15620]; simp [hxy.symm]
      · by_cases h_step_hyp_21018 : l = y
        · rw [h_step_hyp_21018]; simp [hxy, hxy.symm]
        · simp [Ne.symm h_step_hyp_15620, Ne.symm h_step_hyp_21018]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ h_step_hyp_59334,
        matrixDef_586, Matrix.diagonal_apply, Matrix.one_apply, hrx, h_step_hyp_59334, ite_false]

section WittSubspacePointsNs4

variable [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n)
  {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0)

def WittSubspacePointsNs4 (M : Matrix ρ ρ (WittSubspaceNs46 p)) : Prop :=
  IsUnit M.det ∧ ∀ E : ρ → towerBound → ZMod (p ^ n), MatrixLinearNs1134 (fun ω α => E α ω) → ξ E M b = ζ E b

def IsMatrixZmodEqPred4 : Prop :=
  ∀ M : Matrix ρ ρ (WittSubspaceNs46 p), WittSubspacePointsNs4 ζ ξ b M →
      ∀ (Z : ρ → towerBound → ZMod (p ^ n)) (w : Matrix ρ ρ (WittSubspaceNs46 p)),
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → ξ Z (M * w) b = ξ Z w b

def IsWittTeichmullerMatrixNePred : Prop :=
  ∀ (x y : ρ) (c : ℕ) (t : MatrixLinearNs370.AlgClosureLoc6 p), x ≠ y →
    (∀ m, core_arithmetic_eq_of_matrix_lem_476 (fun j => b (x, j)) (m + c) ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => b (y, j)) m) →
    ∀ E : ρ → towerBound → ZMod (p ^ n), MatrixLinearNs1134 (fun ω α => E α ω) →
      ξ E ((1 : Matrix ρ ρ (WittSubspaceNs46 p)).updateRow x (Pi.single x (1 : WittSubspaceNs46 p) +
        ((p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t) •
            (Pi.single y (1 : WittSubspaceNs46 p) : ρ → WittSubspaceNs46 p))) b = ζ E b

variable {ζ ξ b}

theorem matrix_eq_lem_2390 (h : MatrixSumZmodStruct4 ζ ξ) : WittSubspacePointsNs4 ζ ξ b 1 :=
  ⟨by simp, fun E hE => h.base E b hE⟩

theorem WittSubspacePointsNs4.mul (hR : IsMatrixZmodEqPred4 ζ ξ b) {M M' : Matrix ρ ρ (WittSubspaceNs46 p)} (hM : WittSubspacePointsNs4 ζ ξ b M)
    (hM' : WittSubspacePointsNs4 ζ ξ b M') : WittSubspacePointsNs4 ζ ξ b (M * M') :=
  ⟨by rw [Matrix.det_mul]; exact hM.1.mul hM'.1, fun E hE => by
    rw [hR M hM E M' hE (witt_subspace_prop_of_matrix_det_lem hM'.1)]; exact hM'.2 E hE⟩

theorem WittSubspacePointsNs4.witt_subspace_prop_of_matrix_det_lem_6 (h : MatrixSumZmodStruct4 ζ ξ) {M M' : Matrix ρ ρ (WittSubspaceNs46 p)} (hM : WittSubspacePointsNs4 ζ ξ b M)
    (diff_det_eq_of_matrix_lem_6 : IsUnit M'.det)
    (hc : ∀ x y, (p : WittSubspaceNs46 p) ^ n ∣ M x y - M' x y) : WittSubspacePointsNs4 ζ ξ b M' :=
  ⟨diff_det_eq_of_matrix_lem_6, fun E hE => (h.congr E M M' b hE (witt_subspace_prop_of_matrix_det_lem hM.1) hc).symm.trans (hM.2 E hE)⟩

theorem witt_teichmuller_matrix_prop_lem (hS : IsWittTeichmullerMatrixNePred ζ ξ b) {x y : ρ} (hxy : x ≠ y)
    (hb : ∀ j, b (x, j) = b (y, j)) (c : ℕ)
    (t : MatrixLinearNs370.AlgClosureLoc6 p) : WittSubspacePointsNs4 ζ ξ b (Matrix.transvection x y
        ((p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t)) := by
  refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact isUnit_one, fun E hE => ?_⟩
  rw [matrix_eq_lem_2854 hxy]
  exact hS x y c t hxy (fun m => by simp only [hb]; exact matrix_ne_lem_14 _ m c) E hE

theorem witt_subspace_prop_of_inj_lem (h : MatrixSumZmodStruct4 ζ ξ) (hR : IsMatrixZmodEqPred4 ζ ξ b) (hS : IsWittTeichmullerMatrixNePred ζ ξ b)
    {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (s : WittSubspaceNs46 p) :
        WittSubspacePointsNs4 ζ ξ b (Matrix.transvection x y s) := by
  suffices key : ∀ d j, n ≤ j + d → ∀ s : WittSubspaceNs46 p,
      WittSubspacePointsNs4 ζ ξ b (Matrix.transvection x y ((p : WittSubspaceNs46 p) ^ j * s)) by
    simpa using key n 0 (by omega) s
  intro d
  induction d with
  | zero =>
    intro j hj s
    refine (matrix_eq_lem_2390 h).witt_subspace_prop_of_matrix_det_lem_6 h (by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact
                                                                                    isUnit_one) fun r l => ?_
    have hdvd : (p : WittSubspaceNs46 p) ^ n ∣ (p : WittSubspaceNs46 p) ^ j * s := (pow_dvd_pow _ (by omega)).mul_right s
    simp only [Matrix.transvection, Matrix.add_apply, sub_add_cancel_left, Matrix.single_apply]
    split_ifs <;> simp [hdvd]
  | succ d ih =>
    intro j hj s
    obtain ⟨s', hs'⟩ := WittSubspaceNs530.witt_subspace_eq_zero_of_coeff_lem_4
        (x := s - WittVector.teichmuller p (s.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    have hsplit : (p : WittSubspaceNs46 p) ^ j * s =
        (p : WittSubspaceNs46 p) ^ j * WittVector.teichmuller p (s.coeff 0) + (p : WittSubspaceNs46 p) ^ (j + 1) * s' := by
      rw [pow_succ, mul_assoc, ← hs']; ring
    rw [hsplit, ← Matrix.transvection_mul_transvection_same _ _ hxy]
    exact (witt_teichmuller_matrix_prop_lem hS hxy hb j _).mul hR (ih (j + 1) (by omega) s')

theorem matrix_prop_lem_58 (h : MatrixSumZmodStruct4 ζ ξ) (hR : IsMatrixZmodEqPred4 ζ ξ b) (hS : IsWittTeichmullerMatrixNePred ζ ξ b) {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (v : (WittSubspaceNs46 p)ˣ) :
        WittSubspacePointsNs4 ζ ξ b (Matrix.diagonal (matrixDef_586 x y v)) := by
  have T := witt_subspace_prop_of_inj_lem h hR hS hxy hb
  have T' := witt_subspace_prop_of_inj_lem h hR hS hxy.symm fun j => (hb j).symm
  rw [matrix_eq_lem_2898 hxy]
  exact (T _).mul hR ((T' _).mul hR ((T _).mul hR ((T _).mul hR ((T' _).mul hR (T _)))))

theorem matrix_prod_mem_lem_4 (h : MatrixSumZmodStruct4 ζ ξ) (hR : IsMatrixZmodEqPred4 ζ ξ b) {ι : Type} (s : Finset ι)
    (f : ι → ρ → WittSubspaceNs46 p)
    (hf : ∀ k ∈ s, WittSubspacePointsNs4 ζ ξ b (Matrix.diagonal (f k))) :
    WittSubspacePointsNs4 ζ ξ b (Matrix.diagonal fun r => ∏ k ∈ s, f k r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrix_eq_lem_2390 h
  | insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    rw [← Matrix.diagonal_mul_diagonal]
    exact (hf k (Finset.mem_insert_self k s)).mul hR
        (ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk'))

end WittSubspacePointsNs4

section Points

variable [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n}

def sumDef_400 {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, ∑ j, ∑ j', (a (β, j) : ℝ) * Heights.matrixMatrixDef_4 σ n κ (β, j) (β, j') * a (β, j')

def polynomialRingsDef_1018 {σ B : Type} (a : σ × Fin n → ℝ≥0) : (σ ⊕ B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun _ => 0) q.1

def wittSubspaceDef_588 {σ B : Type} (a : σ × Fin n → ℝ≥0) (t : ℝ≥0) : (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun _ => 0) (fun r => t * a (r.1, q.2)) q.1

def matrixZmodDef_10 {σ B : Type} [DecidableEq B] (a : σ × Fin n → ℝ≥0) (i : B) :
    (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun r => if r.2 = i then a (r.1, q.2) else 0) q.1

theorem witt_subspace_eq_zero_of_matrix_zmod_lem_2 (supp_deg_mem_lem : MatrixZmodStruct12 ξ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix ρ A (WittSubspaceNs46 p)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω))
    (hw : IsFrame w) :
    ξ Z w 0 = 0 := by
  have h0 : (0 : ρ × Fin n → ℝ≥0) = (0 : ℝ≥0) • (0 : ρ × Fin n → ℝ≥0) := (zero_smul _ _).symm
  calc ξ Z w 0 = ξ Z w ((0 : ℝ≥0) • 0) := congrArg (ξ Z w) h0
    _ = (0 : ℝ≥0) • ξ Z w 0 := supp_deg_mem_lem Z w 0 0 IsConvexMeasureExistsPred82 hw
    _ = 0 := zero_smul' _

theorem witt_subspace_eq_of_matrix_zmod_lem_8 (hsub : IsMatrixZmodEqZeroPred2 ξ) {A ρ τ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    [Fintype τ]
    (Z : A → towerBound → ZMod (p ^ n)) {w w' : Matrix ρ A (WittSubspaceNs46 p)} (e : τ ↪ ρ) {b : ρ × Fin n → ℝ≥0}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (hw : IsFrame w) (hw' : IsFrame w')
    (hb : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (artin_galois_le_lem_3434 : ∀ t, w (e t) = w' (e t)) : ξ Z w b = ξ Z w' b := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : w.submatrix e id = w'.submatrix e id := Matrix.ext fun t l => congrFun (artin_galois_le_lem_3434 t) l
  exact (hsub Z w e b IsConvexMeasureExistsPred82 hw hb).trans ((congrArg (fun M => ξ Z M _) polynomial_rings_eq_of_mvpoly_poly_lem_560).trans
      (hsub Z w' e b IsConvexMeasureExistsPred82 hw' hb).symm)

theorem matrix_eq_of_zmod_lem_8 (h : MatrixSumZmodStruct4 ζ ξ) (hsub : IsMatrixZmodEqZeroPred2 ξ) {σ B : Type} [Fintype σ] [DecidableEq σ]
    [Fintype B]
    [DecidableEq B] (E : σ → towerBound → ZMod (p ^ n)) (V : B → towerBound → ZMod (p ^ n))
        (hE : MatrixLinearNs1134 (fun ω α => E α ω))
    (h_le_hyp_11556 : MatrixLinearNs1134 (fun ω α => Sum.elim E V α ω)) {d : σ → WittSubspaceNs46 p} {g : B → WittSubspaceNs46 p}
    (hd : ∀ β, IsUnit (d β))
    (hg : ∀ r, IsUnit (g r)) (a : σ × Fin n → ℝ≥0) :
    ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim d g)) (polynomialRingsDef_1018 a) =
        ξ E (Matrix.diagonal d) a := by
  have matrix_linear_eq_lem_5466 : ∀ r, IsUnit (Sum.elim d g r) := fun r => by rcases r with β | r; exacts [hd β, hg r]
  refine (hsub (Sum.elim E V) _ (Function.Embedding.inl) _ h_le_hyp_11556 (matrix_prop_lem matrix_linear_eq_lem_5466)
      (fun q hq => by
    rcases q with ⟨β | r, j⟩
    · exact absurd ⟨β, rfl⟩ hq
    · rfl)).trans ?_
  set L : Matrix σ (σ ⊕ B) ℤ := Matrix.of fun β x => if x = Sum.inl β then 1 else 0
  have hLE : ∀ β ω, ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω = E β ω := by
    intro β ω
    simp [L]
  have hLU : MatrixLinearNs1134 (fun ω β => ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω) := by
    simp only [hLE]; exact hE
  have analyticMatrixDef := h.pull (Sum.elim E V) L (Matrix.diagonal d) a h_le_hyp_11556 hLU (matrix_prop_lem hd)
  simp only [hLE] at analyticMatrixDef
  refine (Eq.trans ?_ analyticMatrixDef.symm)
  congr 1
  refine Matrix.ext fun β x => ?_
  rcases x with β' | r
  · by_cases hβ : β = β' <;> simp [L, Matrix.diagonal_apply, hβ, Matrix.mul_apply]
  · simp [L, Matrix.diagonal_apply, Matrix.mul_apply]

theorem sum_eq_lem_586 {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (c : ρ × Fin n → ℝ≥0) :
    ∑ x, ∑ y, (c x : ℝ) * Heights.matrixMatrixDef_4 ρ n κ x y * c y =
      ∑ r, ∑ j, ∑ j', (c (r, j) : ℝ) * Heights.matrixMatrixDef_4 ρ n κ (r, j) (r, j') * c (r, j') := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single r fun r' hr' =>
    Finset.sum_eq_zero fun j' _ => by simp [Heights.matrixMatrixDef_4, Ne.symm hr']]

theorem sum_prop_lem_72 {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0)
    (N : ℕ) (t : ℝ≥0) :
    ∑ x, ∑ y, (wittSubspaceDef_588 (B := Fin N) a t x : ℝ) * Heights.matrixMatrixDef_4 (σ ⊕ σ × Fin N) n κ x y *
      wittSubspaceDef_588 (B := Fin N) a t y = (t : ℝ) ^ 2 * N * sumDef_400 κ a := by
  rw [sum_eq_lem_586, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [wittSubspaceDef_588, sumDef_400, Heights.matrixMatrixDef_4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [NeZero p] in
theorem matrix_eq_lem_1652 {ρ : Type} [DecidableEq ρ] {f f' : ρ → WittSubspaceNs46 p} {r : ρ} (h : f r = f' r) :
    Matrix.diagonal f r = Matrix.diagonal f' r := by
  funext l
  simp only [Matrix.diagonal_apply, h]

theorem zmod_le_lem_98 (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

theorem card_prop_lem_98 {κ : ℝ} (h : MatrixSumZmodStruct4 ζ ξ) (matrix_linear_le_lem_250 : MatrixZmodStruct6 ξ) (supp_deg_mem_lem : MatrixZmodStruct12 ξ)
    (hsub : IsMatrixZmodEqZeroPred2 ξ)
    (h_step_hyp_9926 : MatrixSumZmodStruct ξ κ) (hR : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0),
        IsMatrixZmodEqPred4 ζ ξ b)
    (hS : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0), IsWittTeichmullerMatrixNePred ζ ξ b)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    {u : σ → WittSubspaceNs46 p}
    (hE : MatrixLinearNs1134 (fun ω α => E α ω)) (hu : ∀ β, IsUnit (u β)) (N : ℕ) (hN : 0 < N) :
    dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 ≤ 4 * sumDef_400 κ a / N := by
  classical
  obtain ⟨V, hV, -, -⟩ := h.core_arithmetic_eq_lem_5888 (B := σ × Fin N) E E hE hE
  set g : σ × Fin N → WittSubspaceNs46 p := fun r => (((hu r.1).unit⁻¹ : (WittSubspaceNs46 p)ˣ) : WittSubspaceNs46 p) with h_step_hyp_44526
  have hg : ∀ r, IsUnit (g r) := fun r => Units.isUnit _
  have hUf : IsFrame (Matrix.diagonal (Sum.elim u g)) :=
    matrix_prop_lem fun r => by rcases r with β | r; exacts [hu β, hg r]
  have h1f : IsFrame (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (WittSubspaceNs46 p)) :=
      witt_subspace_prop_of_matrix_det_lem (by simp)
  have h_step_hyp_19802 : ∀ i, ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (matrixZmodDef_10 a i) =
      ξ (Sum.elim E V) 1 (matrixZmodDef_10 a i) := by
    intro i
    have hk := matrix_prod_mem_lem_4 (b := matrixZmodDef_10 a i) h (hR _) Finset.univ
      (fun β => matrixDef_586 (Sum.inl β) (Sum.inr (β, i)) (hu β).unit)
      (fun β _ => matrix_prop_lem_58 h (hR _) (hS _) Sum.inl_ne_inr (fun j => by simp [matrixZmodDef_10]) _)
    refine (witt_subspace_eq_of_matrix_zmod_lem_8 hsub _ (Function.Embedding.sumMap (Function.Embedding.refl σ)
      (Function.Embedding.sectL σ i)) hV hUf (witt_subspace_prop_of_matrix_det_lem hk.1) ?_ ?_).trans
      ((hk.2 _ hV).trans (h.base _ _ hV).symm)
    · rintro ⟨β | ⟨β, i'⟩, j⟩ hq
      · exact absurd ⟨Sum.inl β, rfl⟩ hq
      · by_cases hi : i' = i
        · subst hi; exact absurd ⟨Sum.inr β, rfl⟩ hq
        · simp [matrixZmodDef_10, hi]
    · rintro (β | β) <;> refine matrix_eq_lem_1652 ?_ <;>
        simp [matrixDef_586, Finset.prod_ite_eq, h_step_hyp_44526, Function.Embedding.sumMap]
  have core_arithmetic_eq_lem_7230 : ∀ s : Finset (Fin N), ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
      (∑ i ∈ s, matrixZmodDef_10 a i) =
      ξ (Sum.elim E V) 1 (∑ i ∈ s, matrixZmodDef_10 a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (witt_subspace_eq_zero_of_matrix_zmod_lem_2 supp_deg_mem_lem _ _ hV hUf).trans (witt_subspace_eq_zero_of_matrix_zmod_lem_2 supp_deg_mem_lem _ _ hV h1f).symm
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (matrix_linear_le_lem_250 _ _ _ _ hV hUf).trans ((congrArg₂ (· ⊞₂ ·) (h_step_hyp_19802 i) ih).trans
          (matrix_linear_le_lem_250 _ _ _ _ hV h1f).symm)
  have h_eq_hyp_8354 : ((N : ℝ≥0)⁻¹) • ∑ i : Fin N, matrixZmodDef_10 a i =
      polynomialRingsDef_1018 a + wittSubspaceDef_588 (B := Fin N) a (N : ℝ≥0)⁻¹ := by
    funext q
    rcases q with ⟨β | ⟨β, i'⟩, j⟩
    · simp [matrixZmodDef_10, polynomialRingsDef_1018, wittSubspaceDef_588, Finset.sum_apply]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN.ne') _
    · simp [matrixZmodDef_10, polynomialRingsDef_1018, wittSubspaceDef_588, Finset.sum_apply]
  have heq : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
      (polynomialRingsDef_1018 a + wittSubspaceDef_588 (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (polynomialRingsDef_1018 a + wittSubspaceDef_588 (B := Fin N) a (N : ℝ≥0)⁻¹) := by
    rw [← h_eq_hyp_8354]
    exact (supp_deg_mem_lem _ _ _ _ hV hUf).trans ((congrArg _ (core_arithmetic_eq_lem_7230 Finset.univ)).trans
        (supp_deg_mem_lem _ _ _ _ hV h1f).symm)
  have prod_prop_lem : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (polynomialRingsDef_1018 a) ⊞₂
        ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (wittSubspaceDef_588 (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (polynomialRingsDef_1018 a) ⊞₂ ξ (Sum.elim E V) 1
          (wittSubspaceDef_588 (B := Fin N) a (N : ℝ≥0)⁻¹) :=
    (matrix_linear_le_lem_250 _ _ _ _ hV hUf).symm.trans (heq.trans (matrix_linear_le_lem_250 _ _ _ _ hV h1f))
  have hX := matrix_eq_of_zmod_lem_8 h hsub E V hE hV hu hg a
  have h1 : (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (WittSubspaceNs46 p)) =
      Matrix.diagonal (Sum.elim (fun _ : σ => (1 : WittSubspaceNs46 p)) fun _ : σ × Fin N => 1) := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext r
    rcases r with β | r <;> rfl
  have hY : ξ (Sum.elim E V) 1 (polynomialRingsDef_1018 a) = ζ E a :=
    (congrArg (fun M => ξ (Sum.elim E V) M (polynomialRingsDef_1018 a)) h1).trans
      ((matrix_eq_of_zmod_lem_8 h hsub E V hE hV (fun _ => isUnit_one) (fun _ => isUnit_one) a).trans
        (by rw [Matrix.diagonal_one]; exact h.base E a hE))
  have hm : ∀ w : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (WittSubspaceNs46 p), IsFrame w →
      norm_integral_eq_of_measurable_lem (ξ (Sum.elim E V) w (wittSubspaceDef_588 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 =
              1 / N * sumDef_400 κ a := by
    intro w hw
    rw [← CoreArithmeticNs2318.convex_measure_eq_zero_lem_266]
    refine (h_step_hyp_9926 _ _ _ _ hV hw).trans ((sum_prop_lem_72 κ a N _).trans ?_)
    have log_le_fld_16 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    push_cast
    field_simp
  have hXY : dist (ξ E (Matrix.diagonal u) a) (ζ E a) ≤
      norm_integral_eq_of_measurable_lem (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
              (wittSubspaceDef_588 (B := Fin N) a (N : ℝ≥0)⁻¹)) +
        norm_integral_eq_of_measurable_lem (ξ (Sum.elim E V) 1 (wittSubspaceDef_588 (B := Fin N) a (N : ℝ≥0)⁻¹)) := by
    rw [← hX, ← hY]
    refine (dist_triangle _ (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (polynomialRingsDef_1018 a) ⊞₂
      ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
          (wittSubspaceDef_588 (B := Fin N) a (N : ℝ≥0)⁻¹)) _).trans ?_
    rw [convex_measure_le_lem_3588, prod_prop_lem, dist_comm, convex_measure_le_lem_3588]
  calc dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2
      ≤ (norm_integral_eq_of_measurable_lem (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
          (wittSubspaceDef_588 (B := Fin N) a (N : ℝ≥0)⁻¹)) +
          norm_integral_eq_of_measurable_lem (ξ (Sum.elim E V) 1 (wittSubspaceDef_588 (B := Fin N) a (N : ℝ≥0)⁻¹))) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hXY 2
    _ ≤ 2 * (norm_integral_eq_of_measurable_lem (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
        (wittSubspaceDef_588 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 +
          norm_integral_eq_of_measurable_lem (ξ (Sum.elim E V) 1 (wittSubspaceDef_588 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2) :=
                  zmod_le_lem_98 _ _
    _ = 4 * sumDef_400 κ a / N := by
      rw [hm _ hUf, hm _ h1f]
      ring

end Points

end WittSubspacePointsNs2

open WittSubspacePointsNs2 in
theorem witt_subspace_eq_lem_2374 : WittSubspacePointsNs2 := by
  intro h_ne_zero_hyp_354 h_step_hyp_146 hSub h_eq_hyp_4872 h_step_hyp_24002 hTU hTS p _ _ W n ζ ξ κ hn hp2 hex h_step_hyp_50694 hT σ _ _ E a u hE hu1
  obtain ⟨hAdd, h_step_hyp_60222⟩ := h_step_hyp_146 h_ne_zero_hyp_354 p W n ζ ξ κ hn hp2 hex h_step_hyp_50694 hT
  have key := fun (N : ℕ) (hN : 0 < N) =>
      card_prop_lem_98 h_step_hyp_50694 hAdd h_step_hyp_60222 (hSub h_ne_zero_hyp_354 p W n ζ ξ κ hn hp2 hex h_step_hyp_50694 hT)
    (h_eq_hyp_4872 h_ne_zero_hyp_354 p W n ζ ξ κ hn hp2 hex h_step_hyp_50694 hT) 
    (fun b M hM Z w IsConvexMeasureExistsPred82 hw => h_step_hyp_24002 h_ne_zero_hyp_354 p W n ζ ξ κ hn hp2 hex h_step_hyp_50694 hT M b hM.1 hM.2 Z w IsConvexMeasureExistsPred82 hw)
    (fun b x y c t hxy hl E' h_exp_le_hyp_114 => hTS h_ne_zero_hyp_354 h_step_hyp_24002 hTU p W n ζ ξ κ hn hp2 hex h_step_hyp_50694 hT E' b x y c t
        hxy h_exp_le_hyp_114 hl)
    E a hE (fun β => witt_coeff_eq_lem_22 (hu1 β)) N hN
  refine eq_of_dist_eq_zero (le_antisymm (not_lt.1 fun hpos => ?_) dist_nonneg)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * sumDef_400 κ a / dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2)
  have h1 := key (N + 1) N.succ_pos
  have has_deriv_eq_lem_62 : 0 < dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 := by positivity
  rw [div_lt_iff₀ has_deriv_eq_lem_62] at hN
  rw [le_div_iff₀ (by positivity)] at h1
  push_cast at h1
  nlinarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
