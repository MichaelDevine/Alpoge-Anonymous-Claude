module

public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.MatrixLinear.MatrixLinearNs2748DisjointExists14
public import Proofs.WittSubspace.Frames2PointsWittSubspacePoints

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearBlocksNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408

section Blocks
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {ζ : PlacedTensorLiouville.Heights.SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n}
  {κ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

def core_arithmetic_le_lem_114 (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 := fun q => Sum.elim (fun α => a (α, q.2)) (fun _ => 0) q.1

def deriv_dvd_lem (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 := fun q => Sum.elim (fun _ => 0) (fun α => a (α, q.2)) q.1

def wt (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun α => a (α, q.2)) (fun α => a (α, q.2)) q.1

theorem matrix_lt_lem_44 (a : ι × Fin n → ℝ≥0) : core_arithmetic_le_lem_114 a + deriv_dvd_lem a = wt a := by
  funext ⟨i, j⟩
  cases i <;> simp [core_arithmetic_le_lem_114, deriv_dvd_lem, wt]

def matrixDetMatrixDef_12 (w : Matrix ι ι (WittSubspaceNs46 p)) (s : Finset ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) (WittSubspaceNs46 p) :=
  Matrix.fromBlocks w (Matrix.of fun α β => if α ∈ s then w α β else 0) 0 w

theorem matrix_det_eq_lem_144 {w : Matrix ι ι (WittSubspaceNs46 p)} (hw : IsUnit w.det) (s : Finset ι) : IsFrame (matrixDetMatrixDef_12 w s) :=
  ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem
    (by rw [matrixDetMatrixDef_12, Matrix.det_fromBlocks_zero₂₁]; exact hw.mul hw)

theorem matrix_linear_eq_of_matrix_lem_1274 (w : Matrix ι ι (WittSubspaceNs46 p)) {s : Finset ι} {α : ι} (hα : α ∉ s) :
    matrixDetMatrixDef_12 w (insert α s) = (matrixDetMatrixDef_12 w s).updateRow (Sum.inl α)
      (matrixDetMatrixDef_12 w s (Sum.inl α) + ((p : WittSubspaceNs46 p) ^ 0 * 1) • matrixDetMatrixDef_12 w s (Sum.inr α)) := by
  ext (i | i) (j | j) <;>
    simp only [matrixDetMatrixDef_12, Matrix.updateRow_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.of_apply, Finset.mem_insert, Matrix.zero_apply, Sum.inl.injEq, reduceCtorEq, if_false, pow_zero,
      one_mul, mul_zero, add_zero, zero_add] <;>
    split_ifs <;> simp_all

theorem matrix_linear_eq_of_matrix_det_lem_44 (hξ : MatrixSumZmodStruct8 ζ ξ κ) {w : Matrix ι ι (WittSubspaceNs46 p)} (hw : IsUnit w.det)
    (Z : ι ⊕ ι → towerBound → ZMod (p ^ n)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (a : ι × Fin n → ℝ≥0) (s : Finset ι) :
    ξ Z (matrixDetMatrixDef_12 w s) (wt a) = ξ Z (matrixDetMatrixDef_12 w ∅) (wt a) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert α₀ s₀ hα ih =>
    rw [matrix_linear_eq_of_matrix_lem_1274 w hα, hξ.wittSubspaceDef_454 Z (matrixDetMatrixDef_12 w s₀) (wt a) (Sum.inl α₀) (Sum.inr α₀) 0 1 Sum.inl_ne_inr IsConvexMeasureExistsPred82
      (matrix_det_eq_lem_144 hw s₀) (fun k => le_of_eq rfl), ih]

theorem matrix_linear_prop_of_matrix_det_lem (hξ : MatrixSumZmodStruct8 ζ ξ κ) {w : Matrix ι ι (WittSubspaceNs46 p)} (hw : IsUnit w.det)
    {M : Matrix (ι ⊕ ι) (ι ⊕ ι) (WittSubspaceNs46 p)} (hM : IsFrame M) (e : ι ↪ ι ⊕ ι) (L : Matrix ι (ι ⊕ ι) ℤ)
    (hML : M.submatrix e id = w * L.map (Int.cast : ℤ → WittSubspaceNs46 p))
    (Z : ι ⊕ ι → towerBound → ZMod (p ^ n)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (Y : ι → towerBound → ZMod (p ^ n))
    (hY : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * Z β ω = Y α ω) (h_mem_hyp_1758 : MatrixLinearNs1134 fun ω α => Y α ω)
    (b : (ι ⊕ ι) × Fin n → ℝ≥0) (a : ι × Fin n → ℝ≥0) (polynomial_rings_eq_lem_496 : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (hba : ∀ q, b (e q.1, q.2) = a q) :
    ξ Z M b = ξ Y w a := by
  have hw' : IsFrame w := ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem hw
  have h_mem_hyp_862 : MatrixLinearNs1134 fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω := by
    simp only [hY]
    exact h_mem_hyp_1758
  have analyticMatrixDef := hξ.pull Z L w a IsConvexMeasureExistsPred82 h_mem_hyp_862 hw'
  have hY' : (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) = Y := funext fun α => funext fun ω => hY α ω
  rw [hY'] at analyticMatrixDef
  have hb : (fun q : ι × Fin n => b (e q.1, q.2)) = a := funext hba
  rw [hξ.sub Z M e b IsConvexMeasureExistsPred82 hM polynomial_rings_eq_lem_496, hML, hb, analyticMatrixDef]

theorem zmod_eq_of_matrix_det_lem_10 (hξ : MatrixSumZmodStruct8 ζ ξ κ) {w : Matrix ι ι (WittSubspaceNs46 p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0) :
    Le (fun E : towerBound → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a)
      (fun E : towerBound → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a) := by
  intro E E' h_step_hyp_336
  show ξ (fun α ω => E ω α + E' ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a =
    ξ (fun α ω => E ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a
  set Z : ι ⊕ ι → towerBound → ZMod (p ^ n) := Sum.elim (fun α ω => E ω α) (fun α ω => E' ω α) with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω := by
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_336 (Equiv.sumArrowEquivProdArrow ι ι (ZMod (p ^ n))).symm
    convert h using 1
    funext ω β
    cases β <;> rfl
  have hE : MatrixLinearNs1134 fun ω α => E ω α := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_336
  have h_exp_le_hyp_114 : MatrixLinearNs1134 fun ω α => E' ω α := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_336
  have hS : MatrixLinearNs1134 fun ω α => E ω α + E' ω α := by
    have h := MatrixLinearNs1134.comp h_step_hyp_336 (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.fst (ι → ZMod (p ^ n)) (ι → ZMod (p ^ n)) +
      AddMonoidHom.snd (ι → ZMod (p ^ n)) (ι → ZMod (p ^ n))) fun y => ⟨(y, 0), by simp⟩)
    convert h using 1
    funext ω α
    simp
  have h_ne_zero_hyp_608 : ∀ q : (ι ⊕ ι) × Fin n, q.1 ∉ Set.range (⟨Sum.inl, Sum.inl_injective⟩ : ι ↪ ι ⊕ ι) → core_arithmetic_le_lem_114 a q = 0 := by
    rintro ⟨i | i, j⟩ h
    · exact absurd ⟨i, rfl⟩ h
    · rfl
  have hr0 : ∀ q : (ι ⊕ ι) × Fin n, q.1 ∉ Set.range (⟨Sum.inr, Sum.inr_injective⟩ : ι ↪ ι ⊕ ι) → deriv_dvd_lem a q = 0 := by
    rintro ⟨i | i, j⟩ h
    · rfl
    · exact absurd ⟨i, rfl⟩ h
  have h1 : ξ Z (matrixDetMatrixDef_12 w Finset.univ) (core_arithmetic_le_lem_114 a) = ξ (fun α ω => E ω α + E' ω α) w a :=
    matrix_linear_prop_of_matrix_det_lem hξ hw (matrix_det_eq_lem_144 hw _) ⟨Sum.inl, Sum.inl_injective⟩ (Matrix.fromCols 1 1)
      (by ext α (β | β) <;> simp [matrixDetMatrixDef_12, Matrix.mul_apply, Matrix.one_apply])
      Z IsConvexMeasureExistsPred82 _ (fun α ω => by simp [Fintype.sum_sum_type, h_step_hyp_32496, Matrix.one_apply]) hS (core_arithmetic_le_lem_114 a) a h_ne_zero_hyp_608 fun q => rfl
  have h2 : ξ Z (matrixDetMatrixDef_12 w Finset.univ) (deriv_dvd_lem a) = ξ (fun α ω => E' ω α) w a :=
    matrix_linear_prop_of_matrix_det_lem hξ hw (matrix_det_eq_lem_144 hw _) ⟨Sum.inr, Sum.inr_injective⟩ (Matrix.fromCols 0 1)
      (by ext α (β | β) <;> simp [matrixDetMatrixDef_12, Matrix.mul_apply, Matrix.one_apply])
      Z IsConvexMeasureExistsPred82 _ (fun α ω => by simp [Fintype.sum_sum_type, h_step_hyp_32496, Matrix.one_apply]) h_exp_le_hyp_114 (deriv_dvd_lem a) a hr0 fun q => rfl
  have h3 : ξ Z (matrixDetMatrixDef_12 w ∅) (core_arithmetic_le_lem_114 a) = ξ (fun α ω => E ω α) w a :=
    matrix_linear_prop_of_matrix_det_lem hξ hw (matrix_det_eq_lem_144 hw _) ⟨Sum.inl, Sum.inl_injective⟩ (Matrix.fromCols 1 0)
      (by ext α (β | β) <;> simp [matrixDetMatrixDef_12, Matrix.mul_apply, Matrix.one_apply])
      Z IsConvexMeasureExistsPred82 _ (fun α ω => by simp [Fintype.sum_sum_type, h_step_hyp_32496, Matrix.one_apply]) hE (core_arithmetic_le_lem_114 a) a h_ne_zero_hyp_608 fun q => rfl
  have h4 : ξ Z (matrixDetMatrixDef_12 w ∅) (deriv_dvd_lem a) = ξ (fun α ω => E' ω α) w a :=
    matrix_linear_prop_of_matrix_det_lem hξ hw (matrix_det_eq_lem_144 hw _) ⟨Sum.inr, Sum.inr_injective⟩ (Matrix.fromCols 0 1)
      (by ext α (β | β) <;> simp [matrixDetMatrixDef_12, Matrix.mul_apply, Matrix.one_apply])
      Z IsConvexMeasureExistsPred82 _ (fun α ω => by simp [Fintype.sum_sum_type, h_step_hyp_32496, Matrix.one_apply]) h_exp_le_hyp_114 (deriv_dvd_lem a) a hr0 fun q => rfl
  calc ξ (fun α ω => E ω α + E' ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a
      = ξ Z (matrixDetMatrixDef_12 w Finset.univ) (core_arithmetic_le_lem_114 a) ⊞₂ ξ Z (matrixDetMatrixDef_12 w Finset.univ) (deriv_dvd_lem a) := by rw [h1, h2]
    _ = ξ Z (matrixDetMatrixDef_12 w Finset.univ) (wt a) := by
      rw [← hξ.add Z _ _ _ IsConvexMeasureExistsPred82 (matrix_det_eq_lem_144 hw _), matrix_lt_lem_44]
    _ = ξ Z (matrixDetMatrixDef_12 w ∅) (wt a) := matrix_linear_eq_of_matrix_det_lem_44 hξ hw Z IsConvexMeasureExistsPred82 a _
    _ = ξ Z (matrixDetMatrixDef_12 w ∅) (core_arithmetic_le_lem_114 a) ⊞₂ ξ Z (matrixDetMatrixDef_12 w ∅) (deriv_dvd_lem a) := by
      rw [← matrix_lt_lem_44, hξ.add Z _ _ _ IsConvexMeasureExistsPred82 (matrix_det_eq_lem_144 hw _)]
    _ = ξ (fun α ω => E ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a := by rw [h3, h4]

theorem zmod_eq_of_matrix_det_lem_14 (hξ : MatrixSumZmodStruct8 ζ ξ κ) {w : Matrix ι ι (WittSubspaceNs46 p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0) :
    Eqv (fun E : towerBound → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a) := fun g E hE =>
  hξ.zmod_eq_lem_226 (fun α ω => E ω α) w a g hE
    (ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem hw)

end Blocks

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : MatrixZmodStruct10 W (m + 1)} {Z : Fin (r + 1) → towerBound → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem zmod_eq_lem_924 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (x : WittSubspaceNs46 p) :
    ConvexMeasureStruct116 (fun E : towerBound → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c)) ∧
      Le (fun E : towerBound → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c))
        (fun E : towerBound → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c)) := by
  have hw : IsUnit (matrixDef_820 (R := WittSubspaceNs46 p) r x).det := by rw [poly_matrix_det_eq_lem]; exact isUnit_one
  exact ⟨⟨zmod_eq_of_matrix_det_lem_14 hξ.2 hw _, fun E hE => MatrixLinearNs2748.matrix_linear_eq_of_matrix_det_lem_74 hξ.2 hw _ hE⟩, zmod_eq_of_matrix_det_lem_10 hξ.2 hw _⟩

end ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearBlocksNs
