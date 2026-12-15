module

public import Proofs.ConvexMeasure.MatrixLinearNs370Defect
public import Proofs.ConvexMeasure.ConvexMeasureNs1874ActionConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1874
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X G : ConvexMeasureNs34 a} {ε : ℝ} (Φ : TensorLiouvilleUltraNs X ε)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_eq_lem_6722 {i : ℕ} {z : M.F} (h : defect (G.f i) (G.h i) z ≤ 0) : G.IsMatrixLinearEqPred1266 i z :=
  (core_arithmetic_eq_lem_16966 G i).matrix_linear_prop_lem_2440 (neg_nonpos.1 h)
theorem convex_measure_ne_zero_lem_126 {g : MatrixLinearNs2728 p} {j : ArtinGaloisStruct14 p} (hg : g.1 (e p 0) = j) : a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) Φ.H₀ = Φ.H j := by
  rw [Φ.prop_fld_2368 _ _ (matrix_linear_ne_zero_lem 0), hg]
theorem convex_measure_eq_lem_3642 {z : M.F} (hz : ∀ g, a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) z = z) {j : ArtinGaloisStruct14 p} (hj : j ≠ 0) :
    tensorLiouvilleDef_126 (Φ.H j) z = tensorLiouvilleDef_126 Φ.H₀ z := by
  obtain ⟨g, hg⟩ := artin_galois_eq_lem_5160 hj
  rw [← convex_measure_ne_zero_lem_126 Φ hg, ← convex_measure_eq_lem_7042 a (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) Φ.H₀ z, hz]
theorem convex_measure_eq_lem_7316 {j : ArtinGaloisStruct14 p} (hj : j ≠ 0) : norm_integral_eq_of_measurable_lem (Φ.H j) = norm_integral_eq_of_measurable_lem Φ.H₀ := by
  obtain ⟨g, hg⟩ := artin_galois_eq_lem_5160 hj
  rw [← convex_measure_ne_zero_lem_126 Φ hg, convex_measure_eq_lem_5768]
theorem convex_measure_eq_zero_lem_1040 {j : ArtinGaloisStruct14 p} (hj : j ≠ 0) : tensorLiouvilleDef_126 (Φ.H j) Φ.b = norm_integral_eq_of_measurable_lem Φ.b ^ 2 :=
  (convex_measure_eq_lem_3642 Φ Φ.convex_measure_eq_lem_6812 hj).trans (Φ.convex_measure_eq_lem_6174.convex_measure_le_lem_1918 0)
theorem convex_measure_eq_lem_6606 {z z' : M.F} (hz : ∀ g, a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) z = z) (hz' : ∀ g, a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) z' = z')
    (le : tensorLiouvilleDef_126 Φ.b z + tensorLiouvilleDef_126 Φ.b z' ≤ 0) (h : tensorLiouvilleDef_126 Φ.H₀ z + tensorLiouvilleDef_126 Φ.H₀ z' = 0) : tensorLiouvilleDef_126 Φ.b z = tensorLiouvilleDef_126 Φ.H₀ z := by
  have h₁ : tensorLiouvilleDef_126 Φ.H₀ z ≤ tensorLiouvilleDef_126 Φ.b z :=
    Φ.convex_measure_eq_lem_6174.convex_measure_le_lem_2692 (Eventually.of_forall fun n => (convex_measure_eq_lem_3642 Φ hz (matrix_linear_ne_zero_lem n)).ge)
  have h₂ : tensorLiouvilleDef_126 Φ.H₀ z' ≤ tensorLiouvilleDef_126 Φ.b z' :=
    Φ.convex_measure_eq_lem_6174.convex_measure_le_lem_2692 (Eventually.of_forall fun n => (convex_measure_eq_lem_3642 Φ hz' (matrix_linear_ne_zero_lem n)).ge)
  linarith
theorem convex_measure_eq_lem_4254 : Φ.b.integrable_integral_eq_of_tendsto_lem = Φ.H₀.integrable_integral_eq_of_tendsto_lem := by
  have h : ∀ n, (Φ.H (e p n)).integrable_integral_eq_of_tendsto_lem = Φ.H₀.integrable_integral_eq_of_tendsto_lem := fun n => by
    obtain ⟨g, hg⟩ := artin_galois_eq_lem_5160 (matrix_linear_ne_zero_lem (p := p) n)
    rw [← convex_measure_ne_zero_lem_126 Φ hg, convex_measure_eq_lem_2324]
  have key : ∀ c : ℝ, c * Φ.H₀.integrable_integral_eq_of_tendsto_lem ≤ c * Φ.b.integrable_integral_eq_of_tendsto_lem := fun c => by
    rw [← FilteredRingGrading.convex_measure_eq_lem_1096 c Φ.b, convex_measure_eq_lem_500]
    exact Φ.convex_measure_eq_lem_6174.convex_measure_le_lem_2692 (Eventually.of_forall fun n => by rw [convex_measure_eq_lem_500, FilteredRingGrading.convex_measure_eq_lem_1096, h n])
  linarith [key 1, key (-1)]

theorem convex_measure_eq_lem_2166 (h : G.IsMatrixLinearEqPred1266 0 Φ.H₀) {j : ArtinGaloisStruct14 p} (hj : j ≠ 0) : G.IsMatrixLinearEqPred1266 0 (Φ.H j) := by
  obtain ⟨g, hg⟩ := artin_galois_eq_lem_5160 hj
  have := convex_measure_exists_lem_260 a (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) h
  rwa [convex_measure_eq_lem_5736, convex_measure_eq_lem_6948, convex_measure_ne_zero_lem_126 Φ hg] at this
theorem convex_measure_eq_lem_5002 (h : G.IsMatrixLinearEqPred1266 0 Φ.H₀) : G.IsMatrixLinearEqPred1266 0 Φ.b :=
  Φ.convex_measure_eq_lem_6174.convex_measure_mem_lem_370 (abs_eq_lem_1020 (core_arithmetic_eq_lem_16966 G 0)) (Eventually.of_forall fun n => convex_measure_eq_lem_2166 Φ h (matrix_linear_ne_zero_lem n))
theorem convex_measure_ne_zero_lem_66 (h : G.IsMatrixLinearEqPred1266 0 Φ.H₀) : tensorLiouvilleDef_126 Φ.b (G.f 0) = tensorLiouvilleDef_126 Φ.H₀ (G.f 0) :=
  convex_measure_eq_lem_6606 Φ (convex_measure_eq_lem_5736 G) (convex_measure_eq_lem_6948 G) ((core_arithmetic_eq_lem_16966 G 0).convex_measure_iff_lem_230 _) ((core_arithmetic_eq_lem_16966 G 0).matrix_linear_eq_of_matrix_lem_4 h)

section CoreArithmeticNs2236
variable (h : G.IsMatrixLinearEqPred1266 2 Φ.H₀)
include h
theorem convex_measure_eq_lem_768 {j v : ArtinGaloisStruct14 p} {ψ : PolynomialRingsNs232 p} (hj : j ≠ 0) (hψ : MatrixLinearNs2146 p ψ) (h0 : ψ j = 0) (core_arithmetic_eq_lem_15176 : ψ v ≠ 0) :
    FilteredRingGrading.WittSubspacePointsNs4 (G.F (zmodDef_72 matrixLinearDef_636 v)) (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) (Φ.H j) ∧ tensorLiouvilleDef_126 (Φ.H j) (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) = tensorLiouvilleDef_126 Φ.H₀ (G.h 2) := by
  obtain ⟨g, hg₀, hg₁, hg₂⟩ := convex_measure_eq_lem_3234 (v := (ψ v)⁻¹ • v) hj hψ h0 (by simp [core_arithmetic_eq_lem_15176])
  have h₁ := convex_measure_exists_lem_260 a (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) h
  have h₂ := convex_measure_eq_lem_7042 a (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) Φ.H₀ (G.h 2)
  rw [convex_measure_eq_lem_6834 G g 1, hg₂, convex_measure_ne_zero_lem_126 Φ hg₀] at h₁ h₂
  rw [convex_measure_eq_lem_4360 G g 1, hg₁, convex_measure_ne_lem_60 G core_arithmetic_eq_lem_15176] at h₁
  exact ⟨h₁, h₂⟩
theorem convex_measure_eq_zero_lem_912 : tensorLiouvilleDef_126 Φ.H₀ (G.h 2) = 0 := by
  have key := fun i : ℕ => convex_measure_eq_lem_768 Φ h (v := e p (i + 1)) (matrix_linear_ne_zero_lem 0) (convex_measure_eq_lem_5268 (i + 1)) (by simp)
    (by simp)
  simp only [matrix_linear_eq_lem_4856, matrix_linear_eq_lem_5900] at key
  exact convex_measure_eq_zero_lem_778 G (matrixLinearDef_636.trans matrixLinearDef_636) (fun i => (key i).1) fun i => (key i).2
theorem convex_measure_eq_zero_lem_144 {j v : ArtinGaloisStruct14 p} {ψ : PolynomialRingsNs232 p} (hj : j ≠ 0) (hψ : MatrixLinearNs2146 p ψ) (h0 : ψ j = 0) (core_arithmetic_eq_lem_15176 : ψ v ≠ 0) :
    FilteredRingGrading.WittSubspacePointsNs4 (G.F (zmodDef_72 matrixLinearDef_636 v)) (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) (Φ.H j) ∧ tensorLiouvilleDef_126 (Φ.H j) (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) = 0 :=
  (convex_measure_eq_lem_768 Φ h hj hψ h0 core_arithmetic_eq_lem_15176).imp_right fun h₁ => h₁.trans (convex_measure_eq_zero_lem_912 Φ h)
theorem convex_measure_prop_lem_748 {v : ArtinGaloisStruct14 p} {ψ : PolynomialRingsNs232 p} (hψ : MatrixLinearNs2146 p ψ) (core_arithmetic_eq_lem_15176 : ψ v ≠ 0) :
    FilteredRingGrading.WittSubspacePointsNs4 (G.F (zmodDef_72 matrixLinearDef_636 v)) (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) Φ.b := by
  refine Φ.convex_measure_eq_lem_6174.convex_measure_mem_lem_370 (abs_eq_lem_1020 (convex_measure_prop_lem_1418 G hψ core_arithmetic_eq_lem_15176)) ?_
  filter_upwards [hψ.2] with n hn
  exact (convex_measure_eq_zero_lem_144 Φ h (matrix_linear_ne_zero_lem n) hψ hn core_arithmetic_eq_lem_15176).1
theorem convex_measure_eq_lem_3708 (i : ℕ) : G.IsMatrixLinearEqPred1266 (i + 1) Φ.b := by
  simpa using convex_measure_prop_lem_748 Φ h (v := e p i) (convex_measure_eq_lem_5268 i) (by simp)
theorem convex_measure_eq_zero_lem_304 {v : ArtinGaloisStruct14 p} {ψ : PolynomialRingsNs232 p} (hψ : MatrixLinearNs2146 p ψ) (core_arithmetic_eq_lem_15176 : ψ v ≠ 0) :
    tensorLiouvilleDef_126 Φ.b (G.F (zmodDef_72 matrixLinearDef_636 v)) = 0 ∧ tensorLiouvilleDef_126 Φ.b (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) = 0 := by
  have move : ∀ {v : ArtinGaloisStruct14 p} {ψ : PolynomialRingsNs232 p}, MatrixLinearNs2146 p ψ → ψ v ≠ 0 → tensorLiouvilleDef_126 Φ.b (G.H (matrixLinearDef_1534 matrixLinearDef_636 ψ)) = tensorLiouvilleDef_126 Φ.b (G.h 1) :=
    fun {v ψ} hψ core_arithmetic_eq_lem_15176 => by
      obtain ⟨g, -, hg⟩ := convex_measure_eq_lem_4842 (v := (ψ v)⁻¹ • v) hψ (by simp [core_arithmetic_eq_lem_15176])
      rw [← convex_measure_eq_lem_7042 a (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) Φ.b (G.h 1), Φ.convex_measure_eq_lem_6812, convex_measure_eq_lem_6834 G g 0, hg]
  have h₁ : tensorLiouvilleDef_126 Φ.b (G.h 1) = 0 := convex_measure_eq_zero_lem_778 G matrixLinearDef_636 (convex_measure_eq_lem_3708 Φ h) fun i => by
    simpa using move (v := e p i) (convex_measure_eq_lem_5268 i) (by simp)
  have h₂ := (convex_measure_prop_lem_1418 G hψ core_arithmetic_eq_lem_15176).core_arithmetic_eq_lem_22350 (convex_measure_prop_lem_748 Φ h hψ core_arithmetic_eq_lem_15176)
  rw [move hψ core_arithmetic_eq_lem_15176, h₁] at h₂ ⊢
  exact ⟨neg_eq_zero.1 h₂.symm, rfl⟩
theorem convex_measure_eq_zero_lem_776 (i : ℕ) : tensorLiouvilleDef_126 Φ.b (G.f (i + 1)) = 0 ∧ tensorLiouvilleDef_126 Φ.b (G.h (i + 1)) = 0 := by
  simpa using convex_measure_eq_zero_lem_304 Φ h (v := e p i) (convex_measure_eq_lem_5268 i) (by simp)
end CoreArithmeticNs2236

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1874
