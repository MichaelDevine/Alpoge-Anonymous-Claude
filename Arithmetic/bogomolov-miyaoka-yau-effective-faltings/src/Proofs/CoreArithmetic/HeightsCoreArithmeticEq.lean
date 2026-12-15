module

public import Proofs.ConvexMeasure.HeightsCoreArithmeticNe
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart29
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart8

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_24462 {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (hM : M.mass_2 = 1) {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = ConvexMeasureNs2026.matrixDef_26 (N v)) {s : K × K} (hs : s ≠ 0) :
    IsPrimeExistsPred2 hM N D.z s = (D.h hM).convex_measure_eq_lem_120 s :=
  convex_measure_eq_lem_2928 hM D N (fun v => ⟨1, by rw [hg, one_smul]⟩) hs

def matrixDef_254 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem det_lt_lem_10 (K : Type) [Field K] (v : Fin 3) : ConvexMeasureNs2026.matrixDef_26 (MatrixLinearNs1366 K v) = matrixMatrixDef_262 K (matrixDef_254 v) := by
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [MatrixLinearNs1366, ConvexMeasureNs2026.matrixDef_26, matrixDef_254, matrixMatrixDef_262]
theorem det_le_lem_34 (v : Fin 3) : (matrixDef_254 v).det = 1 := by
  fin_cases v <;> simp [matrixDef_254]
theorem core_arithmetic_le_lem_3750 (v : Fin 3) : matrixMatrixDef_2 (matrixDef_254 v) ≤ 1 := by
  refine Finset.sup_le fun p _ => ?_
  obtain ⟨i, j⟩ := p
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [matrixDef_254]
theorem prime_ne_zero_lem_44 (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

variable {A : MatrixLinearNs110} {Γ : Type} {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} {l : ℝ≥0} {ρ : ℕ}
theorem prime_eq_lem_218 (P : Nat.Primes) (h : Loc Z) : A.primeDef_126 P (convexMeasureDef_462 A.toConvexMeasureNs210 l Z) = convexMeasureDef_462 (A.res P) l Z := by
  rw [convexMeasureDef_462, MatrixLinearNs110.convex_measure_eq_lem_6320, MatrixLinearNs110.convex_measure_eq_lem_842 P (MatrixLinearNs370.convex_measure_eq_lem_3392 h), convexMeasureDef_462]
theorem core_arithmetic_ne_zero_of_prime_lem_2 (P : Nat.Primes) (y : A.M.F) : A.primeDef_126 P (matrixMatrixDef_14 ρ y) = matrixMatrixDef_14 ρ (A.primeDef_126 P y) := by
  rw [matrixMatrixDef_14, matrixMatrixDef_14, MatrixLinearNs110.convex_measure_lt_lem_308, MatrixLinearNs110.convex_measure_eq_lem_4056]

theorem core_arithmetic_le_lem_4636 {d : ConvexMeasureNs62 A} {C : ℝ} (hA : d.IsLogLePred30 C) (hl : l ≠ 0) (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) :
    A.ConvexMeasureReductionNs2 (matrixMatrixDef_14 ρ (convexMeasureDef_462 A.toConvexMeasureNs210 l Z)) ∧
    d.D (matrixMatrixDef_14 ρ (convexMeasureDef_462 A.toConvexMeasureNs210 l Z)) ≤ C * (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_462 A.toConvexMeasureNs210 l Z) + 1) ∧
    ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I) Unit ((matrixMatrixDef_14 ρ (convexMeasureDef_462 A.toConvexMeasureNs210 l Z)).step a) := by
  have on := ConvexMeasureNs406.convex_measure_eq_lem_6660 (MatrixLinearNs370.convex_measure_iff_lem_274.1 h)
  have val_fld_6358 := on.tensorLiouvilleDef_6 (ξ := l) (by positivity)
  rw [convexMeasureDef_462, ← A.scale l _ hl ⟨I, on⟩]
  obtain ⟨h₁, h₂⟩ := hA.coreArithmeticDef_2316 _ 1 0 one_pos ρ ⟨I, val_fld_6358⟩
  refine ⟨h₁, h₂, fun a => ?_⟩
  rw [matrixMatrixDef_14, FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs
  exacts [CoreArithmeticNs170.ConvexMeasureNs104.top _, .gen ⟨_, _, ⟨I, val_fld_6358⟩, val_fld_6358, rfl⟩, .bot _]

theorem prime_abs_le_lem_4 {d : ConvexMeasureNs62 A} {C : ℝ} (hA : d.IsLogLePred30 C) (h : Loc Z) : A.ConvexMeasureReductionNs2 (matrixMatrixDef_14 ρ (convexMeasureDef_462 A.toConvexMeasureNs210 l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [convexMeasureDef_462, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    exact (MatrixLinearNs110.ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20.convex_measure_prop_lem 0 one_pos).convex_measure_le_lem_8 ρ
  · exact (core_arithmetic_le_lem_4636 hA hl h.choose_spec).1

theorem core_arithmetic_le_of_prime_lem_70 {d : ConvexMeasureNs62 A} {C : ℝ} (hA : d.IsLogLePred30 C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.ConvexMeasureReductionNs2 (y v))
    (hρ : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) ρ) (P : Nat.Primes) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsPrimeExistsPred2 A.mass (MatrixLinearNs1366 ℚ) y (0, 1)) ≤
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (primeDef_4 (K := AlgebraicClosure (ZMod P)) P (MatrixLinearNs1366 _) (fun v => A.primeDef_126 P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, rfl, hR⟩ := card_eq_of_inj_zmod_lem (M := A.M) inj_lt_lem_28 (ρ := fun _ => ρ) hρ
  obtain ⟨D', hg', hz', hR'⟩ := card_eq_of_inj_zmod_lem (M := (A.res P).M) inj_lt_lem_28 (ρ := fun _ => ρ)
    fun v => MatrixLinearNs110.convex_measure_eq_lem_2164 P (hρ v)
  let E : MatrixLinearNs110.WittSubspaceNs624 A 3 := ⟨D, matrixDef_254, fun v => (hg v).trans (det_lt_lem_10 ℚ v), det_le_lem_34, hf, 1, core_arithmetic_le_lem_3750⟩
  obtain ⟨IsSumPrimeExistsPred2, h0, -, hP⟩ := hA.goodReduction E
  have abelian_heights_eq_lem_3072 := (hP P D' ⟨fun v => (hg' v).trans (det_lt_lem_10 _ v), congrFun hz', hR'.trans hR.symm⟩).1
    (0, 1) (0, 1) (prime_ne_zero_lem_44 ℚ) (prime_ne_zero_lem_44 _)
  rw [← core_arithmetic_eq_lem_24462 _ D' hg' (prime_ne_zero_lem_44 _), ← core_arithmetic_eq_lem_24462 _ D hg (prime_ne_zero_lem_44 ℚ), hz'] at abelian_heights_eq_lem_3072
  rw [convex_measure_eq_of_inj_lem_26 (A.res P).mass P inj_lt_lem_28 fun v => ⟨ρ, MatrixLinearNs110.convex_measure_eq_lem_2164 P (hρ v)⟩]
  exact le_of_sq_le_sq (abelian_heights_eq_lem_3072.ge.trans' (by linarith [h0 P])) (convex_measure_eq_zero_lem_728 _)

end PlacedTensorLiouville.Heights
