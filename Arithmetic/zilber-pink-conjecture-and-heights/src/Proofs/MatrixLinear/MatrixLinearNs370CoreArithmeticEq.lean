module
public import Proofs.ConvexMeasure.ConvexMeasureNs2122CoreArithmeticNe
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart29
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_3392)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_24462 {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (hM : M.mass_2 = 1) {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = ConvexMeasureNs2026.matrixDef_26 (N v)) {s : K × K} (hs : s ≠ 0) :
    IsPrimeExistsPred2 hM N D.z s = (D.h hM).convex_measure_eq_lem_120 s :=
  convex_measure_eq_lem_2928 hM D N (fun v => ⟨1, by rw [hg v, one_smul]⟩) hs

def matrixDef_254 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem det_lt_lem_10 (K : Type) [Field K] (v : Fin 3) : ConvexMeasureNs2026.matrixDef_26 (MatrixLinearNs1366 K v) = matrixMatrixDef_262 K (matrixDef_254 v) := by
  ext a b
  fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [matrixDef_254, MatrixLinearNs1366, ConvexMeasureNs2026.matrixDef_26, matrixMatrixDef_262]
theorem det_le_lem_34 (v : Fin 3) : (matrixDef_254 v).det = 1 := by
  fin_cases v <;> simp [matrixDef_254, Matrix.det_fin_two]
theorem core_arithmetic_le_lem_3750 (v : Fin 3) : matrixMatrixDef_2 (matrixDef_254 v) ≤ 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [matrixDef_254]
theorem prime_ne_zero_lem_44 (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := by
  simp [Prod.ext_iff]

variable {A : MatrixLinearNs110} {Γ : Type} {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} {l : ℝ≥0} {ρ : ℕ}
theorem prime_eq_lem_218 (P : Nat.Primes) (h : Loc Z) : A.primeDef_126 P (convexMeasureDef_462 A.toConvexMeasureNs210 l Z) = convexMeasureDef_462 (A.res P) l Z := by
  rw [convexMeasureDef_462, convexMeasureDef_462, A.convex_measure_eq_lem_6320, A.convex_measure_eq_lem_842 P (MatrixLinearNs370.convex_measure_eq_lem_3392 h)]
theorem core_arithmetic_ne_zero_of_prime_lem_2 (P : Nat.Primes) (y : A.M.F) : A.primeDef_126 P (matrixMatrixDef_14 ρ y) = matrixMatrixDef_14 ρ (A.primeDef_126 P y) := by
  rw [matrixMatrixDef_14, matrixMatrixDef_14, A.convex_measure_lt_lem_308, A.convex_measure_eq_lem_4056]

private theorem matrix_linear_eq_lem_5190 {c : ℝ≥0} (hc : c ≠ 0) (y : A.M.F) :
    (c • y).convex_measure_prop_lem 1 0 one_pos = c • y.convex_measure_prop_lem (1 / c) 0 (by positivity) := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  refine FilteredRingGrading.ext (funext fun a => ?_)
  have e : a / c / (1 / c) = a := by field_simp
  rw [FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_eq_lem_7182 hc, FilteredRingGrading.convex_measure_eq_lem_7182 hc, FilteredRingGrading.convex_measure_eq_lem_5548]
  simp only [zero_add, sub_zero, div_one, one_mul, e]
  ring_nf

private theorem convex_measure_lt_lem_226 {c : ℝ≥0} (hc : c ≠ 0) (B : ℝ≥0) (y : A.M.F) : (c • y).convex_measure_le_lem_8 (c * B) = c • y.convex_measure_le_lem_8 B := by
  have hc' : (0 : ℝ) < c := by positivity
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_lem_7182 hc, FilteredRingGrading.convex_measure_eq_lem_7182 hc, FilteredRingGrading.convex_measure_le_lem_2954, NNReal.coe_mul]
  simp only [div_le_iff₀ hc', neg_mul, mul_comm (B : ℝ)]

theorem core_arithmetic_le_lem_4636 {d : ConvexMeasureNs62 A} {C : ℝ} (hA : d.IsLogLePred30 C) (hl : l ≠ 0) (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) :
    A.ConvexMeasureReductionNs2 (matrixMatrixDef_14 ρ (convexMeasureDef_462 A.toConvexMeasureNs210 l Z)) ∧
    d.D (matrixMatrixDef_14 ρ (convexMeasureDef_462 A.toConvexMeasureNs210 l Z)) ≤ C * (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_462 A.toConvexMeasureNs210 l Z) + 1) ∧
    ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I) Unit ((matrixMatrixDef_14 ρ (convexMeasureDef_462 A.toConvexMeasureNs210 l Z)).step a) := by
  have on : (ConvexMeasureNs406.F (Setoid.ker Z)).ConvexMeasureNs1992 I := ConvexMeasureNs406.convex_measure_eq_lem_6660 (MatrixLinearNs370.convex_measure_iff_lem_274.1 h)
  have hl' : (0 : ℝ) < 1 / (l : ℝ) := by positivity
  obtain ⟨fin, hD⟩ := hA.coreArithmeticDef_2316 _ (1 / l) 0 hl' (ρ / l) ⟨I, on⟩
  have e : matrixMatrixDef_14 ρ (convexMeasureDef_462 A.toConvexMeasureNs210 l Z) =
      l • ((A.F (ConvexMeasureNs406.F (Setoid.ker Z))).convex_measure_prop_lem (1 / l) 0 hl').convex_measure_le_lem_8 (ρ / l) := by
    rw [matrixMatrixDef_14, convexMeasureDef_462, matrix_linear_eq_lem_5190 hl, ← convex_measure_lt_lem_226 hl, mul_div_cancel₀ _ hl]
  rw [e]
  refine ⟨fin.smul l, ?_, fun a => ?_⟩
  · have sc := d.convex_measure_eq_lem_1554 l 0 (((A.F (ConvexMeasureNs406.F (Setoid.ker Z))).convex_measure_prop_lem (1 / l) 0 hl').convex_measure_le_lem_8 (ρ / l))
    rw [FilteredRingGrading.convex_measure_eq_lem_2798] at sc
    rw [sc, convexMeasureDef_462, CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    have h_ne_zero_hyp_608 : (0 : ℝ) < l := by positivity
    calc (l : ℝ) * d.D _ ≤ l * (C * (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (A.F (ConvexMeasureNs406.F (Setoid.ker Z))) + 1 / l)) :=
          mul_le_mul_of_nonneg_left hD h_ne_zero_hyp_608.le
      _ = C * (l * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (A.F (ConvexMeasureNs406.F (Setoid.ker Z))) + 1) := by field_simp
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 hl, FilteredRingGrading.convex_measure_le_lem_2954]
    split_ifs
    · exact .top _
    · exact .gen ⟨_, _, ⟨I, on⟩, on, rfl⟩
    · exact .bot _

theorem prime_abs_le_lem_4 {d : ConvexMeasureNs62 A} {C : ℝ} (hA : d.IsLogLePred30 C) (h : Loc Z) : A.ConvexMeasureReductionNs2 (matrixMatrixDef_14 ρ (convexMeasureDef_462 A.toConvexMeasureNs210 l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [convexMeasureDef_462, CoreArithmeticNs3666.zero_smul']
    exact (MatrixLinearNs110.ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20.convex_measure_prop_lem 0 one_pos).convex_measure_le_lem_8 ρ
  · obtain ⟨I, hI⟩ := h
    exact (core_arithmetic_le_lem_4636 hA hl hI).1

theorem core_arithmetic_le_of_prime_lem_70 {d : ConvexMeasureNs62 A} {C : ℝ} (hA : d.IsLogLePred30 C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.ConvexMeasureReductionNs2 (y v))
    (hρ : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) ρ) (P : Nat.Primes) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsPrimeExistsPred2 A.mass (MatrixLinearNs1366 ℚ) y (0, 1)) ≤
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (primeDef_4 (K := AlgebraicClosure (ZMod P)) P (MatrixLinearNs1366 _) (fun v => A.primeDef_126 P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, hz, hR⟩ := card_eq_of_inj_zmod_lem inj_lt_lem_28 hρ
  let E : MatrixLinearNs110.WittSubspaceNs624 A 3 :=
    { D with submoduleZmodDef_2 := matrixDef_254, cast v := (hg v).trans (det_lt_lem_10 ℚ v), one := det_le_lem_34, fin v := hz ▸ hf v, H := 1,
             bound := core_arithmetic_le_lem_3750 }
  obtain ⟨D', hg', hz', hR'⟩ := card_eq_of_inj_zmod_lem (K := AlgebraicClosure (ZMod P)) inj_lt_lem_28
    fun v => A.convex_measure_eq_lem_2164 P (hρ v)
  have red : E.ArtinGaloisNs1788 P D' :=
    ⟨fun v => (hg' v).trans (det_lt_lem_10 _ v),
      fun v => by rw [hz']; exact congrArg _ (congrFun hz v).symm, hR'.trans hR.symm⟩
  obtain ⟨IsSumPrimeExistsPred2, h_step_hyp_41356, -, law⟩ := hA.goodReduction E
  have e := (law P D' red).1 (0, 1) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 ((0 : AlgebraicClosure (ZMod P)) : OnePoint _))
    (prime_ne_zero_lem_44 ℚ) (ConvexMeasureNs2026.convex_measure_ne_zero_lem_80 _)
  rw [convex_measure_eq_of_inj_lem_26 (A.res P).mass P inj_lt_lem_28 (fun v => ⟨ρ, A.convex_measure_eq_lem_2164 P (hρ v)⟩), ← hz',
    core_arithmetic_eq_lem_24462 _ D' hg' (ConvexMeasureNs2026.convex_measure_ne_zero_lem_80 _), ← hz, core_arithmetic_eq_lem_24462 _ D hg (prime_ne_zero_lem_44 ℚ)]
  exact (pow_le_pow_iff_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) two_ne_zero).1
    (by rw [e]; linarith [h_step_hyp_41356 P])

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights
