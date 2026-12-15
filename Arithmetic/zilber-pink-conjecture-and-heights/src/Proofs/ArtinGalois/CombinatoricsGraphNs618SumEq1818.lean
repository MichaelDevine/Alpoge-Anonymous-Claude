module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois416
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart6
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMapsMatrixLinearEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart9

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
namespace ArtinGaloisNs1896
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

theorem sum_eq_lem_1818 (E : h.ArtinGaloisNs1830 k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : h.W.ConvexMeasureNs104 (polyDef_126 E s n e) := by
  unfold polyDef_126 artinGaloisDef_416
  exact ConvexMeasureNs2026.MatrixLinearNs1020.matrix_linear_eq_lem_3860 fun v =>
    CoreArithmeticNs170.ConvexMeasureNs104.map _ (ConvexMeasureNs2026.CoreArithmeticNs2876.matrix_linear_prop_lem_1896 fun _ => (E.fin v).2 _)

theorem core_arithmetic_eq_lem_18552 (E : h.ArtinGaloisNs1830 k) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (m * s v)) (e : ℕ) : polyDef_126 E s (-(m : ℤ)) e = ⊤ := by
  simp only [polyDef_126, artinGaloisDef_416]
  refine iInf_eq_top.mpr fun v => ?_
  have core_arithmetic_exists_lem_630 : ∀ i : Fin e, (E.z v).step (((-(m : ℤ) * (s v : ℤ) : ℤ) : ℝ) - (i : ℝ)) = ⊤ := by
    intro i
    apply top_unique
    rw [← (hm v).2.1]
    apply (E.z v).anti
    push_cast
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith
  simp only [core_arithmetic_exists_lem_630, ConvexMeasureNs2026.convex_measure_eq_lem_6178]
  apply CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_surj_lem
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (ConvexMeasureNs2026.det_ne_zero_of_matrix_lem_50 (E.det v) e)

def coreArithmeticDef_2710 (E : h.ArtinGaloisNs1830 k) (R : Fin k → ℕ) (hR : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (R v)) : ConvexMeasureNs2026.Data2 h.W.M k where
  g := E.g
  det := E.det
  IsMatrixLePred24 := E.IsMatrixLePred24
  z := E.z
  R := R
  int := hR

theorem core_arithmetic_eq_lem_16650 (E : h.ArtinGaloisNs1830 k) (R : Fin k → ℕ) (hR : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (R v))
    (h₀ : E.MatrixLinearNs2764 (0, 1)) : (coreArithmeticDef_2710 E R hR).convex_measure_eq_lem_120 (0, 1) = E.convex_measure_eq_lem_120 (0, 1) := by
  have h₀' : (coreArithmeticDef_2710 E R hR).MatrixLinearNs2764 (0, 1) := h₀
  rw [← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ h₀', ← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ h₀]
  have key := ConvexMeasureNs2026.sum_eq_lem_1406 E.toData2 (coreArithmeticDef_2710 E R hR) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [coreArithmeticDef_2710]⟩) (fun v => by simp [coreArithmeticDef_2710])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simpa using key

theorem sum_eq_lem_236 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) : h.ConvexMeasureReductionNs2 (E.convex_measure_eq_lem_120 (0, 1)) := by
  exact ArtinGaloisNs2854.witt_subspace_eq_lem_3204 h E h₀

theorem sum_prop_lem_40 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (m * s v)) : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 (0, 1)) (m * ∑ v, s v) := by
  have key := ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 (coreArithmeticDef_2710 E (fun v => m * s v) hm) (p := ((0 : L), (1 : L)))
    (by simp)
  have h₀' : (coreArithmeticDef_2710 E (fun v => m * s v) hm).MatrixLinearNs2764 (0, 1) := h₀
  rw [ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ h₀', core_arithmetic_eq_lem_16650 E _ hm h₀] at key
  have h_eq_hyp_1778 : (coreArithmeticDef_2710 E (fun v => m * s v) hm).PolynomialRingsNs1248 = m * ∑ v, s v := by
    simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, coreArithmeticDef_2710, Finset.mul_sum]
  rwa [h_eq_hyp_1778] at key

theorem artin_galois_eq_zero_lem_800 {y : h.W.M.F} {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) (x : ℤ)
    (hx : x < -(R : ℤ) + 1 ∨ (R : ℤ) + 1 ≤ x) : h.sumDef_304 (y.step (x : ℝ)) = 0 := by
  rcases hx with hx | hx
  · have : y.step (x : ℝ) = ⊤ := by
      apply top_unique
      rw [← hy.2.1]
      apply y.anti
      have : (x : ℝ) ≤ -(R : ℝ) := by exact_mod_cast (by omega : x ≤ -(R : ℤ))
      exact this
    rw [this, h.artin_galois_eq_zero_lem_414]
  · have : y.step (x : ℝ) = ⊥ := by
      apply bot_unique
      rw [← hy.2.2]
      apply y.anti
      have : (R : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hx
      exact this
    rw [this, h.sum_eq_zero_lem_260]

theorem sum_mem_lem_972 {y : h.W.M.F} (hy : h.ConvexMeasureReductionNs2 y) {R : ℕ} (hR : ConvexMeasureNs2026.ConvexMeasureNs836 y R) :
    h.height_2 y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, h.sumDef_304 (y.step i) := by
  show -∫ a, h.sumDef_304 (y.step a) = _
  rw [hR.sum_integral_mem_lem_10 (fun S => h.sumDef_304 S) h.sum_eq_zero_lem_260 h.artin_galois_eq_zero_lem_414]

theorem artin_galois_le_lem_3508 (S : h.W.M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 S ≤ 1 := by
  calc _ ≤ ConvexMeasureNs826.matrixLinearDef_900 (⊤ : h.W.M.Sub Unit) := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone le_top
    _ = 1 := by rw [ConvexMeasureNs826.card_eq_lem_38, h.W.mass]; simp

end ArtinGaloisNs1896
end AnalyticZeroFree.Field
