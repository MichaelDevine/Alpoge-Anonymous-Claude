module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart59
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs20Part2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def convexMeasureDef_428 (z : M.F) (q : ℕ) : FilteredRingGrading (M.Sub (Fin q)) := convexMeasureDef_684 fun i : Fin q => z.convex_measure_eq_lem_126 (i : ℕ)
def matrixDef_52 (z : M.F) (R : ℕ) : M.Sub (Fin (2 * R)) := sum_eq_of_has_deriv_lem fun i : Fin (2 * R) => z.step (R - i)

namespace MatrixLinearNs1896
variable (𝔟 : MatrixLinearNs1896 M)
def matrixDef_630 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * R) ⊓ matrixDef_52 z R) - R * 𝔟.artinGaloisDef_56
def convex_measure_le_lem_46 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ := limUnder atTop fun q : ℕ =>
  (tensorLiouvilleDef_126 (convexMeasureDef_428 z q) (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q)) - tensorLiouvilleDef_126 (convexMeasureDef_428 (0 : M.F) q) (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q))) / q
def abelianHeightsDef_4 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) : M.Sub Unit :=
  (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * R + 1) ⊓ sum_eq_of_has_deriv_lem fun i : Fin (2 * R + 1) =>
    z.step (R - i + if (i : ℕ) < j then 1 else 0)).map (artinGaloisDef_50 K _ j) ⊔ z.step (R - j + 1)
end MatrixLinearNs1896

def MatrixLinearNs1896.convexMeasureDef_436 (𝔟 : MatrixLinearNs1896 M) (g : Matrix (Fin 2) (Fin 2) K) (c : ConvexMeasureNs20 M) : M.Sub Unit :=
  ⨆ j : Fin (2 * c.R + 1), 𝔟.abelianHeightsDef_4 g c.z c.R j ⊓ c.z'.step (j - c.R)

structure CoreArithmeticNs2430 (M : ConvexMeasureNs826.{0} K) where
  step : ℝ → MatrixLinearNs1896 M
  fin : (Set.range step).Finite
  deg : ∀ a, (step a).ConvexMeasureNs128
  anti : Antitone step
  left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, step s = step a
  low : ∃ a, step a = MatrixLinearNs1896.const ⊤
  high : ∃ a, step a = MatrixLinearNs1896.const ⊥

namespace CoreArithmeticNs2430
variable (c c' : CoreArithmeticNs2430 M)
theorem convex_measure_eq_of_mono_lem_18 {L : Type*} [CoreArithmeticExtendNs4 L] (f : MatrixLinearNs1896 M → L) (hf : Monotone f) (ht : f (MatrixLinearNs1896.const ⊤) = ⊤)
    (hb : f (MatrixLinearNs1896.const ⊥) = ⊥) : ConvexMeasureRingNs fun a => f (c.step a) := by
  obtain ⟨a₀, h₀⟩ := c.low
  obtain ⟨a₁, h₁⟩ := c.high
  refine ConvexMeasureRingNs.convex_measure_prop_lem_4 (hf.comp_antitone c.anti) (fun a => ?_) ⟨a₀, by simp only [h₀, ht]⟩
    ⟨a₁, by simp only [h₁, hb]⟩
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun s hs => congrArg f (h s hs)⟩
theorem matrix_linear_eq_lem_9536 (p : K × K) : ConvexMeasureRingNs fun a => (c.step a).convex_measure_eq_lem_120 p :=
  c.convex_measure_eq_of_mono_lem_18 (MatrixLinearNs1896.convex_measure_eq_lem_120 · p) (fun _ _ h => MatrixLinearNs1896.mono_le_lem_2 h p) (MatrixLinearNs1896.convex_measure_eq_lem_1444 _ p) (MatrixLinearNs1896.convex_measure_eq_lem_1444 _ p)
def convex_measure_eq_lem_120 (p : K × K) : M.F := (c.matrix_linear_eq_lem_9536 p).convexMeasureDef_370
theorem matrix_det_ne_zero_lem_38 (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : ConvexMeasureRingNs fun a => (c.step a).mvpoly_poly_ideal_eq_zero_lem_10 g q :=
  c.convex_measure_eq_of_mono_lem_18 (MatrixLinearNs1896.mvpoly_poly_ideal_eq_zero_lem_10 · g q) (fun _ _ h => MatrixLinearNs1896.matrix_det_tendsto_ne_zero_lem h g q) (by rw [MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 _ hg, convex_measure_eq_lem_6178])
    (by rw [MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 _ hg, matrix_linear_eq_lem_10586])
def mvpoly_poly_ideal_eq_zero_lem_10 (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : FilteredRingGrading (M.Sub (Fin q)) := (c.matrix_det_ne_zero_lem_38 g hg q).convexMeasureDef_370
def matrix_linear_le_lem_12 : ℝ := ∫ a, (c.step a).matrix_linear_le_lem_12
def convexMeasureDef_492 : ℝ := limUnder cofinite fun s : K => tensorLiouvilleDef_126 (c.convex_measure_eq_lem_120 (s, 1)) (c'.convex_measure_eq_lem_120 (s, 1))
def matrixDef_626 : ℝ := √(c.convexMeasureDef_492 c + c'.convexMeasureDef_492 c' - 2 * c.convexMeasureDef_492 c')
def matrixDef_630 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  ∫ a, ((c.step a).matrixDef_630 g z R - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0)
def convex_measure_le_lem_46 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ :=
  ∫ a, ((c.step a).convex_measure_le_lem_46 g z - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0)
end CoreArithmeticNs2430

end ConvexMeasureNs2026
end PlacedTensorLiouville
