module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart11
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableSuppIntegralPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 ConvexMeasureNs2026
namespace ConvexMeasureNs2022
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L) {k : ℕ} (E : h.ArtinGaloisNs1830 k)

theorem sum_le_lem_52 {p : L × L} (hp : p ≠ 0) :
    E.matrixLinearDef_38.matrix_linear_le_lem_12 ≤ ∑ v, tensorLiouvilleDef_126 (E.z v) (E.matrixLinearDef_38.convex_measure_eq_lem_120 (-(E.g v 0 1), E.g v 0 0)) - norm_integral_eq_of_measurable_lem (E.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 := by
  have h1 := E.toData2.convex_measure_eq_lem_2138
  have h2 := E.matrixLinearDef_38.matrix_linear_le_lem_1108 hp
  have h3 : ∀ v, E.matrixLinearDef_38.matrixDef_630 (E.g v) (E.z v) (E.R v) ≤ tensorLiouvilleDef_126 (E.z v) (E.matrixLinearDef_38.convex_measure_eq_lem_120 (-(E.g v 0 1), E.g v 0 0)) :=
    fun v => (ConvexMeasureNs2026.matrix_linear_le_lem_220 (E.det v) E.matrixLinearDef_38 (E.z v) (E.R v) (E.int v)).2
  simp only [ConvexMeasureNs2026.Data2.PolynomialRingsLemmasNs] at h1
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h3 v
  linarith

theorem convex_measure_eq_lem_6566 {j : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc ((E.PolynomialRingsNs1248 : ℝ) - j - 1) (E.PolynomialRingsNs1248 - j)) :
    E.toData2.IsArtinGaloisLtPred2 a = j + 1 := by
  have hc : ⌈a⌉ = (E.PolynomialRingsNs1248 : ℤ) - j := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  simp only [ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2, hc]
  omega

theorem sum_le_lem_614 : ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (E.toData2.matrixLinearDef_1052 (j + 1)).matrix_linear_le_lem_12 ≤ E.matrixLinearDef_38.matrix_linear_le_lem_12 := by
  set f : ℝ → ℝ := fun a => (E.matrixLinearDef_38.step a).matrix_linear_le_lem_12 with hf
  have core_arithmetic_eq_zero_lem_46 : ∀ a, 0 ≤ f a := fun a => ConvexMeasureNs2026.MatrixLinearNs1896.tendsto_le_lem_40 _
  have hint : Integrable f := ConvexMeasureNs2026.ConvexMeasureNs2050.integrable_mono_eq_lem E.matrixLinearDef_38
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((E.PolynomialRingsNs1248 : ℝ) - j - 1) (E.PolynomialRingsNs1248 - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * E.PolynomialRingsNs1248)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have zmodDef_48 : ∀ j, ∫ a in s j, f a = (E.toData2.matrixLinearDef_1052 (j + 1)).matrix_linear_le_lem_12 := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (E.toData2.matrixLinearDef_1052 (j + 1)).matrix_linear_le_lem_12)
      (fun a ha => by simp only [hf]; rw [show E.matrixLinearDef_38.step a = E.toData2.matrixLinearDef_1052 (E.toData2.IsArtinGaloisLtPred2 a) from rfl,
        convex_measure_eq_lem_6566 h E    ha])]
    simp [setIntegral_const, Real.volume_real_Ioc]
  calc ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (E.toData2.matrixLinearDef_1052 (j + 1)).matrix_linear_le_lem_12
      = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), ∫ a in s j, f a := Finset.sum_congr rfl fun j _ => (zmodDef_48 j).symm
    _ = ∫ a in ⋃ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), s j, f a :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn).symm
    _ ≤ ∫ a, f a := setIntegral_le_integral hint (Filter.Eventually.of_forall core_arithmetic_eq_zero_lem_46)
    _ = E.matrixLinearDef_38.matrix_linear_le_lem_12 := rfl

theorem combinatorics_graph_le_lem_808 (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) (v : Fin k) (i j : Fin 2) :
    E.g v i j = ((!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : L) := by
  rw [E.cast v, hg v]
  rfl

theorem convex_measure_prop_lem_1668 (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.MatrixLinearNs2764 ((Q : L), 1) := by
  refine ⟨fun h0 => one_ne_zero (congrArg Prod.snd h0), fun v => ?_⟩
  simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, combinatorics_graph_le_lem_808 h E hg]
  simp
  exact_mod_cast (show Q + (v : ℕ) ≠ 0 by omega)

theorem convex_measure_eq_zero_lem_1134 : h.sumDef_304 (E.polynomialRingsDef_1168 0) = 0 := by
  have : h.e (Fin 0) (E.polynomialRingsDef_1168 0) = ⊥ := Subtype.ext (Subsingleton.elim _ _)
  simp only [Ext.sumDef_304, this, ← ConvexMeasureNs62.convex_measure_eq_lem_5944 h.deg, ConvexMeasureNs62.convex_measure_eq_zero_lem_26, zero_div]

theorem polynomial_rings_le_lem_1294 {d k R : ℝ} (core_arithmetic_eq_lem_3242 : 1 ≤ d) (schemes_curves_mem_lem_272 : 1 ≤ k) (hR1 : 1 ≤ R) :
    1 ≤ 4 * d * k ^ 2 * R ∧ 2 * k * (k * R + 1) ≤ 4 * d * k ^ 2 * R ∧
      4 * d * (k * R + 1) ≤ (4 * d * k ^ 2 * R) ^ 2 ∧ k ^ 2 ≤ k ^ 3 ∧ k * R + 1 ≤ 2 * (k * R) ∧ 1 ≤ k * R := by
  have h_le_hyp_916 : k ≤ k ^ 2 := by nlinarith
  have h_le_hyp_14672 : 1 ≤ k * R := by nlinarith
  have h_le_hyp_15090 : k ^ 2 ≤ k ^ 2 * R := by nlinarith
  have matrix_linear_le_lem_796 : 1 ≤ k ^ 2 * R := by nlinarith
  have hdk : k ^ 2 * R ≤ d * (k ^ 2 * R) := by nlinarith
  have hx : 4 ≤ 4 * d * k ^ 2 * R := by nlinarith
  refine ⟨by linarith, by nlinarith, ?_, by nlinarith, by linarith, h_le_hyp_14672⟩
  have hxx : 4 * (4 * d * k ^ 2 * R) ≤ (4 * d * k ^ 2 * R) ^ 2 := by nlinarith
  have e1 : d * (k * R) ≤ d * (k ^ 2 * R) := by nlinarith
  nlinarith

theorem core_arithmetic_le_lem_5224 {c1 PolynomialRingsNs1248 K Λ h_le_hyp_10052 : ℝ} (hc1 : 0 ≤ c1) (hK : 0 ≤ K) (h_eq_hyp_1778 : PolynomialRingsNs1248 = K) (h_le_hyp_668 : PolynomialRingsNs1248 + 1 ≤ 2 * K)
    (h_le_hyp_8590 : 0 ≤ h_le_hyp_10052) (h_log_le_hyp_1030 : h_le_hyp_10052 ≤ 2 * Λ) : 2 * PolynomialRingsNs1248 * (c1 * (PolynomialRingsNs1248 + 1) * h_le_hyp_10052) ≤ 8 * c1 * K ^ 2 * Λ := by
  subst h_eq_hyp_1778
  have h1 : (PolynomialRingsNs1248 + 1) * h_le_hyp_10052 ≤ (2 * PolynomialRingsNs1248) * (2 * Λ) := mul_le_mul h_le_hyp_668 h_log_le_hyp_1030 h_le_hyp_8590 (by linarith)
  have h2 : 0 ≤ 2 * PolynomialRingsNs1248 * c1 := by positivity
  have := mul_le_mul_of_nonneg_left h1 h2
  nlinarith

end ConvexMeasureNs2022
end AnalyticZeroFree.Field
