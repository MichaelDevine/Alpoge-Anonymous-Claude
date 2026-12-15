module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart85
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs992Part2
import Proofs.ConvexMeasure.ConvexMeasureNs2020MeasurableEq114Part2
import Proofs.ConvexMeasure.ConvexMeasureNs2020CardEq492Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι : Type} [Fintype ι]
open CoreArithmeticNs3666
theorem convex_measure_eq_lem_58 {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (a : ℝ) (ha : x.schemes_curves_eq_lem_2 {a} = 0) :
    ∃ e : M.toCoreArithmeticNs170.matrixLinearDef_1282, e * e = e ∧ CoreArithmeticNs170.Sub.matrixLinearDef_58 e ⊤ = x.step a ∧
      CoreArithmeticNs170.Sub.matrixLinearDef_58 (1 - e) ⊤ = x'.step (-a) :=
  CoreArithmeticNs170.matrix_linear_eq_lem_374 (h.convex_measure_prop_lem_14 ha)
theorem polynomial_rings_iff_lem_330 {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (_hm : x.integrable_integral_eq_of_tendsto_lem = 0) (S : M.Sub Unit) :
    FilteredRingGrading.ConvexMeasureShiftNs2 x x' S ↔
    ∀ a, x.schemes_curves_eq_lem_2 {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) :=
  h.convex_measure_iff_lem_22 S
def artinGaloisDef_56 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : ℝ := matrixLinearDef_900 (CoreArithmeticNs170.Sub.matrixLinearDef_58 f (⊤ : M.Sub Unit))
theorem convex_measure_le_lem_1960 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : 0 ≤ artinGaloisDef_56 f := ENNReal.toReal_nonneg
theorem convex_measure_iff_lem_308 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} : artinGaloisDef_56 f = 0 ↔ f = 0 := by
  rw [artinGaloisDef_56, ← ConvexMeasureNs2020.core_arithmetic_iff_lem_976]
  exact ⟨fun h => of_not_not fun coeff_ne_zero_of_val_lem =>
    (tendsto_mono_exists_lem_2 (bot_lt_iff_ne_bot.2 coeff_ne_zero_of_val_lem)).ne (convex_measure_eq_zero_lem_754.trans h.symm), fun h => by rw [h, convex_measure_eq_zero_lem_754]⟩
theorem convex_measure_le_lem_3422 (f g : M.toCoreArithmeticNs170.matrixLinearDef_1282) : artinGaloisDef_56 (f + g) ≤ artinGaloisDef_56 f + artinGaloisDef_56 g :=
  (tendsto_mono_exists_lem_2.monotone (CoreArithmeticNs170.Sub.submodule_matrix_le_lem_6 f g ⊤)).trans (ConvexMeasureNs2020.core_arithmetic_le_lem_4348 _ _)
theorem convex_measure_le_lem_2446 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : artinGaloisDef_56 (-f) = artinGaloisDef_56 f :=
  congrArg matrixLinearDef_900 (ConvexMeasureNs2020.core_arithmetic_le_lem_4740 f ⊤)
theorem convex_measure_eq_zero_lem_730 (f g : M.toCoreArithmeticNs170.matrixLinearDef_1282) : artinGaloisDef_56 (f * g) ≤ artinGaloisDef_56 f ∧ artinGaloisDef_56 (f * g) ≤ artinGaloisDef_56 g := by
  refine ⟨tendsto_mono_exists_lem_2.monotone (ConvexMeasureNs2020.core_arithmetic_iff_lem_656 f g), ?_⟩
  rw [artinGaloisDef_56, artinGaloisDef_56, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128]
  exact ConvexMeasureNs2020.core_arithmetic_le_lem_484 f _
theorem convex_measure_eq_lem_5170 {e e' : M.toCoreArithmeticNs170.matrixLinearDef_1282} (he : e * e = e) (matrix_linear_eq_zero_lem_1192 : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : artinGaloisDef_56 (e + e') = artinGaloisDef_56 e + artinGaloisDef_56 e' := by
  obtain ⟨hs, hi⟩ := ConvexMeasureNs2020.core_arithmetic_eq_lem_17122 (ι := Unit) he matrix_linear_eq_zero_lem_1192 h h'
  have hm := convex_measure_eq_lem_6674 (CoreArithmeticNs170.Sub.matrixLinearDef_58 e (⊤ : M.Sub Unit)) (CoreArithmeticNs170.Sub.matrixLinearDef_58 e' ⊤)
  rw [hi, convex_measure_eq_zero_lem_754, add_zero] at hm
  rw [artinGaloisDef_56, hs, hm, artinGaloisDef_56, artinGaloisDef_56]
theorem card_le_lem_1120 (f g : M.toCoreArithmeticNs170.matrixLinearDef_1282) (S : M.Sub ι) :
    ConvexMeasureNs2062.convexMeasureDef_34 (S.matrixLinearDef_58 f : M.Sub ι) (S.matrixLinearDef_58 g) ≤ 2 * Fintype.card ι * artinGaloisDef_56 (f - g) := by
  have h₂ := ConvexMeasureNs2020.card_le_lem_862 g f S
  rw [← neg_sub, ← artinGaloisDef_56, convex_measure_le_lem_2446, artinGaloisDef_56] at h₂
  rw [ConvexMeasureNs2062.convex_measure_le_lem_906, artinGaloisDef_56]
  linarith [ConvexMeasureNs2020.card_le_lem_862 f g S]
theorem tendsto_eq_lem_516 (f : ℕ → M.toCoreArithmeticNs170.matrixLinearDef_1282)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, matrixLinearDef_900 (CoreArithmeticNs170.Sub.matrixLinearDef_58 (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toCoreArithmeticNs170.matrixLinearDef_1282,
      Tendsto (fun n => matrixLinearDef_900 (CoreArithmeticNs170.Sub.matrixLinearDef_58 (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  ConvexMeasureNs2020.tendsto_eq_lem_416 f h
theorem tendsto_sum_mem_lem_4 {J : Type*} (f : J → M.toCoreArithmeticNs170.matrixLinearDef_1282) (h : Summable fun j => artinGaloisDef_56 (f j)) :
    ∃ g : M.toCoreArithmeticNs170.matrixLinearDef_1282, Tendsto (fun s : Finset J => artinGaloisDef_56 (∑ j ∈ s, f j - g)) atTop (𝓝 0) := by
  let _ : SeminormedAddCommGroup M.toCoreArithmeticNs170.matrixLinearDef_1282 := AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := artinGaloisDef_56, map_zero' := convex_measure_iff_lem_308.2 rfl, add_le' := convex_measure_le_lem_3422, neg' := convex_measure_le_lem_2446 }
  have : CompleteSpace M.toCoreArithmeticNs170.matrixLinearDef_1282 := Metric.complete_of_cauchySeq_tendsto fun u hu =>
    (tendsto_eq_lem_516 u fun ε hε => (Metric.cauchySeq_iff.1 hu ε hε).imp fun _ hN m hm n hn =>
      (dist_eq_norm (u m) (u n)).symm.trans_lt (hN m hm n hn)).imp fun _ hg =>
      tendsto_iff_norm_sub_tendsto_zero.2 hg
  obtain ⟨g, hg⟩ := Summable.of_norm (f := f) h
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.1 hg⟩
theorem convex_measure_eq_lem_2804 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) :
    ∃ φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170, ConvexMeasureNs748 φ ∧ ∀ ι [Fintype ι] A, φ.app ι A = A.matrixLinearDef_58 f.1 := by
  obtain ⟨φ, hφ⟩ := CoreArithmeticNs170.convex_measure_eq_lem_2804 f
  have hl : Function.LeftInverse f⁻¹.1.1 f.1.1 := fun w => congrArg (·.1 w) f.inv_mul
  exact ⟨φ, fun ι _ A => by rw [hφ]; exact ConvexMeasureNs2020.core_arithmetic_prop_of_inj_lem_16 hl.injective A, hφ⟩
theorem measurable_disjoint_iff_lem {Ω : Type*} [MeasurableSpace Ω] (C : ConvexMeasureNs992 Ω (M.Sub Unit)) :
    ∃ e : Set Ω → M.toCoreArithmeticNs170.matrixLinearDef_1282, e Set.univ = 1 ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F) ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → e (E ∪ F) = e E + e F) ∧
      (∀ E, MeasurableSet E → CoreArithmeticNs170.Sub.matrixLinearDef_58 (e E) ⊤ = C.cell E) ∧
      ∀ S, C.ConvexMeasureShiftNs2 S ↔ ∀ E, MeasurableSet E → CoreArithmeticNs170.Sub.matrixLinearDef_58 (e E) S ≤ S := by
  obtain ⟨e, he⟩ := ConvexMeasureNs2020.measurable_eq_lem_114 C
  exact ⟨e, ConvexMeasureNs2020.measurable_eq_lem_198 he, fun _ _ hE hF => ConvexMeasureNs2020.abs_eq_of_measurable_lem he hE hF,
    fun _ _ hE hF hd => ConvexMeasureNs2020.abs_eq_of_measurable_disjoint_lem he hE hF hd, fun E hE => (he E hE).2.1,
    ConvexMeasureNs2020.measurable_iff_lem_6 he⟩
theorem convex_measure_prop_lem_70 {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, FilteredRingGrading.ConvexMeasureShiftNs2 x x' U)
    {S : M.Sub ι} (hS : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) : FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι x) (convexMeasureDef_772 ι x') S :=
  ConvexMeasureNs2020.convex_measure_prop_lem_70 h h𝒰 hS
theorem convex_measure_iff_lem_214 (x : M.F) : convexMeasureDef_772 Unit x = x := ConvexMeasureNs2020.convex_measure_iff_lem_214 x
end ConvexMeasureNs826

end PlacedTensorLiouville
