module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureExistsPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace ArtinGaloisNs2380
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def CoreArithmeticStruct494 {M : Type*} [CoreArithmeticExtendNs4 M] (x : FilteredRingGrading M) (A : ℝ) : Prop :=
  (∀ a ≤ 0, x.step a = ⊤) ∧ ∀ a, A < a → x.step a = ⊥

theorem artin_galois_eq_lem_9610 {M : Type*} [CoreArithmeticExtendNs4 M] : CoreArithmeticStruct494 (0 : FilteredRingGrading M) 0 := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, if_pos ha]
  · rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, if_neg (not_le.mpr ha)]

theorem artin_galois_prop_lem_2516 {M : Type*} [CoreArithmeticExtendNs4 M] (c : ℝ≥0) (T : M) :
    CoreArithmeticStruct494 (c • FilteredRingGrading.propIndicator T) (c : ℝ) := by
  by_cases hc : c = 0
  · subst hc
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    simpa using (artin_galois_eq_lem_9610 : CoreArithmeticStruct494 (0 : FilteredRingGrading M) 0)
  · have hpos : (0 : ℝ) < c := lt_of_le_of_ne c.2 (fun h => hc (NNReal.coe_eq_zero.mp h.symm))
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [FilteredRingGrading.convex_measure_eq_lem_7182 hc]
      exact FilteredRingGrading.convex_measure_le_lem_3596 T (div_nonpos_of_nonpos_of_nonneg ha hpos.le)
    · rw [FilteredRingGrading.convex_measure_eq_lem_7182 hc]
      exact FilteredRingGrading.convex_measure_eq_lem_5914 T ((one_lt_div hpos).mpr ha)

theorem artin_galois_prop_lem_432 {M : Type*} [CoreArithmeticExtendNs4 M] {x y : FilteredRingGrading M} {A B : ℝ} (hx : CoreArithmeticStruct494 x A)
    (hy : CoreArithmeticStruct494 y B) : CoreArithmeticStruct494 (x ⊞₂ y) (A + B) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rw [FilteredRingGrading.convex_measure_prop_lem_1492]
    refine le_antisymm le_top (le_iInf₂ fun c' hc' => ?_)
    have prop_fld_290 : c' < c := hc'
    refine le_trans ?_ (le_iSup (fun a => x.step a ⊓ y.step (c' - a)) (c' / 2))
    rw [hx.1 _ (by linarith), hy.1 _ (by linarith), inf_top_eq]
  · rw [FilteredRingGrading.convex_measure_prop_lem_1492]
    refine le_antisymm ?_ bot_le
    have hm : (A + B + c) / 2 ∈ Set.Iio c := by
      show (A + B + c) / 2 < c
      linarith
    refine le_trans (iInf₂_le ((A + B + c) / 2) hm) (iSup_le fun a => ?_)
    by_cases ha : A < a
    · rw [hx.2 a ha, bot_inf_eq]
    · rw [hy.2 _ (by linarith), inf_bot_eq]

theorem artin_galois_prop_lem_2288 {M : Type*} [CoreArithmeticExtendNs4 M] {ι : Type} (u : ι → FilteredRingGrading M) (r : ι → ℝ)
    (hu : ∀ j, CoreArithmeticStruct494 (u j) (r j)) (l : List ι) :
    CoreArithmeticStruct494 ((l.map u).foldr (· ⊞₂ ·) 0) (l.map r).sum := by
  induction l with
  | nil => simpa using (artin_galois_eq_lem_9610 : CoreArithmeticStruct494 (0 : FilteredRingGrading M) 0)
  | cons j l ih =>
    simpa only [List.map_cons, List.foldr_cons, List.sum_cons] using artin_galois_prop_lem_432 (hu j) ih

theorem sum_le_lem_744 {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (c : Fin k → ℝ≥0) :
    (∀ a ≤ 0, (core_arithmetic_prop_lem_1546 Finset.univ fun j => c j • FilteredRingGrading.propIndicator (T j)).step a = ⊤) ∧
      ∀ a, ∑ j, (c j : ℝ) < a → (core_arithmetic_prop_lem_1546 Finset.univ fun j => c j • FilteredRingGrading.propIndicator (T j)).step a = ⊥ := by
  have key := artin_galois_prop_lem_2288 (fun j => c j • FilteredRingGrading.propIndicator (T j)) (fun j => (c j : ℝ))
    (fun j => artin_galois_prop_lem_2516 (c j) (T j)) (Finset.univ : Finset (Fin k)).toList
  rw [Finset.sum_map_toList] at key
  exact key

end ArtinGaloisNs2380

end AnalyticZeroFree.Field
