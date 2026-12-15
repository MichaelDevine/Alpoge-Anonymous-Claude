module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem det_eq_of_matrix_lem_76 {K : Type} [Field K] (f : 𝓞 L →+* K) (t : Matrix (Fin 2) (Fin 2) (𝓞 L)) (h : t.det = 1) :
    (t.map f).det = 1 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_one]

theorem artin_galois_prop_lem_1294 {K : Type} [Field K] (f : 𝓞 L →+* K) {t t' : Matrix (Fin 2) (Fin 2) (𝓞 L)}
    (h : f (t 0 0 * t' 0 1 - t 0 1 * t' 0 0) ≠ 0) : (t.map f) 0 0 * (t'.map f) 0 1 ≠ (t.map f) 0 1 * (t'.map f) 0 0 := by
  intro e
  apply h
  simp only [Matrix.map_apply] at e
  rw [map_sub, map_mul, map_mul, e, sub_self]

def matrixDetDef_40 (w : CombinatoricsGraphNs232 L) {k : ℕ} (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) : ConvexMeasureNs2026.Data2 w.W.M k where
  g v := toF (submoduleZmodDef_2 v)
  det v := by
    rw [det_eq_of_matrix_lem_76 _ _ (diff_det_eq_of_matrix_lem_6 v)]
    exact one_ne_zero
  IsMatrixLePred24 v v' hvv' := artin_galois_prop_lem_1294 _ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)).2 (hap hvv'))
  z := y
  R _ := R
  int := hy

theorem convex_measure_prop_of_matrix_det_lem_2 (w : CombinatoricsGraphNs232 L) {k : ℕ} {submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, submoduleZmodDef_2 v 0 0 * p.1 + submoduleZmodDef_2 v 0 1 * p.2 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) : (matrixDetDef_40 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hy).MatrixLinearNs2764 ((p.1 : L), (p.2 : L)) := by
  refine ⟨fun h0 => ?_, fun v => ?_⟩
  · have h1 : p.1 = 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.1 (congrArg Prod.fst h0)
    have h2 : p.2 = 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.1 (congrArg Prod.snd h0)
    rw [h1, h2] at hp
    exact not_isCoprime_zero_zero hp
  · show algebraMap (𝓞 L) L (submoduleZmodDef_2 v 0 0) * (p.1 : L) + algebraMap (𝓞 L) L (submoduleZmodDef_2 v 0 1) * (p.2 : L) ≠ 0
    have h := NumberField.RingOfIntegers.coe_ne_zero_iff.2 (hoff v)
    rwa [map_add, map_mul, map_mul] at h

theorem convex_measure_prop_of_matrix_det_lem (w : CombinatoricsGraphNs232 L) {k : ℕ} {submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, submoduleZmodDef_2 v 0 0 * p.1 + submoduleZmodDef_2 v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint L}
    (hnd : ∀ v, ((submoduleZmodDef_2 v 0 0 : 𝓞 L) : L) * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)).1 + ((submoduleZmodDef_2 v 0 1 : 𝓞 L) : L) * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)).2 = 0)
    {N : Finset (OnePoint L)} (hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd) (z : OnePoint L → w.W.M.F) {R : ℕ}
    (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z (nd v)) R) {s : OnePoint L} (hs : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).1 * (p.2 : L) = (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s).2 * (p.1 : L)) :
    cardDef_78 N z R s = (matrixDetDef_40 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz).convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L)) := by
  rw [convex_measure_eq_lem_220 (matrixDetDef_40 w submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z (nd v)) R hz) N z R nd hN
    (fun v => by
      show algebraMap (𝓞 L) L (submoduleZmodDef_2 v 0 0) * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)).1 + algebraMap (𝓞 L) L (submoduleZmodDef_2 v 0 1) * (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)).2 = 0
      exact hnd v) (fun v => rfl) (fun v => le_rfl) s]
  exact convex_measure_eq_lem_3272 _ (coprime_abs_ne_zero_lem_2 s) (convex_measure_prop_of_matrix_det_lem_2 w diff_det_eq_of_matrix_lem_6 hap hp hoff _ R hz) hs

end AnalyticZeroFree.Field.Quantitative
