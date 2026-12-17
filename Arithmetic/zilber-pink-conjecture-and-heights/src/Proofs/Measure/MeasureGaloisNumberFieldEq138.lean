module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.Measure.MeasureMatrixDetNeZero2
public import Proofs.Measure.MeasurePolyDet3
public import Proofs.Measure.MeasurePolyMatrix14
import Proofs.Measure.MeasureIntegralPolyEq3
import Proofs.Measure.MeasureIntegrableIntegralLe35

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem det_eq_of_matrix_ring_hom_lem_2 {K : Type} [Field K] (f : 𝓞 L →+* K) (t : Matrix (Fin 2) (Fin 2) (𝓞 L)) (h : t.det = 1) :
    (t.map f).det = 1 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_one]

theorem of_ring_hom_lem_89 {K : Type} [Field K] (f : 𝓞 L →+* K) {t t' : Matrix (Fin 2) (Fin 2) (𝓞 L)}
    (h : f (t 0 0 * t' 0 1 - t 0 1 * t' 0 0) ≠ 0) : (t.map f) 0 0 * (t'.map f) 0 1 ≠ (t.map f) 0 1 * (t'.map f) 0 0 := by
  intro e
  apply h
  simp only [Matrix.map_apply] at e
  rw [map_sub, map_mul, map_mul, e, sub_self]

def matrixDetDef_15 (w : AuxNs1686 L) {k : ℕ} (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) : aux_sym_10033.AuxStruct29 w.W.M k where
  g v := toF (aux_sym_9587 v)
  det v := by
    rw [det_eq_of_matrix_ring_hom_lem_2 _ _ (aux_sym_6395 v)]
    exact one_ne_zero
  aux_sym_6434 v v' hvv' := of_ring_hom_lem_89 _ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)).2 (hap hvv'))
  z := y
  R _ := R
  int := hy

theorem of_matrix_det_lem_11 (w : AuxNs1686 L) {k : ℕ} {aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, aux_sym_9587 v 0 0 * p.1 + aux_sym_9587 v 0 1 * p.2 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) : (matrixDetDef_15 w aux_sym_9587 aux_sym_6395 hap y R hy).aux_sym_10349 ((p.1 : L), (p.2 : L)) := by
  refine ⟨fun h0 => ?_, fun v => ?_⟩
  · have h1 : p.1 = 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.1 (congrArg Prod.fst h0)
    have h2 : p.2 = 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.1 (congrArg Prod.snd h0)
    rw [h1, h2] at hp
    exact not_isCoprime_zero_zero hp
  · show algebraMap (𝓞 L) L (aux_sym_9587 v 0 0) * (p.1 : L) + algebraMap (𝓞 L) L (aux_sym_9587 v 0 1) * (p.2 : L) ≠ 0
    have h := NumberField.RingOfIntegers.coe_ne_zero_iff.2 (hoff v)
    rwa [map_add, map_mul, map_mul] at h

theorem eq_of_matrix_det_lem_15 (w : AuxNs1686 L) {k : ℕ} {aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, aux_sym_9587 v 0 0 * p.1 + aux_sym_9587 v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint L}
    (hnd : ∀ v, ((aux_sym_9587 v 0 0 : 𝓞 L) : L) * (aux_sym_10033.aux_sym_283 (nd v)).1 + ((aux_sym_9587 v 0 1 : 𝓞 L) : L) * (aux_sym_10033.aux_sym_283 (nd v)).2 = 0)
    {N : Finset (OnePoint L)} (hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd) (z : OnePoint L → w.W.M.F) {R : ℕ}
    (hz : ∀ v, aux_sym_10033.AuxNs2652 (z (nd v)) R) {s : OnePoint L} (hs : (aux_sym_10033.aux_sym_283 s).1 * (p.2 : L) = (aux_sym_10033.aux_sym_283 s).2 * (p.1 : L)) :
    aux_sym_7634 N z R s = (matrixDetDef_15 w aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz).aux_sym_347 ((p.1 : L), (p.2 : L)) := by
  rw [aux_eq_lem_453 (matrixDetDef_15 w aux_sym_9587 aux_sym_6395 hap (fun v => z (nd v)) R hz) N z R nd hN
    (fun v => by
      show algebraMap (𝓞 L) L (aux_sym_9587 v 0 0) * (aux_sym_10033.aux_sym_283 (nd v)).1 + algebraMap (𝓞 L) L (aux_sym_9587 v 0 1) * (aux_sym_10033.aux_sym_283 (nd v)).2 = 0
      exact hnd v) (fun v => rfl) (fun v => le_rfl) s]
  exact aux_eq_lem_7153 _ (aux_ne_zero_lem_670 s) (of_matrix_det_lem_11 w aux_sym_6395 hap hp hoff _ R hz) hs

end aux_sym_9833.Field.AuxNs305
