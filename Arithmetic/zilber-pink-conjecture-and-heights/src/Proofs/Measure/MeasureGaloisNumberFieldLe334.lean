module
public import Proofs.Measure.MeasureGaloisNumberField289
public import Proofs.Galois.GaloisNumberFieldDist18
public import Proofs.Metric.DistLogNnreal11
import Proofs.Metric.DistNnrealLe17
import Proofs.Measure.MeasureIntegralGalois19
import Proofs.Measure.MeasureGaloisNumberField325
import Proofs.Galois.GaloisNumberFieldDistEqZero5
import Proofs.Galois.GaloisNumberFieldDistEqZero6
import Proofs.Galois.GaloisNumberFieldDist27
import Proofs.Galois.GaloisNumberFieldDistEq16
import Proofs.Metric.ZmodDistLog12
import Proofs.Measure.MeasureFilterDist22
import Proofs.Measure.MeasureFilterDistExists3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs4267
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem log_card_le_of_nnreal_lem_5 (p : aux_sym_360 L) {Γ₁ : Type} {W₁ : aux_sym_1797 → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ]
    [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, aux_sym_1797 → Θ α} (hV : AuxNs2909 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : AuxNs3846 Λ) (h_step_54117 : aux_sym_1256.aux_sym_34 W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, aux_sym_1797 → Γ α} (hE : ∀ α, auxDef_10189 (E α) W₁) (h_step_53596 : AuxNs2970 E) (s : κ → ℝ≥0) :
    (w.aux_sym_195 p).b (Λ ⊞₂ aux_sym_9505 w.W fun o α => V α o)
        ((w.aux_sym_195 p).aux_sym_344 (aux_sym_9833.aux_sym_4646 w.W (fun α => aux_sym_352 (E α) (V α)) s)) ≤
      (w.aux_sym_195 p).b Λ ((w.aux_sym_195 p).aux_sym_344 (aux_sym_9833.aux_sym_4646 w.W (fun α => aux_sym_352 (E α) (V α)) s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  classical
  haveI : w.W.IsDense := Ext.aux_lem_6289 w.toAuxStruct6.toExt
  set z := aux_sym_9833.aux_sym_4646 w.W (fun α => aux_sym_352 (E α) (V α)) s with hz
  obtain ⟨B, h_step_36524, h_step_43842⟩ := AuxNs2909.aux_lem_17258 hV hVW
  have htop : B.top w.W = aux_sym_9505 w.W (fun o α => V α o) := aux_sym_788.Is.top (W := w.W) h_step_36524
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (B.top w.W) (B.aux_sym_191 w.W) := AuxNs6869.aux_lem_32829 w.toAuxStruct6 B
  have hsum' : B.aux_sym_191 w.W ⊞₂ B.top w.W = 0 := by rw [aux_sym_7494]; exact h_step_19063
  have h_step_8461 : AuxNs6591 w.toAuxStruct6 (B.top w.W) := htop ▸ aux_lem_23461 h_step_36524.aux_decl_367
  have h_step_5044 : AuxNs6591 w.toAuxStruct6 (B.aux_sym_191 w.W) := aux_lem_8548 B
  have h_step_473 : (B.top w.W).aux_sym_181 = 0 := h_step_8461.aux_sym_8397
  have h_step_17697 : (B.aux_sym_191 w.W).aux_sym_181 = 0 := h_step_5044.aux_sym_8397
  have h_step_25913 := AuxNs6869.aux_lem_24048 w.toAuxStruct6 B hΛ (aux_sym_34.aux_sym_90 (W := w.W) h_step_54117 h_step_43842)
  have hx0 : (Λ ⊞₂ B.top w.W).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, hΛ.aux_sym_181, h_step_473, add_zero]
  have hxk : aux_sym_6440.AuxNs5301 (B.top w.W) (B.aux_sym_191 w.W) (Λ ⊞₂ B.top w.W) :=
    AuxNs6869.aux_lem_11938 w.toAuxStruct6 B h_step_25913.1 (aux_sym_6440.aux_sym_9799.aux_sym_5519 h_step_19063)
  have hip : aux_sym_6129 (Λ ⊞₂ B.top w.W) (B.aux_sym_191 w.W) + aux_sym_6129 (Λ ⊞₂ B.top w.W) (B.top w.W) = 0 := by
    have := (aux_sym_6440.aux_sym_9799.aux_sym_6701 h_step_19063 _).1 hxk; linarith
  have aux_sym_8713 := aux_lem_17363 (w.aux_sym_195 p) (x := Λ ⊞₂ B.top w.W) hx0 h_step_17697 h_step_473 hsum'
    (h_step_5044.dist_eq_of_nnreal_lem_6 (aux_lem_15449 _) p h_step_8461) hip (GaloisNumberFieldNs74.aux_eq_zero_lem_582 (w.aux_sym_195 p) z)
  rw [aux_sym_6440.aux_sym_9799.aux_eq_lem_8972 h_step_19063 h_step_25913.1] at aux_sym_8713
  have h_step_16804 : ∀ α, Loc (E α) := fun α => hW₁.aux_decl_1006 (hE α)
  have h_step_55675 : ∀ α, auxDef_10189 (V α) (fun o α => V α o) := fun α o o' h => congrFun h α
  have h_step_30044 : ∀ α, Loc (V α) := fun α => hV.1.aux_decl_1006 (h_step_55675 α)
  have h_step_18726 : z.aux_sym_181 = 0 := by
    rw [hz, aux_sym_9833.aux_sym_4646, of_finset_lem_230]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [aux_sym_6440.aux_sym_1080, (aux_lem_23461 (h := w.toAuxStruct6) ((h_step_16804 α).aux_sym_352 (h_step_30044 α))).aux_sym_8397, mul_zero]
  have hb := MeasureGaloisNs222.aux_le_lem_1175 w.toAuxStruct6 p (B.aux_sym_191 w.W) z
  rw [aux_eq_lem_12444 h_step_17697, aux_eq_lem_12444 h_step_18726] at hb
  have h_step_16059 : ∀ α, -Real.log (Fintype.card (Θ α)) ≤ aux_sym_6129 (B.aux_sym_191 w.W) (aux_sym_9505 w.W (aux_sym_352 (E α) (V α))) := by
    intro α
    have hind : Indep (E α) (V α) := hVW.symm.mono (hE α) (h_step_55675 α)
    rw [(aux_sym_9780 (W := w.W) hind).1]
    have h1 := aux_lem_27896 (B.aux_sym_191 w.W) (aux_sym_9505 w.W (E α)) (aux_sym_9505 w.W (V α))
    have h_step_50586 : aux_sym_6129 (B.aux_sym_191 w.W) (aux_sym_9505 w.W (E α)) = 0 :=
      (AuxNs6869.aux_lem_24048 w.toAuxStruct6 B (aux_lem_23461 (h_step_16804 α)).aux_sym_3123
        (aux_sym_34.aux_sym_90 (W := w.W) ((aux_sym_9660 (W := w.W) (h_step_16804 α)).mono (hE α)) h_step_43842)).2.2
    have h_step_43665 := AuxNs6869.aux_lem_13546 w.toAuxStruct6 B (AuxNs2796.aux_lem_19688 (W := w.W) h_step_36524 ((aux_sym_9660 (W := w.W) (h_step_30044 α)).mono (h_step_55675 α)))
    have hVs := (aux_sym_6440.aux_sym_9799.aux_sym_6701 h_step_19063 _).1 h_step_43665
    have h_step_28709 : aux_sym_6129 (aux_sym_9505 w.W (V α)) (B.top w.W) = H (V α) := by
      rw [aux_sym_876, htop]; exact aux_eq_lem_981 hV.1 (h_step_55675 α)
    have hH := aux_sym_9833.log_card_le_lem_38 (h_step_30044 α)
    rw [aux_sym_876 (B.aux_sym_191 w.W) (aux_sym_9505 w.W (V α))] at h1
    linarith
  have aux_sym_8976 : -(∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α))) ≤ aux_sym_6129 (B.aux_sym_191 w.W) z := by
    refine le_trans ?_ (aux_sym_1256.sum_lem_175 (B.aux_sym_191 w.W) Finset.univ _)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [eq_of_nnreal_lem_359]
    have := mul_le_mul_of_nonneg_left (h_step_16059 α) (NNReal.coe_nonneg (s α))
    linarith
  rw [← htop]
  linarith

end aux_sym_9833.Field.AuxNs305.AuxNs4267
