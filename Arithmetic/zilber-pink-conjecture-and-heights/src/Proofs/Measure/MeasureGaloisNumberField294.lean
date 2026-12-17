module
public import Proofs.Measure.MeasureGaloisNumberField360
public import Proofs.Measure.MeasureGaloisNumberField289
public import Proofs.Measure.MeasureGaloisNumberFieldEq137
import Proofs.Galois.GaloisNumberFieldDistEqZero6
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureFilterDist22
import Proofs.Measure.MeasurePrimeFilterLe15

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1103
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_13750 (w : AuxNs1686 L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, AuxNs3846 (u i)) : AuxNs3846 (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  have key : ∀ l : List σ, (∀ i ∈ l, AuxNs3846 (u i)) → AuxNs3846 ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.aux_lem_6289
      exact aux_sym_4249.aux_sym_1256.aux_sym_4366.aux_sym_610
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.aux_lem_1820 w.toAuxStruct6.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem aux_lem_6628 (w : AuxNs1686 L) {Δ : Type} {Z : aux_sym_1797 → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, aux_sym_1256.aux_sym_34 Z (u i)) : aux_sym_1256.aux_sym_34 Z (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  have key : ∀ l : List σ, (∀ i ∈ l, aux_sym_1256.aux_sym_34 Z (u i)) →
      aux_sym_1256.aux_sym_34 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact aux_sym_9332 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact AuxNs1721.aux_sym_459 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem alg_hom_le_lem_39 (hH : expNnrealDef_4 L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.aux_sym_7570 N), (∀ α, K.AuxNs421 (N α)) →
    ∀ (aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) {Δ : Type} [Fintype Δ] (X : aux_sym_1797 → Δ), AuxNs2909 X →
      AuxNs2909 (fun o => fun α : {α // α ≠ α₀} => aux_sym_899 α o) →
      Indep (fun o => fun α : {α // α ≠ α₀} => aux_sym_899 α o) X →
    ∀ L₀ : aux_sym_1797 → aux_sym_8728 w.D (N α₀), AuxNs2909 L₀ → Indep L₀ (fun o => (X o, fun α : {α // α ≠ α₀} => aux_sym_899 α o)) →
      aux_sym_6129 (w.auxDef_6224 p (K.U.aux_sym_10815 N hN (Function.update aux_sym_899 α₀ L₀))) (aux_sym_9505 (w.A.res p.1.P) X) ≤ 0 := by
  refine ⟨0, fun c _ cF w sc g aux_sym_5427 σ p κ _ _ K α₀ N _ hN _ aux_sym_899 Δ _ X h_step_36681 h_step_12431 h_step_21165 L₀ h_step_38338 h_step_20687 => ?_⟩
  classical
  haveI : w.W.IsDense := Ext.aux_lem_6289 w.toAuxStruct6.toExt
  set aux_sym_395 : aux_sym_1797 → ∀ α : {α // α ≠ α₀}, aux_sym_8728 w.D (N α) := fun o α => aux_sym_899 α o with h_step_4133
  set h_step_23394 := Function.update aux_sym_899 α₀ L₀ with h_step_50924
  set T : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (N α) := fun o α => h_step_23394 α o with hT
  have h1 : Indep L₀ (aux_sym_352 X aux_sym_395) := h_step_20687
  have h2 : Indep X (aux_sym_352 L₀ aux_sym_395) := (Indep.aux_lem_58 h1 h_step_21165.symm).2
  have h_step_48527 : auxDef_10189 T (aux_sym_352 L₀ aux_sym_395) := by
    intro o o' h
    simp only [aux_sym_352, Prod.mk.injEq] at h
    funext α
    rcases eq_or_ne α α₀ with rfl | hα
    · simp only [hT, h_step_50924, Function.update_self, h.1]
    · simp only [hT, h_step_50924, Function.update_of_ne hα]
      exact congrFun h.2 ⟨α, hα⟩
  have h_step_1663 : Indep X T := h2.mono (fun _ _ h => h) h_step_48527
  obtain ⟨B, hBX, h_step_43842⟩ := AuxNs2909.aux_lem_17258 h_step_36681 h_step_1663
  have hunif : ∀ α, AuxNs2909 (h_step_23394 α) := by
    intro α
    rcases eq_or_ne α α₀ with rfl | hα
    · simpa [h_step_50924] using h_step_38338
    · rw [h_step_50924, Function.update_of_ne hα]
      exact ((aux_iff_lem_1763 (E := fun α : {α // α ≠ α₀} => aux_sym_899 α.1)).mp h_step_12431).1 ⟨α, hα⟩
  set y := K.U.aux_sym_10815 N hN h_step_23394 with hy
  have h_step_18367 : AuxNs3846 y := by
    rw [hy]; unfold aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs4423.aux_sym_10815
    exact aux_lem_13750 w _ fun α _ => (K.U.aux_sym_3394 α (N α) _ _).aux_sym_3123 (h_step_23394 α) (hunif α)
  have aux_sym_8175 : aux_sym_1256.aux_sym_34 T y := by
    rw [hy]; unfold aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs4423.aux_sym_10815
    exact aux_lem_6628 w _ fun α _ =>
      ((K.U.aux_sym_3394 α (N α) _ _).fix (h_step_23394 α) (hunif α)).mono (fun o o' h => congrFun h α)
  have htop : B.top w.W = aux_sym_9505 w.W X := aux_sym_788.Is.top (W := w.W) hBX
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (B.top w.W) (B.aux_sym_191 w.W) := aux_lem_32829 w.toAuxStruct6 B
  have h_step_8461 : AuxNs6591 w.toAuxStruct6 (B.top w.W) := htop ▸ aux_lem_23461 hBX.aux_decl_367
  have h_step_5044 : AuxNs6591 w.toAuxStruct6 (B.aux_sym_191 w.W) := aux_lem_8548 B
  have hk := aux_lem_24048 w.toAuxStruct6 B h_step_18367 (aux_sym_34.aux_sym_90 (W := w.W) aux_sym_8175 h_step_43842)
  have hr : aux_sym_6440.aux_sym_9799 (w.toAuxStruct6.auxDef_6224 p (B.top w.W)) (w.toAuxStruct6.auxDef_6224 p (B.aux_sym_191 w.W)) := by
    simpa only [one_smul] using of_nnreal_lem_53 w.toAuxStruct6 p B 1
  have hrk := aux_eq_lem_16120 w.toAuxStruct6 p h_step_8461 h_step_5044 h_step_19063 h_step_19063 hk.1 hr
  have h_step_23599 : w.auxDef_6224 p (B.top w.W) = aux_sym_9505 (w.A.res p.1.P) X := by
    rw [htop]; exact aux_eq_lem_6944 w.toAuxStruct6 p h_step_36681.1
  rw [← h_step_23599]
  have := hrk.2.1
  rw [aux_sym_876 y, hk.2.1] at this
  exact this.le

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1103
