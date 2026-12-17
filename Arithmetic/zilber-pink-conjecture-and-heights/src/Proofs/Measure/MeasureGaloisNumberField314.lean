module
public import Proofs.Measure.MeasureGaloisNumberField329
public import Proofs.Measure.MeasureGaloisNumberFieldLe332
public import Proofs.Metric.ZmodDistLog12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_finset_lem_266 (w : AuxNs1686 L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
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

theorem of_finset_lem_243 (w : AuxNs1686 L) {Δ : Type} {Z : aux_sym_1797 → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, aux_sym_1256.aux_sym_34 Z (u i)) : aux_sym_1256.aux_sym_34 Z (aux_sym_4518 s u) := by
  intro g hg
  rw [eq_of_finset_lem_52]
  unfold aux_sym_4518
  congr 1
  exact List.map_congr_left fun i hi => hu i (Finset.mem_toList.1 hi) g hg

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs3867
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem of_alg_hom_finset_lem_6 {c c₂ cF : ℕ} (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ)
    (hC : AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s) (U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps) (p : aux_sym_360 L) :
    letI := U.lv.h_step_30265
    algHomNnrealDef_11 w J X V U.lv.aux_sym_4990 s p ≤
      (w.aux_sym_195 p).b (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) ((w.aux_sym_195 p).aux_sym_344 (nnrealDef_101 w p X fun α => (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.h_step_30265
  have hu := aux_sym_3104.mp U.lv.fld_2415
  have hW := aux_iff_lem_1763.mp hu.1
  have h_step_55675 : ∀ γ, auxDef_10189 (U.lv.aux_sym_1614 γ) (fun o γ' => U.lv.aux_sym_1614 γ' o) := fun γ o o' h => congrFun h γ
  have hΛ : AuxNs3846 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) :=
    MeasureGaloisNs55.of_finset_lem_266 w _ fun γ _ => U.lv.Λ.aux_sym_3123 γ _ (hW.1 γ)
  have h_step_54117 : aux_sym_1256.aux_sym_34 (fun o γ' => U.lv.aux_sym_1614 γ' o) (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) :=
    MeasureGaloisNs55.of_finset_lem_243 w _ fun γ _ => (U.lv.Λ.fix γ _ (hW.1 γ)).mono (h_step_55675 γ)
  have hE : ∀ α, auxDef_10189 (fun o => p.1.ι (w.algHomDef_175 1 (X α) o)) (fun o γ' => U.lv.aux_sym_1614 γ' o) := by
    intro α o o' h
    have h1 : X α o = X α o' := by
      have h2 : U.lv.aux_sym_1614 (Sum.inl α) o = U.lv.aux_sym_1614 (Sum.inl α) o' := congrFun h (Sum.inl α)
      rwa [U.lv.fld_1334] at h2
    simp only [AuxNs1686.algHomDef_175, h1]
  have h_step_53596 : AuxNs2970 (fun α o => p.1.ι (w.algHomDef_175 1 (X α) o)) := by
    refine aux_sym_9833.AuxNs2970.aux_lem_11121 (aux_iff_lem_1763.mp hC.aux_sym_4795).2 fun α o o' h => ?_
    have h1 : X α o = X α o' := congrArg Prod.fst h
    simp only [AuxNs1686.algHomDef_175, h1]
  have key := AuxNs1686.log_card_le_of_nnreal_lem_4 w p hu.1.1 hu.2.1 hu.2.2.symm hΛ h_step_54117 hE h_step_53596 (fun α => (s α p).toNNReal)
  have hs : ∀ α, ((s α p).toNNReal : ℝ) = s α p := fun α => Real.coe_toNNReal _ (hC.weights α p).1
  simp only [hs] at key
  unfold algHomNnrealDef_11 nnrealDef_101
  rw [← U.lv.aux_sym_10726]
  exact key

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs3867
