module
public import Proofs.Measure.MeasureGaloisNumberFieldLe341
public import Proofs.Measure.MeasureGaloisNumberField329
public import Proofs.Measure.MeasureGaloisNumberFieldLe332
import Proofs.ZMod.ZmodFinsetCard35
import Proofs.Measure.MeasurePrimeFilterLe15

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.MeasureGaloisNs63
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_finset_lem_129 (w : AuxNs1686 L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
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

theorem of_finset_lem_25 (w : AuxNs1686 L) {Δ : Type} {Z : aux_sym_1797 → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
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

open Classical in
theorem of_alg_hom_finset_lem_12 {w : AuxNs1686 L} {c c₂ cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {σ : L ≃ₐ[ℚ] L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {iA aux_sym_6470 : κ → ℕ} {S : κ → AuxNs38 g} {q : κ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831)}
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
    {X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)} {V : ∀ α, aux_sym_1797 → Θ α} {Ps : Finset (aux_sym_360 L)} {s : κ → aux_sym_360 L → ℝ}
    (hyp : AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s) (U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps)
    (p : aux_sym_360 L) (hp : p ∈ Ps) :
    letI := U.lv.h_step_30265
    algHomNnrealDef_11 w J X V U.lv.aux_sym_4990 s p ≤
      (w.aux_sym_195 p).b (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614)
          ((w.aux_sym_195 p).aux_sym_344 (nnrealDef_101 w p (fun α => U.lv.aux_sym_1614 (finsetDef_309 ⟨p, hp⟩ 0 α)) fun α => (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.h_step_30265
  set W₁ : aux_sym_1797 → ∀ γ, aux_sym_8728 w.D (finsetDef_61 (Ps := Ps) g sc.T sc.n q γ) := fun o γ => U.lv.aux_sym_1614 γ o with h_step_55327
  have h_step_16059 := (aux_sym_3104 (E := W₁) (E' := fun o α => V α o)).mp U.lv.fld_2415
  obtain ⟨h_step_28794, h_step_22935, hVW⟩ := h_step_16059
  have h_step_9377 := (aux_iff_lem_1763 (E := U.lv.aux_sym_1614)).mp h_step_28794
  have h_step_55675 : ∀ γ, auxDef_10189 (U.lv.aux_sym_1614 γ) W₁ := fun γ o o' h => congrFun h γ
  have hΛ : AuxNs3846 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) :=
    of_finset_lem_129 w _ fun γ _ => U.lv.Λ.aux_sym_3123 γ (U.lv.aux_sym_1614 γ) (h_step_9377.1 γ)
  have h_step_54117 : aux_sym_1256.aux_sym_34 W₁ (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) :=
    of_finset_lem_25 w _ fun γ _ => aux_sym_34.mono (U.lv.Λ.fix γ (U.lv.aux_sym_1614 γ) (h_step_9377.1 γ)) (h_step_55675 γ)
  set E : ∀ _ : κ, aux_sym_1797 → aux_sym_7243 p.1.P := fun α o => p.1.ι (w.algHomDef_175 1 (X α) o) with h_step_41183
  have hE : ∀ α, auxDef_10189 (E α) W₁ := by
    intro α o o' h
    have h1 := congrFun h (Sum.inl α)
    simp only [h_step_55327, U.lv.fld_1334] at h1
    simp only [h_step_41183, AuxNs1686.algHomDef_175, h1]
  have h_step_5023 := ((aux_iff_lem_1763 (E := fun α o => (X α o, V α o))).mp hyp.aux_sym_4795).2
  have h_step_53596 : AuxNs2970 E := aux_lem_30452 h_step_5023 (fun α aux_sym_1878 => p.1.ι (aux_sym_1850 (w.aux_decl_33 1) aux_sym_1878.1))
  have key := w.log_card_le_of_nnreal_lem_4 p h_step_28794.1 h_step_22935 hVW.symm hΛ h_step_54117 hE h_step_53596 (fun α => (s α p).toNNReal)
  have h_step_14397 : nnrealDef_101 w p (fun α => U.lv.aux_sym_1614 (finsetDef_309 ⟨p, hp⟩ 0 α)) (fun α => (s α p).toNNReal) =
      aux_sym_9833.aux_sym_4646 w.W E (fun α => (s α p).toNNReal) := by
    have aux_sym_5944 : (fun α o => p.1.ι (w.algHomDef_175 1 (U.lv.aux_sym_1614 (finsetDef_309 (n := sc.n) ⟨p, hp⟩ 0 α)) o)) = E := by
      funext α o
      exact congrArg (fun Y : aux_sym_1797 → aux_sym_8728 w.D (finsetDef_61 (Ps := Ps) g sc.T sc.n q (Sum.inl α)) =>
        p.1.ι (w.algHomDef_175 1 Y o)) (U.lv.fld_1334 α)
    unfold nnrealDef_101
    exact congrArg (fun Z => aux_sym_9833.aux_sym_4646 w.W Z (fun α => (s α p).toNNReal)) aux_sym_5944
  have hsum : ∑ α, ((s α p).toNNReal : ℝ) * Real.log (Fintype.card (Θ α)) =
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hyp.weights α p).1]
  rw [h_step_14397, ← hsum]
  unfold algHomNnrealDef_11
  rw [← U.lv.aux_sym_10726]
  exact key

end aux_sym_9833.Field.AuxNs305.MeasureGaloisNs63
