module
public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureNnrealFinset6
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasurableMeasureFinsetLe2
import Proofs.Measure.MeasurableMeasureEnnreal3
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Metric.DistNnrealFinset16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs207.MeasureDistNs16

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Δ α)]

theorem sqrt_sum_lem_2 {act : ∀ α, Γ α → Δ α → Γ α} {F : ∀ α, AuxStruct302 w (Γ α)} {G : ∀ α, AuxStruct302 w (Δ α)} {δ : σ → ℝ}
    (h : ∀ α, Le (act α) (F α) (G α) (δ α)) :
    Le (fun a d α => act α (a α) (d α)) (AuxStruct302.aux_decl_151 F) (AuxStruct302.aux_decl_151 G) (Real.sqrt (∑ α, δ α ^ 2)) := by
  refine ⟨fun d => ?_, fun A X h_step_34477 => ?_⟩
  · have hb : ∀ α, Function.Bijective fun a => act α a (d α) := fun α => (h α).1 (d α)
    refine ⟨fun a a' he => funext fun α => (hb α).1 (congrFun he α), fun c => ?_⟩
    choose a ha using fun α => (hb α).2 (c α)
    exact ⟨a, funext ha⟩
  ·
    set Z : ∀ α, aux_sym_1797 → Γ α × Δ α := fun α o => (A o α, X o α) with h_step_28647
    let e : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ ∀ α, Γ α × Δ α :=
      { toFun := fun p α => (p.1 α, p.2 α)
        invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h_step_18853 : AuxNs2909 fun o α => Z α o :=
      AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 e) _ h_step_34477
    obtain ⟨aux_sym_5944, h_step_23585⟩ := aux_iff_lem_1763.1 h_step_18853
    have hA : ∀ α, AuxNs2909 fun o => A o α := fun α =>
      AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_22755 (Γ := Γ α) (Φ := Δ α)) _ (aux_sym_5944 α)
    have hX : ∀ α, AuxNs2909 fun o => X o α := fun α =>
      AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_22134 (Φ := Γ α) (Γ := Δ α)) _ (aux_sym_5944 α)
    have hM : ∀ α, AuxNs2909 fun o => act α (A o α) (X o α) := by
      intro α
      have hg : Function.Bijective fun p : Γ α × Δ α => (act α p.1 p.2, p.2) := by
        constructor
        · rintro ⟨a, b⟩ ⟨a', b'⟩ he
          simp only [Prod.mk.injEq] at he
          obtain ⟨h1, rfl⟩ := he
          simp only [Prod.mk.injEq, and_true]
          exact ((h α).1 b).1 h1
        · rintro ⟨c, b⟩
          obtain ⟨a, ha⟩ := ((h α).1 b).2 c
          exact ⟨(a, b), by simp only at ha ⊢; rw [ha]⟩
      have hp : AuxNs2909 fun o => (act α (A o α) (X o α), X o α) :=
        AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 (Equiv.ofBijective _ hg)) _ (aux_sym_5944 α)
      exact AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_22755 (Γ := Γ α) (Φ := Δ α)) _ hp
    have h_step_14404 : ∀ α, auxDef_10189 (fun o => A o α) (Z α) := fun α ω ω' he => congrArg Prod.fst he
    have h_step_40568 : ∀ α, auxDef_10189 (fun o => X o α) (Z α) := fun α ω ω' he => congrArg Prod.snd he
    have h_step_28675 : ∀ α, auxDef_10189 (fun o => act α (A o α) (X o α)) (Z α) := fun α ω ω' he => by
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      simp only [h_step_28647] at h1 h2
      simp only [h1, h2]
    have hu : ∀ α, (F α).Y (fun o => A o α) ∈ auxDef_11741 w.A (Z α) := fun α =>
      ⟨aux_sym_7357.aux_sym_7504.aux_lem_28815 (h_step_14404 α) ((F α).fix _ (hA α)), (F α).mean _ (hA α)⟩
    have aux_sym_6589 : ∀ α, (G α).Y (fun o => X o α) ∈ auxDef_11741 w.A (Z α) := fun α =>
      ⟨aux_sym_7357.aux_sym_7504.aux_lem_28815 (h_step_40568 α) ((G α).fix _ (hX α)), (G α).mean _ (hX α)⟩
    have hu' : ∀ α, (F α).Y (fun o => act α (A o α) (X o α)) ∈ auxDef_11741 w.A (Z α) := fun α =>
      ⟨aux_sym_7357.aux_sym_7504.aux_lem_28815 (h_step_28675 α) ((F α).fix _ (hM α)), (F α).mean _ (hM α)⟩
    have hN : ∀ α, ∀ y ∈ auxDef_11741 w.A (Z α), AuxNs3846 y ∧ aux_sym_34 (Z α) y := fun α y hy =>
      ⟨aux_lem_17726 hy.2, hy.1⟩
    have hI : Indep (fun ω α => Z α ω) (fun _ : aux_sym_1797 => ()) := AuxNs325.aux_lem_29309 (Loc.aux_decl_151 h_step_23585.1)
    have hC : ∀ α, AuxNs5943 (auxDef_11741 w.A (Z α)) := fun α => aux_lem_16178 w.A (Z α)
    have hr1 := (dist_finset_eq_lem_9 (W := w.A.toAuxStruct53) h_step_23585 hI hC hN hu aux_sym_6589 (aux_sym_7357.aux_sym_7504.aux_sym_10174 (w := w) _)
      (aux_sym_7357.aux_sym_7504.aux_sym_10174 (w := w) _)).2.2.2
    have aux_sym_4352 := (dist_finset_eq_lem_9 (W := w.A.toAuxStruct53) h_step_23585 hI hC hN hu' aux_sym_6589 (aux_sym_7357.aux_sym_7504.aux_sym_10174 (w := w) _)
      (aux_sym_7357.aux_sym_7504.aux_sym_10174 (w := w) _)).2.2.2
    have hd := (dist_finset_eq_lem_9 (W := w.A.toAuxStruct53) h_step_23585 hI hC hN
      (x := fun α => (F α).Y (fun o => A o α) ⊞₂ (G α).Y (fun o => X o α))
      (x' := fun α => (F α).Y (fun o => act α (A o α) (X o α)) ⊞₂ (G α).Y (fun o => X o α))
      (fun α => (hC α).box _ (hu α) _ (aux_sym_6589 α)) (fun α => (hC α).box _ (hu' α) _ (aux_sym_6589 α))
      (aux_sym_7357.aux_sym_7504.aux_sym_10174 (w := w) _) (aux_sym_7357.aux_sym_7504.aux_sym_10174 (w := w) _)).2.1
    simp only [aux_sym_4274, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hd
    show dist ((aux_sym_4518 Finset.univ fun α => (F α).Y fun o => A o α) ⊞₂
        (aux_sym_4518 Finset.univ fun α => (G α).Y fun o => X o α))
      ((aux_sym_4518 Finset.univ fun α => (F α).Y fun o => act α (A o α) (X o α)) ⊞₂
        (aux_sym_4518 Finset.univ fun α => (G α).Y fun o => X o α)) ≤ Real.sqrt (∑ α, δ α ^ 2)
    rw [hr1, aux_sym_4352]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    rw [hd]
    refine Finset.sum_le_sum fun (α : σ) _ => ?_
    have h1 := (h α).2 (fun o => A o α) (fun o => X o α) (aux_sym_5944 α)
    exact pow_le_pow_left₀ dist_nonneg h1 2

end aux_sym_10207.AuxNs207.MeasureDistNs16
