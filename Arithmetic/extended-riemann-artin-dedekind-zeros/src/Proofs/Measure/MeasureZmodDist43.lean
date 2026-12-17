module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureZmodDist39
import Proofs.Measure.MeasureDistNnreal4
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasurableMeasureEnnreal3
import Proofs.Metric.DistNnrealFinset19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3428

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem zmod_lem_152 (q q' : ℕ) [NeZero q] [NeZero q'] :
    AuxNs234 fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q) := by
  intro c
  have e : {v : ZMod q × ZMod q' // v.1 + ((v.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun v => v.1.2
      invFun := fun d => ⟨(c - ((d.val : ℕ) : ZMod q), d), by simp⟩
      left_inv := fun v => by
        obtain ⟨⟨x, d⟩, h⟩ := v
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        rw [← h]
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem finset_eq_lem_146 {σ : Type} [Fintype σ] {Γ : σ → Type} {W : ∀ α, aux_sym_1797 → Γ α} (hW : AuxNs2970 W)
    (hL : Loc fun ω α => W α ω) {u v : σ → w.A.M.F}
    (hu : ∀ α, aux_sym_34 (W α) (u α) ∧ (u α).aux_sym_181 = 0) (aux_sym_6589 : ∀ α, aux_sym_34 (W α) (v α) ∧ (v α).aux_sym_181 = 0) :
    aux_sym_4518 Finset.univ u ⊞₂ aux_sym_4518 Finset.univ v = aux_sym_4518 Finset.univ fun α => u α ⊞₂ v α := by
  have hK : ∀ α, AuxNs5943 {y : w.A.M.F | aux_sym_34 (W α) y ∧ y.aux_sym_181 = 0} := fun α =>
    { zero := ⟨(aux_lem_5172 (W α)).1.zero, aux_sym_6440.aux_sym_8397⟩
      smul := fun c x hx => ⟨(aux_lem_5172 (W α)).1.smul c x hx.1, by rw [aux_sym_6440.aux_sym_1080, hx.2, mul_zero]⟩
      box := fun x hx y hy => ⟨(aux_lem_5172 (W α)).1.box x hx.1 y hy.1, by rw [aux_sym_6440.aux_eq_lem_2289, hx.2, hy.2, add_zero]⟩ }
  have hI : Indep (fun ω α => W α ω) (fun _ : aux_sym_1797 => ()) := by
    refine ⟨hL, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    have h1 : (aux_sym_297 fun ω => (fun α => W α ω) = c ∧ (fun _ : aux_sym_1797 => ()) ω = z) = aux_sym_297 fun ω => (fun α => W α ω) = c :=
      aux_sym_1069.aux_eq_lem_4678 (fun ω => by simp)
    have h2 : (aux_sym_297 fun ω : aux_sym_1797 => (fun _ : aux_sym_1797 => ()) ω = z) = 1 :=
      aux_sym_1069.aux_eq_lem_2827 (fun ω => Subsingleton.elim _ _)
    rw [h1, h2, mul_one]
  have h := dist_finset_eq_lem_9 (W := w.A.toAuxStruct53) (Z' := fun _ : aux_sym_1797 => ()) hW hI hK
    (fun α x hx => ⟨aux_lem_17726 hx.2, hx.1⟩) (x := u) (x' := v) hu aux_sym_6589 (y := 0) (y' := 0)
    ((aux_lem_5172 _).1.zero) ((aux_lem_5172 _).1.zero)
  exact h.2.2.2

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem of_nnreal_lem_384 {Γ Θ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Θ α)] (K : ∀ α, AuxStruct302 w (Γ α))
    (φ : ∀ α, Γ α → Θ α) (ρ : ℝ≥0) (V : aux_sym_1797 → ∀ α, Γ α) (hV : AuxNs2909 V)
    (hφ : AuxNs2970 fun α o => φ α (V o α)) :
    (AuxStruct302.aux_decl_151 fun α => nnreal_aux ρ (φ α) (K α)).Y V =
      (AuxStruct302.aux_decl_151 K).Y V ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 (fun o α => φ α (V o α)) := by
  obtain ⟨h_step_47508, h_step_1174⟩ := (aux_iff_lem_1763 (E := fun α o => V o α)).1 hV
  have h_step_36413 : ∀ α, Loc fun o => φ α (V o α) := hφ.1
  rw [← aux_sym_9833.finset_eq_lem_162 w.A hφ h_step_36413, aux_sym_1256.aux_sym_670]
  show aux_sym_4518 Finset.univ (fun α => (K α).Y (fun o => V o α) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ α (V o α)) = _
  rw [← finset_eq_lem_146 (W := fun α o => V o α) h_step_1174 hV.1]
  · rfl
  · exact fun α => ⟨(K α).fix _ (h_step_47508 α), (K α).mean _ (h_step_47508 α)⟩
  · intro α
    refine ⟨(aux_lem_5172 _).1.smul ρ _ (aux_sym_34.mono (aux_sym_9660 (h_step_36413 α)) (aux_sym_1069.aux_lem_24822 _ _)), ?_⟩
    rw [aux_sym_6440.aux_sym_1080, aux_eq_zero_lem_1193 _ (h_step_36413 α), mul_zero]

end Pi

section Split

def zmodNnrealDef_4 {q q' : ℕ} [NeZero q] [NeZero q'] (θ : ℝ≥0) (F : AuxStruct302 w (ZMod q)) : AuxStruct302 w (ZMod q × ZMod q') :=
  nnreal_aux θ Prod.snd (aux_sym_254 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) (zmod_lem_152 q q') F)

def auxDef_11014 {q q' : ℕ} [NeZero q] [NeZero q'] (θ : ℝ≥0) (F : AuxStruct302 w (ZMod q)) : AuxStruct302 w (ZMod q × ZMod q') :=
  aux_sym_1960 θ (nnreal_aux θ Prod.fst (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_4 (q' := q') θ F)))

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem sum_of_zmod_dist_lem (θ : ℝ≥0) {F G : ∀ α, AuxStruct302 w (ZMod (q α))} {H : ∀ α, AuxStruct302 w (ZMod (q' α))}
    {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : aux_sym_1797 → ZMod (q α)) (X' : aux_sym_1797 → ZMod (q' α)), AuxNs2909 (fun o => (Z o, X' o)) →
      dist (aux_sym_23 w.A.toAuxStruct53 θ (aux_sym_23 w.A.toAuxStruct53 2
        ((F α).Y (fun o => Z o + ((X' o).val : ZMod (q α))) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X' ⊞₂
          (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 Z ⊞₂ (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X') ⊞₂
          θ • aux_sym_9505 w.A.toAuxStruct53 Z)) ((G α).Y Z ⊞₂ (H α).Y X') ≤ e α) :
    aux_sym_7087 (aux_sym_1960 θ (nnreal_aux θ Prod.fst (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 θ q' (AuxStruct302.aux_decl_151 F)))))
      (AuxStruct302.box (AuxStruct302.aux_decl_151 G) (AuxStruct302.aux_decl_151 H)) (√(∑ α, e α ^ 2)) := by
  have hN : aux_sym_7087 (AuxStruct302.aux_decl_151 fun α => auxDef_11014 (q' := q' α) θ (F α)) (AuxStruct302.aux_decl_151 fun α => AuxStruct302.box (G α) (H α))
      (√(∑ α, e α ^ 2)) :=
    aux_sym_7087.aux_decl_151 fun α U hU => h α (fun o => (U o).1) (fun o => (U o).2) hU
  intro V hV
  have h_step_25290 : AuxNs2909 fun o => auxDef_10805 (V o) := aux_lem_24513 (AuxNs207.aux_lem_18682 auxDef_10805) V hV
  obtain ⟨h_step_47483, h_step_34015⟩ := (aux_iff_lem_1763 (E := fun α o => auxDef_10805 (V o) α)).1 h_step_25290
  have aux_sym_5944 : AuxNs2909 fun o => (V o).1 := aux_lem_24513 AuxNs207.aux_lem_22755 V hV
  have hX : AuxNs2909 fun o => (V o).2 := aux_lem_24513 AuxNs207.aux_lem_22134 V hV
  obtain ⟨h_step_23105, h_step_12450⟩ := (aux_iff_lem_1763 (E := fun α o => (V o).1 α)).1 aux_sym_5944
  obtain ⟨h_step_6166, h_step_33693⟩ := (aux_iff_lem_1763 (E := fun α o => (V o).2 α)).1 hX
  have aux_sym_5555 : (AuxStruct302.box (AuxStruct302.aux_decl_151 G) (AuxStruct302.aux_decl_151 H)).Y V =
      (AuxStruct302.aux_decl_151 fun α => AuxStruct302.box (G α) (H α)).Y (fun o => auxDef_10805 (V o)) := by
    show aux_sym_4518 Finset.univ (fun α => (G α).Y fun o => (V o).1 α) ⊞₂
      aux_sym_4518 Finset.univ (fun α => (H α).Y fun o => (V o).2 α) = _
    rw [finset_eq_lem_146 (W := fun α o => auxDef_10805 (V o) α) h_step_34015 h_step_25290.1]
    · rfl
    · exact fun α => ⟨aux_sym_34.mono ((G α).fix _ (h_step_23105 α))
        (aux_sym_1069.aux_lem_24822 (fun o => auxDef_10805 (V o) α) Prod.fst), (G α).mean _ (h_step_23105 α)⟩
    · exact fun α => ⟨aux_sym_34.mono ((H α).fix _ (h_step_6166 α))
        (aux_sym_1069.aux_lem_24822 (fun o => auxDef_10805 (V o) α) Prod.snd), (H α).mean _ (h_step_6166 α)⟩
  have aux_sym_5336 : (aux_sym_1960 θ (nnreal_aux θ Prod.fst (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 θ q' (AuxStruct302.aux_decl_151 F))))).Y V =
      (AuxStruct302.aux_decl_151 fun α => auxDef_11014 (q' := q' α) θ (F α)).Y (fun o => auxDef_10805 (V o)) := by
    rw [show (AuxStruct302.aux_decl_151 fun α => auxDef_11014 (q' := q' α) θ (F α)) =
      AuxStruct302.aux_decl_151 fun α => aux_sym_1960 θ (nnreal_aux θ Prod.fst (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_4 (q' := q' α) θ (F α)))) from rfl,
      ← eq_of_nnreal_lem_236 θ _ _ h_step_25290]
    show aux_sym_23 w.A.toAuxStruct53 θ _ = aux_sym_23 w.A.toAuxStruct53 θ _
    congr 1
    rw [of_nnreal_lem_384 _ (fun α => Prod.fst) θ _ h_step_25290 h_step_12450]
    show (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 θ q' (AuxStruct302.aux_decl_151 F))).Y V ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1) = _
    congr 1
    rw [show (AuxStruct302.aux_decl_151 fun α => aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_4 (q' := q' α) θ (F α))) =
      AuxStruct302.aux_decl_151 fun α => aux_sym_1960 2 (nnreal_aux 2 Prod.snd (nnreal_aux 2 Prod.fst (zmodNnrealDef_4 (q' := q' α) θ (F α)))) from rfl,
      ← eq_of_nnreal_lem_236 2 _ _ h_step_25290]
    show aux_sym_23 w.A.toAuxStruct53 2 _ = aux_sym_23 w.A.toAuxStruct53 2 _
    congr 1
    rw [of_nnreal_lem_384 _ (fun α => Prod.snd) 2 _ h_step_25290 h_step_33693, of_nnreal_lem_384 _ (fun α => Prod.fst) 2 _ h_step_25290 h_step_12450,
      show (AuxStruct302.aux_decl_151 fun α => zmodNnrealDef_4 (q' := q' α) θ (F α)) = AuxStruct302.aux_decl_151 fun α => nnreal_aux θ Prod.snd
        (aux_sym_254 (fun v : ZMod (q α) × ZMod (q' α) => v.1 + ((v.2.val : ℕ) : ZMod (q α)))
          (zmod_lem_152 (q α) (q' α)) (F α)) from rfl,
      of_nnreal_lem_384 _ (fun α => Prod.snd) θ _ h_step_25290 h_step_33693]
    rfl
  rw [aux_sym_5336, aux_sym_5555]
  exact hN _ h_step_25290

end Split

end aux_sym_10207.AuxNs3428
