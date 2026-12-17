module
public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureZmodPrime136
import Proofs.Measure.MeasurableMeasureFinsetLe2
import Proofs.Metric.DistNnrealEq8
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Metric.DistNnrealFinsetEq12
import Proofs.Metric.DistLogNnrealLe17
import Proofs.Metric.ZmodDistLog4
import Proofs.ZMod.ZmodFinsetSum
import Proofs.Metric.DistNnrealFinset19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureZmodNs97

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem aux_lem_2741 {Θ Λ : Type} {Y : aux_sym_1797 → Θ} {Z : aux_sym_1797 → Λ} (h : auxDef_10189 Y Z) {u : w.A.M.F}
    (hu : aux_sym_34 Y u) : aux_sym_34 Z u := by
  intro r hr
  apply hu r
  funext ω
  exact h _ _ (congrFun hr ω)

private theorem finset_sum_le_of_zmod_lem_8 {A : aux_sym_1797 → ∀ α, ZMod (q' α)} {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {D : aux_sym_1797 → ∀ α, ZMod (q'' α)} (hA : AuxNs2909 A) (hI : Indep A D) :
    (aux_sym_297 fun ω => ∃ α ∈ (Finset.univ : Finset σ), q' α ≤ (A ω α).val + (D ω α).val) ≤
      ∑ α, (q'' α : ℝ) / q' α := by
  refine (aux_sym_9833.sum_le_lem_174 Finset.univ
    (fun α ω => q' α ≤ (A ω α).val + (D ω α).val)).trans (Finset.sum_le_sum fun α _ => ?_)
  have h_step_13381 : AuxNs2909 fun ω => A ω α := ((aux_iff_lem_1763 (E := fun α ω => A ω α)).1 hA).1 α
  have h_step_55388 : Indep (fun ω => A ω α) (fun ω => ((D ω α).val : ℤ)) :=
    hI.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => by rw [h])
  have hV : ∀ ω, |((((D ω α).val : ℤ)) : ℝ)| ≤ (q'' α : ℝ) := by
    intro ω
    have := ZMod.val_lt (D ω α)
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  refine le_trans (AuxNs325.aux_le_lem_3747 fun ω hω => ?_) (aux_le_lem_4354 h_step_13381 h_step_55388 hV)
  intro heq
  simp only [aux_sym_1850, aux_sym_76] at heq
  have h1 := ZMod.val_lt (A ω α + (((D ω α).val : ℤ) : ZMod (q' α)))
  omega

private theorem dist_le_of_log_card_lem {Γ Δ : Type} [Fintype Γ] {D : aux_sym_1797 → Δ} {C₁ C₂ : aux_sym_1797 → Γ} (hD : Loc D)
    (h₁ : Loc C₁) (h₂ : Loc C₂) {τ h : ℝ} (hτ : 0 ≤ τ) (hpr : (aux_sym_297 fun o => C₁ o ≠ C₂ o) ≤ τ)
    (hh : Real.log (Fintype.card Γ) ≤ h) :
    dist (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 D C₁)) (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 D C₂)) ≤ 2 * aux_sym_406 τ h := by
  have h_step_36164 : Loc (aux_sym_352 D C₁) := AuxNs325.aux_sym_9630 hD h₁ Prod.mk
  have h_step_20845 : Loc (aux_sym_352 D C₂) := AuxNs325.aux_sym_9630 hD h₂ Prod.mk
  have hP : Loc (aux_sym_352 (aux_sym_352 D C₁) (aux_sym_352 D C₂)) := AuxNs325.aux_sym_9630 h_step_36164 h_step_20845 Prod.mk
  have e1 : H (aux_sym_352 (aux_sym_352 D C₁) (aux_sym_352 D C₂)) = H (aux_sym_352 C₁ (aux_sym_352 D C₂)) :=
    aux_eq_lem_15057 hP (AuxNs325.aux_sym_9630 h₁ h_step_20845 Prod.mk)
      (fun ω ω' he => by
        simp only [aux_sym_352, Prod.mk.injEq] at he ⊢
        exact ⟨⟨he.2.1, he.1⟩, he.2⟩)
      (fun ω ω' he => by
        simp only [aux_sym_352, Prod.mk.injEq] at he ⊢
        exact ⟨he.1.2, he.2⟩)
  have e2 : H (aux_sym_352 (aux_sym_352 D C₁) (aux_sym_352 D C₂)) = H (aux_sym_352 C₂ (aux_sym_352 D C₁)) :=
    aux_eq_lem_15057 hP (AuxNs325.aux_sym_9630 h₂ h_step_36164 Prod.mk)
      (fun ω ω' he => by
        simp only [aux_sym_352, Prod.mk.injEq] at he ⊢
        exact ⟨he.2, ⟨he.2.1, he.1⟩⟩)
      (fun ω ω' he => by
        simp only [aux_sym_352, Prod.mk.injEq] at he ⊢
        exact ⟨he.2.2, he.1⟩)
  have aux_sym_5417 : Real.log ((Finset.univ : Finset Γ).card : ℝ) ≤ h := by rw [Finset.card_univ]; exact hh
  have aux_sym_5336 := le_of_log_finset_lem h₁ h_step_20845 Prod.snd Finset.univ (fun _ => Finset.mem_univ _) hτ hpr aux_sym_5417
  have h_step_40243 : (aux_sym_297 fun o => C₂ o ≠ C₁ o) ≤ τ := by
    simpa only [ne_comm] using hpr
  have aux_sym_5555 := le_of_log_finset_lem h₂ h_step_36164 Prod.snd Finset.univ (fun _ => Finset.mem_univ _) hτ h_step_40243 aux_sym_5417
  rw [← e1] at aux_sym_5336
  rw [← e2] at aux_sym_5555
  have aux_sym_6142 : 0 ≤ aux_sym_406 τ h := Real.sqrt_nonneg _
  have s1 : √(H (aux_sym_352 (aux_sym_352 D C₁) (aux_sym_352 D C₂)) - H (aux_sym_352 D C₂)) ≤ aux_sym_406 τ h :=
    (Real.sqrt_le_sqrt aux_sym_5336).trans_eq (Real.sqrt_sq aux_sym_6142)
  have s2 : √(H (aux_sym_352 (aux_sym_352 D C₁) (aux_sym_352 D C₂)) - H (aux_sym_352 D C₁)) ≤ aux_sym_406 τ h :=
    (Real.sqrt_le_sqrt aux_sym_5555).trans_eq (Real.sqrt_sq aux_sym_6142)
  have hd := dist_le_lem_249 (W := w.A.toAuxStruct53) h_step_36164 h_step_20845
  linarith

theorem zmod_sum_of_log_lem_2 (ρ : ℝ≥0) (y : AuxStruct302 w (∀ α, ZMod (q α))) {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    Le (fun (a : ∀ α, ZMod (q' α)) (d : ∀ α, ZMod (q'' α)) => zmodDef_292 a d) (aux_decl_105 ρ q' y)
      (AuxStruct302.aux_decl_151 fun α => (AuxStruct302.aux_sym_8746 ρ : AuxStruct302 w (ZMod (q'' α))))
      (2 * ρ * aux_sym_406 (∑ α, (q'' α : ℝ) / q' α) S) := by
  classical
  refine ⟨fun d => ⟨fun a a' he => funext fun α => ?_, fun c => ⟨fun α => c α - ((d α).val : ZMod (q' α)), ?_⟩⟩,
    fun A D h_step_40984 => ?_⟩
  · have := congrFun he α
    simp only [zmodDef_292] at this
    exact add_right_cancel this
  · funext α
    simp [zmodDef_292]
  obtain ⟨h_step_1139, h_step_32482, h_step_31087⟩ := aux_sym_3104.1 h_step_40984
  obtain ⟨C, h_step_44638, h_step_38903⟩ := aux_lem_9289 (∀ α, ZMod (q α)) h_step_40984.1
  have hT : AuxNs2909 fun o => (C o, (A o, D o)) := aux_sym_3104.2 ⟨h_step_44638, h_step_40984, h_step_38903⟩
  let e1 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × (∀ α, ZMod (q'' α)) :=
    { toFun := fun p => ((p.2.1, p.1), p.2.2)
      invFun := fun r => (r.1.2, (r.1.1, r.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have aux_sym_9572 : AuxNs2909 fun o => ((A o, C o), D o) := aux_sym_1069.aux_lem_17925 hT e1
  obtain ⟨hAC, -, h_step_1597⟩ := aux_sym_3104.1 aux_sym_9572
  let e2 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × (∀ α, ZMod (q'' α)) :=
    { toFun := fun p => ((zmodDef_292 p.2.1 p.2.2,
        fun α => zmodDef_292 p.1 p.2.1 α - ((zmodDef_292 p.2.1 p.2.2 α).val : ZMod (q α))), p.2.2)
      invFun := fun r => (fun α => r.1.2 α + ((r.1.1 α).val : ZMod (q α)) -
          ((r.1.1 α - ((r.2 α).val : ZMod (q' α))).val : ZMod (q α)),
        (fun α => r.1.1 α - ((r.2 α).val : ZMod (q' α)), r.2))
      left_inv := by
        rintro ⟨c, a, d⟩
        refine Prod.ext (funext fun α => ?_) (Prod.ext (funext fun α => ?_) rfl) <;>
          simp [zmodDef_292]
      right_inv := by
        rintro ⟨⟨a, c⟩, d⟩
        refine Prod.ext (Prod.ext (funext fun α => ?_) (funext fun α => ?_)) rfl <;>
          simp [zmodDef_292] }
  let aux_sym_7858 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) :=
    { toFun := fun p => (zmodDef_292 p.1 p.2.1, p.2)
      invFun := fun r => (fun α => r.1 α - ((r.2.1 α).val : ZMod (q α)), r.2)
      left_inv := by
        rintro ⟨c, a, d⟩
        refine Prod.ext (funext fun α => ?_) rfl
        simp [zmodDef_292]
      right_inv := by
        rintro ⟨b, a, d⟩
        refine Prod.ext (funext fun α => ?_) rfl
        simp [zmodDef_292] }
  set B : aux_sym_1797 → ∀ α, ZMod (q α) := fun o => zmodDef_292 (C o) (A o) with hB
  set A' : aux_sym_1797 → ∀ α, ZMod (q' α) := fun o => zmodDef_292 (A o) (D o) with hA'
  set C' : aux_sym_1797 → ∀ α, ZMod (q α) := fun o α => B o α - ((A' o α).val : ZMod (q α)) with hC'
  set C'' : aux_sym_1797 → ∀ α, ZMod (q α) := fun o α => C o α - ((D o α).val : ZMod (q α)) with hC''
  have aux_sym_10464 : AuxNs2909 fun o => ((A' o, C' o), D o) := aux_sym_1069.aux_lem_17925 hT e2
  obtain ⟨h_step_13712, -, h_step_44810⟩ := aux_sym_3104.1 aux_sym_10464
  have aux_sym_9278 : AuxNs2909 fun o => (B o, (A o, D o)) := aux_sym_1069.aux_lem_17925 hT aux_sym_7858
  have h_step_53770 : AuxNs2909 B := (aux_sym_3104.1 aux_sym_9278).1
  have h_step_25710 : AuxNs2909 C' := (aux_sym_3104.1 h_step_13712).2.1
  have h_step_44753 : Indep D (aux_sym_352 A C) := h_step_1597.symm
  have h_step_6505 : Indep D (aux_sym_352 A' C') := h_step_44810.symm
  have aux_sym_5426 : auxDef_10189 C (aux_sym_352 A C) := fun ω ω' h => (Prod.mk.inj h).2
  have aux_sym_5055 : auxDef_10189 A (aux_sym_352 A C) := fun ω ω' h => (Prod.mk.inj h).1
  have h_step_22390 : auxDef_10189 C' (aux_sym_352 A' C') := fun ω ω' h => (Prod.mk.inj h).2
  have h_step_34794 : auxDef_10189 A' (aux_sym_352 A' C') := fun ω ω' h => (Prod.mk.inj h).1
  have h_step_7549 : Indep D C := h_step_44753.mono (fun _ _ h => h) aux_sym_5426
  have h_step_35371 : Indep D C' := h_step_6505.mono (fun _ _ h => h) h_step_22390
  have h_step_54538 : (fun o => zmodDef_292 (C' o) (A' o)) = B := by
    funext o α
    simp [zmodDef_292, hC']
  have aux_sym_10569 : auxDef_10189 B (aux_sym_352 A C) := fun ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show zmodDef_292 (C ω) (A ω) = zmodDef_292 (C ω') (A ω')
    rw [h1, h2]
  have h_step_29050 : auxDef_10189 B (aux_sym_352 A' C') := fun ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← congrFun h_step_54538 ω, ← congrFun h_step_54538 ω']
    show zmodDef_292 (C' ω) (A' ω) = zmodDef_292 (C' ω') (A' ω')
    rw [h1, h2]
  have h_step_32669 : (aux_sym_297 fun o => C'' o ≠ C' o) ≤ ∑ α, (q'' α : ℝ) / q' α := by
    refine le_trans (AuxNs325.aux_le_lem_3747 fun ω aux_sym_8036 => ?_) (finset_sum_le_of_zmod_lem_8 h_step_1139 h_step_31087)
    by_contra hcon
    push Not at hcon
    apply aux_sym_8036
    funext α
    have hlt := hcon α (Finset.mem_univ _)
    have hd : (((D ω α).val : ZMod (q' α))).val = (D ω α).val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have aux_sym_6589 : (A ω α + ((D ω α).val : ZMod (q' α))).val = (A ω α).val + (D ω α).val := by
      rw [ZMod.val_add_of_lt (by rw [hd]; exact hlt), hd]
    show C ω α - ((D ω α).val : ZMod (q α)) =
      (C ω α + ((A ω α).val : ZMod (q α))) - (((A ω α + ((D ω α).val : ZMod (q' α))).val : ℕ) : ZMod (q α))
    rw [aux_sym_6589, Nat.cast_add]
    ring
  have hs0 : 0 ≤ ∑ α, (q'' α : ℝ) / q' α := Finset.sum_nonneg fun α _ => by positivity
  have hcard : Real.log (Fintype.card (∀ α, ZMod (q α)) : ℝ) ≤ S := by
    have : (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
      simp [Fintype.card_pi, ZMod.card]
    rw [this]; exact hS
  have h_step_42933 : Loc C'' := AuxNs325.aux_sym_9630 h_step_44638.1 h_step_32482.1 fun c d α => c α - ((d α).val : ZMod (q α))
  have h_step_2030 := dist_le_of_log_card_lem (w := w) h_step_32482.1 h_step_42933 h_step_25710.1 hs0 h_step_32669 hcard
  have h_step_39879 : aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 D C) = aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 D C'') := by
    refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      have := congrFun h2 α
      simp only [hC''] at this
      rw [h1] at this
      exact sub_left_inj.mp this
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      simp only [hC'', h1, h2]
  set P := (AuxStruct302.aux_decl_151 fun α => (AuxStruct302.aux_sym_8746 ρ : AuxStruct302 w (ZMod (q'' α)))).Y D with h_step_45036
  have h_step_327 : aux_sym_34 D P := (AuxStruct302.aux_decl_151 fun α => (AuxStruct302.aux_sym_8746 ρ : AuxStruct302 w (ZMod (q'' α)))).fix D h_step_32482
  have h_step_55019 : P.aux_sym_181 = 0 := (AuxStruct302.aux_decl_151 fun α => (AuxStruct302.aux_sym_8746 ρ : AuxStruct302 w (ZMod (q'' α)))).mean D h_step_32482
  have h_step_44488 : P = ρ • aux_sym_9505 w.A.toAuxStruct53 D := by
    have hpi := (aux_iff_lem_1763 (E := fun α o => D o α)).1 h_step_32482
    show (aux_sym_4518 Finset.univ fun α => ρ • aux_sym_9505 w.A.toAuxStruct53 (fun o => D o α)) = ρ • aux_sym_9505 w.A.toAuxStruct53 D
    rw [← aux_sym_4249.aux_sym_1256.aux_sym_670, aux_sym_9833.finset_eq_lem_162 (A := w.A) hpi.2 (fun α => (hpi.1 α).1)]
  set R := zmodNnrealDef_24 ρ q' y with hR
  have h_step_11615 : (aux_decl_105 ρ q' y).Y A = aux_decl_921 A (R.Y (aux_sym_352 A C)) := aux_eq_lem_14559 R A C hAC
  have h_step_21707 : (aux_decl_105 ρ q' y).Y A' = aux_decl_921 A' (R.Y (aux_sym_352 A' C')) := aux_eq_lem_14559 R A' C' h_step_13712
  have hu : R.Y (aux_sym_352 A C) = y.Y B ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 C := rfl
  have hu' : R.Y (aux_sym_352 A' C') = y.Y B ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 C' := by
    show y.Y (fun o => zmodDef_292 (C' o) (A' o)) ⊞₂ _ = _
    rw [h_step_54538]
  have h_step_10659 : aux_sym_34 (aux_sym_352 A C) (ρ • aux_sym_9505 w.A.toAuxStruct53 C) :=
    aux_lem_2741 aux_sym_5426 (AuxStruct302.of_nnreal_lem_370 (w := w) ρ C h_step_44638)
  have h_step_17810 : aux_sym_34 (aux_sym_352 A' C') (ρ • aux_sym_9505 w.A.toAuxStruct53 C') :=
    aux_lem_2741 h_step_22390 (AuxStruct302.of_nnreal_lem_370 (w := w) ρ C' h_step_25710)
  have h_step_17879 : aux_sym_34 (aux_sym_352 A C) (y.Y B) := aux_lem_2741 aux_sym_10569 (y.fix B h_step_53770)
  have h_step_54492 : aux_sym_34 (aux_sym_352 A' C') (y.Y B) := aux_lem_2741 h_step_29050 (y.fix B h_step_53770)
  have e_1 : aux_decl_921 (aux_sym_352 D A) (P ⊞₂ R.Y (aux_sym_352 A C)) = P ⊞₂ aux_decl_921 A (R.Y (aux_sym_352 A C)) :=
    aux_eq_lem_11515 (W := w.A.toAuxStruct53) h_step_44753 aux_sym_5055 (aux_lem_17726 h_step_55019) h_step_327 (R.fix _ hAC)
  have e_2 : aux_decl_921 (aux_sym_352 D A') (P ⊞₂ R.Y (aux_sym_352 A' C')) = P ⊞₂ aux_decl_921 A' (R.Y (aux_sym_352 A' C')) :=
    aux_eq_lem_11515 (W := w.A.toAuxStruct53) h_step_6505 h_step_34794 (aux_lem_17726 h_step_55019) h_step_327 (R.fix _ h_step_13712)
  have h_step_54194 : ∀ v : w.A.M.F, aux_decl_921 (aux_sym_352 D A') v = aux_decl_921 (aux_sym_352 D A) v := by
    refine aux_eq_lem_9214 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 ?_
      show zmodDef_292 (A ω) (D ω) = zmodDef_292 (A ω') (D ω')
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      have := congrFun h2 α
      simp only [hA', zmodDef_292, h1] at this
      exact add_right_cancel this
  have hN := (dist_eq_lem_62 (W := w.A.toAuxStruct53) h_step_44753 (aux_lem_17726 h_step_55019) h_step_327 h_step_10659 h_step_17879).2
  have hN' := (dist_eq_lem_62 (W := w.A.toAuxStruct53) h_step_6505 (aux_lem_17726 h_step_55019) h_step_327 h_step_17810 h_step_54492).2
  calc dist ((aux_decl_105 ρ q' y).Y A ⊞₂ P) ((aux_decl_105 ρ q' y).Y A' ⊞₂ P)
      = dist (P ⊞₂ (aux_decl_105 ρ q' y).Y A) (P ⊞₂ (aux_decl_105 ρ q' y).Y A') := by
        rw [aux_sym_7494 ((aux_decl_105 ρ q' y).Y A), aux_sym_7494 ((aux_decl_105 ρ q' y).Y A')]
    _ = dist (aux_decl_921 (aux_sym_352 D A) (P ⊞₂ R.Y (aux_sym_352 A C))) (aux_decl_921 (aux_sym_352 D A) (P ⊞₂ R.Y (aux_sym_352 A' C'))) := by
        rw [h_step_11615, h_step_21707, ← e_1, ← e_2, h_step_54194]
    _ ≤ dist (P ⊞₂ R.Y (aux_sym_352 A C)) (P ⊞₂ R.Y (aux_sym_352 A' C')) := AuxNs57.dist_le_lem_256 _ _ _
    _ = dist ((P ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 C) ⊞₂ y.Y B) ((P ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 C') ⊞₂ y.Y B) := by
        rw [hu, hu', aux_sym_7494 (y.Y B), aux_sym_7494 (y.Y B), hN, hN']
    _ ≤ dist (P ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 C) (P ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 C') + dist (y.Y B) (y.Y B) :=
        aux_sym_10020.dist_lem_19 _ _ _ _
    _ = ρ * dist (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 D C'')) (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 D C')) := by
        rw [dist_self, add_zero, h_step_44488, ← aux_sym_10020.aux_sym_7451, ← aux_sym_10020.aux_sym_7451,
          ← (aux_sym_9780 (W := w.A.toAuxStruct53) h_step_7549).1, ← (aux_sym_9780 (W := w.A.toAuxStruct53) h_step_35371).1,
          aux_sym_10020.dist_eq_of_nnreal_lem, h_step_39879]
    _ ≤ ρ * (2 * aux_sym_406 (∑ α, (q'' α : ℝ) / q' α) S) := mul_le_mul_of_nonneg_left h_step_2030 ρ.2
    _ = 2 * ρ * aux_sym_406 (∑ α, (q'' α : ℝ) / q' α) S := by ring

end aux_sym_10207.MeasureZmodNs97
