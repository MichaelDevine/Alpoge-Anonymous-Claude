module
public import Proofs.Measure.MeasureZmodFilter22
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistNnreal4
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Metric.DistNnrealFinset19
public import Proofs.Metric.DistNnrealFinset16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3855

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

private def zmodDef_94 (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 - ((p.2.val : ℕ) : ZMod n)

private theorem aux_lem_18626 (n m : ℕ) [NeZero n] [NeZero m] : AuxNs234 (zmodDef_94 n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // zmodDef_94 n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod n), x), by simp [zmodDef_94]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [zmodDef_94] at h
        apply Subtype.ext
        apply Prod.ext
        · show c + ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def zmodNnrealDef_31 (lam c : ℝ≥0) (F : ∀ α, AuxStruct302 w (ZMod (q α))) (G : ∀ α, AuxStruct302 w (ZMod (q' α))) (α : σ) :
    AuxStruct302 w (ZMod (q α) × ZMod (q' α)) :=
  nnreal_aux lam Prod.snd
    (add (aux_sym_254 (zmodDef_94 (q α) (q' α)) (aux_lem_18626 (q α) (q' α)) (F α))
      (aux_sym_254 Prod.snd aux_lem_22134 (AuxStruct302.smul c (G α))))

private theorem zmod_of_nnreal_lem_14 (lam c : ℝ≥0) (F : ∀ α, AuxStruct302 w (ZMod (q α))) (G : ∀ α, AuxStruct302 w (ZMod (q' α)))
    (V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : AuxNs2909 V) :
    (zmodNnrealDef_37 lam c (AuxStruct302.aux_decl_151 F) (AuxStruct302.aux_decl_151 G)).Y V =
      (aux_sym_254 (auxDef_10805 (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (AuxNs207.aux_lem_18682 _)
        (AuxStruct302.aux_decl_151 (zmodNnrealDef_31 lam c F G))).Y V := by
  have hW : AuxNs2909 fun o α => ((V o).1 α, (V o).2 α) := aux_sym_1069.aux_lem_17925 hV auxDef_10805
  obtain ⟨h_step_29740, h_step_34015⟩ := aux_iff_lem_1763.1 hW
  have hU : AuxNs2909 fun o α => (V o).2 α := aux_sym_1069.aux_sym_10511 (E := fun o => (V o).1) hV
  obtain ⟨h_step_4437, h_step_54534⟩ := aux_iff_lem_1763.1 hU
  have hS : ∀ α, AuxNs2909 fun o => zmodDef_94 (q α) (q' α) ((V o).1 α, (V o).2 α) := fun α =>
    aux_lem_24513 (aux_lem_18626 (q α) (q' α)) _ (h_step_29740 α)
  have ha : ∀ α, (F α).Y (fun o => (V o).1 α - (((V o).2 α).val : ZMod (q α))) ∈
      auxDef_11741 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨aux_sym_34.mono ((F α).fix _ (hS α)) (fun ω ω' h => congrArg (zmodDef_94 (q α) (q' α)) h),
      (F α).mean _ (hS α)⟩
  have hg : ∀ α, (G α).Y (fun o => (V o).2 α) ∈ auxDef_11741 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨aux_sym_34.mono ((G α).fix _ (h_step_4437 α)) (fun ω ω' h => congrArg Prod.snd h), (G α).mean _ (h_step_4437 α)⟩
  have hu : ∀ α, aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2 α) ∈
      auxDef_11741 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨aux_sym_34.mono (aux_sym_9660 (h_step_4437 α).1) (fun ω ω' h => congrArg Prod.snd h), aux_eq_zero_lem_1193 _ (h_step_4437 α).1⟩
  have hC := fun α => aux_lem_16178 w.A (fun o => ((V o).1 α, (V o).2 α))
  have h_step_54226 : aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2) =
      aux_sym_4518 Finset.univ fun α => aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2 α) :=
    (finset_eq_lem_162 w.A h_step_54534 fun α => (h_step_4437 α).1).symm
  show ((aux_sym_4518 Finset.univ (fun α => (F α).Y (fun o => (V o).1 α - (((V o).2 α).val : ZMod (q α)))) ⊞₂
      c • aux_sym_4518 Finset.univ (fun α => (G α).Y (fun o => (V o).2 α))) ⊞₂
      lam • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2)) = _
  rw [h_step_54226, aux_sym_1256.aux_sym_670, aux_sym_1256.aux_sym_670,
    (dist_finset_eq_lem_6 w.A h_step_34015 ha fun α => (hC α).smul c _ (hg α)).2,
    (dist_finset_eq_lem_6 w.A h_step_34015 (fun α => (hC α).box _ (ha α) _ ((hC α).smul c _ (hg α)))
      fun α => (hC α).smul lam _ (hu α)).2]
  rfl

theorem sum_of_zmod_dist_lem_3 (lam c : ℝ≥0) {F H : ∀ α, AuxStruct302 w (ZMod (q α))} {G : ∀ α, AuxStruct302 w (ZMod (q' α))}
    {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : aux_sym_1797 → ZMod (q α)) (X' : aux_sym_1797 → ZMod (q' α)), AuxNs2909 (fun o => (Z o, X' o)) →
      dist (aux_decl_921 Z (((F α).Y (fun o => Z o - ((X' o).val : ZMod (q α))) ⊞₂ c • (G α).Y X') ⊞₂
        lam • aux_sym_9505 w.A.toAuxStruct53 X')) ((H α).Y Z) ≤ e α) :
    aux_sym_7087 (push (zmodNnrealDef_37 lam c (AuxStruct302.aux_decl_151 F) (AuxStruct302.aux_decl_151 G))) (AuxStruct302.aux_decl_151 H) (√(∑ α, e α ^ 2)) := by
  have h_step_27571 : ∀ X : aux_sym_1797 → (∀ α, ZMod (q α)), AuxNs2909 X →
      (push (zmodNnrealDef_37 lam c (AuxStruct302.aux_decl_151 F) (AuxStruct302.aux_decl_151 G))).Y X =
        (AuxStruct302.aux_decl_151 fun α => push (zmodNnrealDef_31 lam c F G α)).Y X := by
    intro X hX
    rw [← aux_eq_lem_6429 (zmodNnrealDef_31 lam c F G) X hX]
    show auxDef_1542 _ X = auxDef_1542 _ X
    unfold auxDef_1542
    split_ifs with hU
    · rw [zmod_of_nnreal_lem_14 lam c F G _ hU.choose_spec]
    · rfl
  have h_step_42453 : ∀ α, aux_sym_7087 (push (zmodNnrealDef_31 lam c F G α)) (H α) (e α) := by
    intro α Z aux_sym_5944
    obtain ⟨X', hX', h_step_23585⟩ := aux_lem_9289 (ZMod (q' α)) aux_sym_5944.1
    have h_step_24688 : AuxNs2909 (aux_sym_352 Z X') := aux_sym_3104.2 ⟨aux_sym_5944, hX', h_step_23585.symm⟩
    rw [aux_eq_lem_14559 _ Z X' h_step_24688]
    exact h α Z X' h_step_24688
  intro X hX
  rw [h_step_27571 X hX]
  exact aux_sym_7087.aux_decl_151 h_step_42453 X hX

end aux_sym_10207.AuxNs77.AuxNs3855
