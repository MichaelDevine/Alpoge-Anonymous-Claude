module
public import Proofs.Measure.MeasureGaloisNumberField101
public import Proofs.Measure.MeasureGaloisNumberFieldLe244
public import Proofs.Measure.MeasureGaloisNumberFieldEq101
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasureLinIndepZmodEq2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1486
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def auxDef_6775 (α β γ : Type) : α × β × γ ≃ β × α × γ :=
  (Equiv.prodAssoc α β γ).symm.trans ((Equiv.prodCongr (Equiv.prodComm α β) (Equiv.refl γ)).trans
    (Equiv.prodAssoc β α γ))

theorem aux_le_lem_4934 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, ∀ j : Fin F.M,
    ∃ Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (2 * F.r)),
      AuxNs2909 (fun ω => ((fun _ : Unit => Ê ω), (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.aux_sym_2741 i.1 ω))) ∧
      aux_sym_297 (fun ω => Ê ω ≠ E.aux_sym_81 (2 * F.r) (E.aux_sym_10502 F.X (F.aux_sym_2741 j)) ω) ≤ E.sc.τ / 8 := by
  obtain ⟨c₁, h_step_47733⟩ := aux_le_lem_647 (L := L)
  obtain ⟨c₂, h_step_41414⟩ := aux_le_lem_8171 (L := L)
  obtain ⟨c₃, h_step_20527⟩ := aux_le_lem_6974 (L := L)
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE F j
  obtain ⟨-, h_step_51285, -, -⟩ := h_step_20527 E (AuxNs149.mono (by simp) hE) F
  have hs₁ : E.P ^ (2 * F.r) * E.Υ ^ 2 ≤ F.q₁ := (h_step_51285 F.q₁ (by simp)).2.1
  let e : aux_sym_8728 E.w.D F.q × (Fin F.M → aux_sym_8728 E.w.D F.q₁) ≃
      aux_sym_8728 E.w.D F.q₁ × (aux_sym_8728 E.w.D F.q × ({i : Fin F.M // i ≠ j} → aux_sym_8728 E.w.D F.q₁)) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt j fun _ => aux_sym_8728 E.w.D F.q₁)).trans
      (auxDef_6775 _ _ _)
  have h_step_820 : AuxNs2909 (fun ω => (F.aux_sym_2741 j ω, (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.aux_sym_2741 i.1 ω))) := aux_sym_1069.aux_lem_17925 F.aux_sym_4795 e
  obtain ⟨h_step_36706, h_step_22340, h_step_37665⟩ := h_step_47733 E (AuxNs149.mono (by simp) hE) (2 * F.r) F.q₁ (F.aux_sym_2741 j) (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.aux_sym_2741 i.1 ω)) h_step_820 hs₁
  let e₂ : aux_sym_8728 E.w.D F.q₁ × (aux_sym_8728 E.w.D F.q × ({i : Fin F.M // i ≠ j} → aux_sym_8728 E.w.D F.q₁)) ≃
      (aux_sym_8728 E.w.D F.q × aux_sym_8728 E.w.D F.q₁) × ({i : Fin F.M // i ≠ j} → aux_sym_8728 E.w.D F.q₁) :=
    (auxDef_6775 _ _ _).trans (Equiv.prodAssoc _ _ _).symm
  have h_step_10005 : AuxNs2909 (fun ω => (F.X ω, F.aux_sym_2741 j ω)) :=
    aux_sym_1069.aux_sym_9113 (E := fun ω => (F.X ω, F.aux_sym_2741 j ω))
      (E' := fun ω => fun i : {i : Fin F.M // i ≠ j} => F.aux_sym_2741 i.1 ω) (aux_sym_1069.aux_lem_17925 h_step_820 e₂)
  have hq : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have h_step_37140 := (h_step_41414 E (AuxNs149.mono (by simp) hE) (2 * F.r) F.q F.q₁ F.X (F.aux_sym_2741 j) h_step_10005 hq).2
  let κ : aux_sym_8728 E.w.D F.q × ({i : Fin F.M // i ≠ j} → aux_sym_8728 E.w.D F.q₁) → aux_sym_8728 E.w.D (E.P ^ (2 * F.r)) :=
    fun v d => (((v.1 d).val : ℤ) : ZMod (E.P ^ (2 * F.r)))
  have hres : (fun ω => h_step_36706 ω + E.aux_sym_81 (2 * F.r) F.X ω) = fun ω => h_step_36706 ω + κ (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.aux_sym_2741 i.1 ω) := by
    funext ω
    congr 1
    funext d
    exact MeasureGaloisNs145.aux_lem_823 E (2 * F.r) F.X ω d
  refine ⟨fun ω => h_step_36706 ω + E.aux_sym_81 (2 * F.r) F.X ω, ?_, ?_⟩
  · have h1 := AuxNs2909.aux_lem_5600 (E := h_step_36706) (E' := fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.aux_sym_2741 i.1 ω)) h_step_22340 κ
    have h2 : AuxNs2909 (aux_sym_352 (fun ω => h_step_36706 ω + E.aux_sym_81 (2 * F.r) F.X ω)
        (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.aux_sym_2741 i.1 ω))) := by
      rw [hres]
      exact h1
    exact aux_sym_1069.aux_lem_17925 h2 (Equiv.prodCongr (Equiv.funUnique Unit _).symm (Equiv.refl _))
  · have hτ : 0 ≤ E.sc.τ := E.sc.aux_sym_3445.le
    refine (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_2945 (B := fun ω => h_step_36706 ω ≠ E.aux_sym_81 (2 * F.r) (F.aux_sym_2741 j) ω)
      (C := fun ω => E.aux_sym_81 (2 * F.r) (E.aux_sym_10502 F.X (F.aux_sym_2741 j)) ω ≠
        E.aux_sym_81 (2 * F.r) F.X ω + E.aux_sym_81 (2 * F.r) (F.aux_sym_2741 j) ω) fun ω hB hC hA => hA ?_).trans ?_
    · linarith [h_step_37665, h_step_37140]
    · rw [not_not] at hB hC
      beta_reduce
      rw [hB, hC, add_comm]

end aux_sym_10207.AuxNs3964.AuxNs1486

end
