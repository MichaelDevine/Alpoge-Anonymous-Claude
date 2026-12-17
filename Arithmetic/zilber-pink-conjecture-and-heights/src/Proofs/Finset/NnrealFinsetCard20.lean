module
public import Proofs.Measure.MeasureGaloisNumberField289
public import Proofs.Galois.GaloisNumberFieldDist18
public import Proofs.Metric.DistLogNnreal11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs5402
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

def auxDef_1656 {κ : Type} {Γ Θ : κ → Type} (E : ∀ α, aux_sym_1797 → Γ α) (V : ∀ α, aux_sym_1797 → Θ α) :
    ∀ j : κ ⊕ κ, aux_sym_1797 → Sum.elim Γ Θ j
  | .inl α => E α
  | .inr α => V α

theorem aux_lem_31037 {Γ₁ : Type} {W₁ : aux_sym_1797 → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, aux_sym_1797 → Θ α} (hV : AuxNs2909 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Γ : κ → Type} {E : ∀ α, aux_sym_1797 → Γ α} (hE : ∀ α, auxDef_10189 (E α) W₁)
    (h_step_53596 : AuxNs2970 E) : AuxNs2970 (auxDef_1656 E V) := by
  obtain ⟨h_step_22935, -⟩ := aux_iff_lem_1763.mp hV
  have h_step_33882 : Indep (fun o α => V α o) (fun o α => E α o) :=
    hVW.mono (fun _ _ h => h) (fun ω ω' h => funext fun α => hE α ω ω' h)
  refine ⟨fun j => ?_, fun c => ?_⟩
  · cases j with
    | inl α => exact h_step_53596.1 α
    | inr α => exact (h_step_22935 α).1
  · have aux_sym_398 : (fun ω => ∀ j, auxDef_1656 E V j ω = c j) = fun ω =>
        (fun α => V α ω) = (fun α => c (.inr α)) ∧ (fun α => E α ω) = (fun α => c (.inl α)) := by
      funext ω
      apply propext
      constructor
      · intro h
        exact ⟨funext fun α => h (.inr α), funext fun α => h (.inl α)⟩
      · rintro ⟨h1, h2⟩ j
        cases j with
        | inl α => exact congrFun h2 α
        | inr α => exact congrFun h1 α
    have h_step_36968 : aux_sym_297 (fun ω => (fun α => E α ω) = (fun α => c (.inl α))) =
        ∏ α, aux_sym_297 (fun ω => E α ω = c (.inl α)) := by
      rw [← h_step_53596.2 (fun α => c (.inl α))]
      congr 1
      funext ω
      exact propext funext_iff
    have h_step_30129 : aux_sym_297 (fun ω => (fun α => V α ω) = (fun α => c (.inr α))) =
        ∏ α, aux_sym_297 (fun ω => V α ω = c (.inr α)) := by
      have aux_sym_3753 : ∀ α, aux_sym_297 (fun ω => V α ω = c (.inr α)) = 1 / Fintype.card (Θ α) :=
        fun α => (h_step_22935 α).2 (c (.inr α))
      rw [hV.2 (fun α => c (.inr α)), Finset.prod_congr rfl fun α _ => aux_sym_3753 α, Fintype.card_pi]
      simp only [one_div, Nat.cast_prod, Finset.prod_inv_distrib]
    show aux_sym_297 (fun ω => ∀ j, auxDef_1656 E V j ω = c j) = ∏ j, aux_sym_297 (fun ω => auxDef_1656 E V j ω = c j)
    rw [aux_sym_398, h_step_33882.2.2 (fun α => c (.inr α)) (fun α => c (.inl α)), Fintype.prod_sum_type, h_step_30129, h_step_36968, mul_comm]
    rfl

end aux_sym_9833.Field.AuxNs305.AuxNs5402
