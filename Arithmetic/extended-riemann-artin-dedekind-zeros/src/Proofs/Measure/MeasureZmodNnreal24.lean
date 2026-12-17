module
public import Proofs.Measure.MeasureNnrealFinset7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs4137

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838

variable {Pl h_step_43816 σ : Type} [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)

theorem aux_lem_9671 {G K : Type} [AddCommGroup G] [AddCommGroup K] [Fintype G] [Fintype K]
    (φ : G →+ K) (hφ : Function.Surjective φ) : AuxNs234 φ := by
  intro c
  obtain ⟨a₀, rfl⟩ := hφ c
  have e1 : {a // φ a = φ a₀} ≃ φ.ker :=
    { toFun := fun a => ⟨a.1 - a₀, by simp [AddMonoidHom.mem_ker, a.2]⟩
      invFun := fun k => ⟨k.1 + a₀, by
        have hk : φ k.1 = 0 := k.2
        simp [hk]⟩
      left_inv := fun a => by simp
      right_inv := fun k => by simp }
  have e2 := (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
  rw [Nat.card_congr e1, ← Nat.card_eq_fintype_card (α := K), ← Nat.card_congr e2, mul_comm,
    ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_eq_fintype_card]

theorem aux_surjective_lem_13 (π : Pl) {Q : σ → ℕ} :
    Function.Surjective fun (x : Box Q) (i : Fin 2) => x (auxDef_1851 e π i) := by
  classical
  intro y
  let p : σ → Prop := fun α => α ∈ Set.range (auxDef_1851 e π)
  let g : ∀ a : Subtype p, ZMod (Q a) :=
    Equiv.piCongrLeft (fun b : Subtype p => ZMod (Q b)) (Equiv.ofInjective _ (aux_injective_lem_196 e π)) y
  refine ⟨(Equiv.piEquivPiSubtypeProd p (fun α => ZMod (Q α))).symm (g, 0), ?_⟩
  funext i
  have hi : p (auxDef_1851 e π i) := ⟨i, rfl⟩
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hi, g]
  exact Equiv.piCongrLeft_apply_apply (fun b : Subtype p => ZMod (Q b))
    (Equiv.ofInjective _ (aux_injective_lem_196 e π)) y i

theorem aux_lem_33160 {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] {B' : aux_sym_1797 → Box Q} {Z : aux_sym_1797 → Box N}
    (h : AuxNs2909 (aux_sym_352 B' Z)) (π : Pl) :
    AuxNs2909 (aux_sym_352 (fun o i => B' o (auxDef_1851 e π i)) (fun o i => Z o (auxDef_1851 e π i))) := by
  let φ : Box Q × Box N →+ (∀ i : Fin 2, ZMod (Q (auxDef_1851 e π i))) × (∀ i : Fin 2, ZMod (N (auxDef_1851 e π i))) :=
    { toFun := fun x => (fun i => x.1 (auxDef_1851 e π i), fun i => x.2 (auxDef_1851 e π i))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := aux_surjective_lem_13 e π (Q := Q) y.1
    obtain ⟨b, hb⟩ := aux_surjective_lem_13 e π (Q := N) y.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  exact AuxNs207.aux_lem_24513 (aux_lem_9671 φ hφ) _ h

end aux_sym_10207.AuxNs124.AuxNs4137
