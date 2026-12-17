module

public import Proofs.Measure.MeasureGaloisNumberField146
public import Proofs.General.AuxLemmas1446

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs54
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def zmodFinsetOptionDef {D μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) (v : ∀ i, aux_sym_8728 D (q i)) :
    ∀ i, aux_sym_8728 D (q i)
  | none => v none
  | some k => if k ∈ S then v (some k) + fun j => (((v none j).val : ℕ) : ZMod (q (some k))) else v (some k)

def zmodFinsetOptionDef_2 {D μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) (v : ∀ i, aux_sym_8728 D (q i)) :
    ∀ i, aux_sym_8728 D (q i)
  | none => v none
  | some k => if k ∈ S then v (some k) - fun j => (((v none j).val : ℕ) : ZMod (q (some k))) else v (some k)

def finsetOptionDef_10 (D : Type) {μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) :
    (∀ i, aux_sym_8728 D (q i)) ≃ (∀ i, aux_sym_8728 D (q i)) where
  toFun := zmodFinsetOptionDef S q
  invFun := zmodFinsetOptionDef_2 S q
  left_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => by_cases hk : k ∈ S <;> simp [zmodFinsetOptionDef, zmodFinsetOptionDef_2, hk]
  right_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => by_cases hk : k ∈ S <;> simp [zmodFinsetOptionDef, zmodFinsetOptionDef_2, hk]

theorem finset_lem_40 (E : AuxNs3964 L) {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} (a : ν → aux_sym_4209 L)
    (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (hF : ∀ i, E.AuxNs2627 m (a i) (q i))
    (hU : E.auxDef_4480 X) : aux_sym_7945.AuxNs3828 Finset.univ fun i => E.ℛ.aux_sym_3555 (a i) (q i) (X i) := by
  have := E.w.aux_lem_6289
  obtain ⟨h_step_54534, h_step_23585⟩ := (aux_iff_lem_1763 (E := fun i => X i)).1 hU
  have hN : ∀ i, AuxNs3846 (E.ℛ.aux_sym_3555 (a i) (q i) (X i)) ∧ aux_sym_34 (X i) (E.ℛ.aux_sym_3555 (a i) (q i) (X i)) := fun i =>
    ⟨E.ℛ.aux_sym_3123 _ (AuxNs2492.aux_lem_33213 E (hF i)) (hF i).2.2.2.2 (h_step_54534 i),
      E.ℛ.fix _ (AuxNs2492.aux_lem_33213 E (hF i)) (hF i).2.2.2.2 (h_step_54534 i)⟩
  let Z : ν → aux_sym_1797 → (Σ i, aux_sym_8728 E.w.D (q i)) := fun i ω => ⟨i, X i ω⟩
  have hfix : ∀ i, aux_sym_34 (Z i) (E.ℛ.aux_sym_3555 (a i) (q i) (X i)) := by
    intro i g hg
    apply (hN i).2 g
    funext ω
    have h1 := congrFun hg ω
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have h_step_29347 : AuxNs2970 fun i : (Finset.univ : Finset ν) => X i.1 := by
    refine ⟨fun i => h_step_23585.1 i.1, fun cc => ?_⟩
    have h1 := h_step_23585.2 (fun i => cc ⟨i, Finset.mem_univ i⟩)
    have e1 : (fun ω => ∀ α : (Finset.univ : Finset ν), X α.1 ω = cc α) =
        fun ω => ∀ i, X i ω = cc ⟨i, Finset.mem_univ i⟩ := by
      funext ω
      exact propext ⟨fun h i => h ⟨i, Finset.mem_univ i⟩, fun h α => h α.1⟩
    rw [e1, h1]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i))
      (fun α => aux_sym_297 fun ω => X α.1 ω = cc α) _ (fun α => rfl)).symm
  have aux_sym_5944 : AuxNs2970 fun i : (Finset.univ : Finset ν) => Z i :=
    aux_sym_9833.aux_lem_30452 h_step_29347 (fun α x => (⟨α.1, x⟩ : Σ i, aux_sym_8728 E.w.D (q i)))
  exact aux_sym_7945.aux_lem_18019 aux_sym_5944 (fun i _ => ⟨(hN i).1, hfix i⟩)

end aux_sym_10207.AuxNs3964.MeasureGaloisNs54

end
