module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberField46
public import Proofs.Measure.MeasureGaloisNumberFieldLe271
public import Proofs.Measure.MeasureGaloisNumberFieldLe157
public import Proofs.Measure.MeasureGaloisNumberField160
public import Proofs.Measure.MeasureGaloisNumberFieldLe34
public import Proofs.Measure.MeasureGaloisNumberFieldLe258

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_4202 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (a s : aux_sym_4209 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → aux_sym_4209.aux_sym_7508 E.g m a → aux_sym_4209.aux_sym_7508 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s →
      E.AuxNs2658 m r (E.Z ^ k)⁻¹ a := by
  intro k
  obtain ⟨k₁, c₁, aux_sym_3246⟩ := aux_le_lem_16 (L := L) k
  obtain ⟨k₂, c₂, aux_sym_9899⟩ := aux_sym_4734 (L := L) 0 k₁
  obtain ⟨k₃, c₃, h_step_9445⟩ := AuxNs6675.aux_sym_5421 (L := L) k₂
  obtain ⟨c₄, h_step_42453⟩ := AuxNs6675.aux_sym_3679 (L := L) k₂
  obtain ⟨h_step_17870, hframe⟩ := AuxNs6675.aux_sym_288 (L := L)
  obtain ⟨c₆, h_step_34073⟩ := AuxNs6675.aux_sym_10919 (L := L)
  refine ⟨k₃, max c₁ (max c₂ (max c₃ (max c₄ (max h_step_17870 c₆)))), ?_⟩
  intro E hE m r a s hm h_step_38147 hmn ha hs hr hle h_step_31698
  have h₁ : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  have h₂ : E.AuxNs149 c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h₃ : E.AuxNs149 c₃ := hE.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h₄ : E.AuxNs149 c₄ := hE.mono ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _))
  have h₅ : E.AuxNs149 h_step_17870 := hE.mono (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))
  have h₆ : E.AuxNs149 c₆ := hE.mono (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _))
  refine aux_sym_3246 E h₁ m r a hm h_step_38147 hmn ha hr ?_
  intro h_step_51285
  obtain ⟨D, D₁, D₂, A₁, A₂, W, Ê, H₁, H₂, hU, hA₁, hA₂, h_step_34111, h_step_43782, hD, h_step_15989, h_step_18629, h_step_36238, h_step_39151, h_step_38965, h_step_29594,
    h_step_12649⟩ := hframe E h₅ m r a hm h_step_38147 hmn ha hr h_step_51285
  have aux_sym_6822 : E.AuxNs2627 m s E.top := (h_step_34073 E h₆ m r s hm h_step_38147 hmn hs hr h_step_51285).1
  have hcard : (Fintype.card Unit : ℝ) ≤ E.Z ^ (0 : ℕ) := by simp
  exact aux_sym_9899 E h₂ m r a (fun _ : Unit => s) (fun _ => E.top) (fun _ => D) Ê H₁ H₂ A₁ A₂
    (E.aux_sym_74 a (E.auxDef_6353 E.υ) W ⊞₂ E.aux_sym_74 s E.top D) hcard hm h_step_38147 hmn ha hr (fun _ => aux_sym_6822) hU hA₁ hA₂ h_step_34111 h_step_43782
    (h_step_42453 E h₄ m r a s hm h_step_38147 hmn ha hs hr h_step_51285 D W h_step_15989)
    (h_step_9445 E h₃ m r a s hm h_step_38147 hmn ha hs hr hle h_step_31698 h_step_51285 D D₁ A₁ W hD h_step_18629 hA₁ h_step_39151 h_step_29594)
    (h_step_9445 E h₃ m r a s hm h_step_38147 hmn ha hs hr hle h_step_31698 h_step_51285 D D₂ A₂ W hD h_step_36238 hA₂ h_step_38965 h_step_12649) h_step_51285

end aux_sym_10207.AuxNs3964

end
