import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6
import Proofs.ZMod.ZmodNnreal

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

theorem aux_lem_20530 {Γ : Type} (g h : aux_sym_4202) (X : aux_sym_1797 → Γ) : aux_decl_574 (g * h * g⁻¹) (aux_decl_574 g X) = aux_decl_574 g (aux_decl_574 h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

theorem aux_lem_29867 : auxDef_9757 := by
  intro aux_sym_8572 A d n ι _ _ S dep F z g y e p p' m hloc hoff h_step_45126
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_19752, h_step_36607, h_step_3387, -⟩ := aux_sym_8572.var
  obtain ⟨B, hB, hP⟩ := h_step_45126
  refine ⟨B, hB, fun P h_step_42658 h_step_55255 E hE => ?_⟩
  have h_step_5022 := h_step_19752 _ (auxDef_1178 g F) (G.aux_sym_53 dep z F) _ p p' (h_step_36607 _ F E p hE hloc g) hoff
  let Φ := zmodDef_233 (dep := dep) (N := (P : ℕ) ^ n) (fun _ => 1) (fun l => ((-z l : ℤ) : ZMod ((P : ℕ) ^ n)))
  have hΦ : Function.Surjective Φ := surjective_of_zmod_lem _ _ fun _ => isUnit_one
  have hcast : ∀ ω, Φ (fun α => ((G.aux_sym_53 dep z F α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((F α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    rcases α with ⟨β, _ | _⟩
    · show (((F (β, false) + z (G.aux_sym_788.aux_sym_73 β) • F (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) +
          ((-z (G.aux_sym_788.aux_sym_73 β) : ℤ) : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) =
        ((F (β, false) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · show (1 : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) = ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P h_step_42658 h_step_55255 _ (h_step_3387 _ (G.aux_sym_53 dep z F) (fun α => aux_decl_574 g (E α)) (p + p') F Φ h_step_5022 hΦ hcast)
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := by
      refine hw _ fun β => ?_
      funext ω
      show Φ (fun α => aux_decl_574 g (E α) ((g * h * g⁻¹).1.symm ω)) β = Φ (fun α => aux_decl_574 g (E α) ω) β
      refine congrArg (fun v => Φ v β) (funext fun α => ?_)
      exact congrFun ((aux_lem_20530 g h (E α)).trans (congrArg (aux_decl_574 g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rw [show A.auxDef_6224 P (g⁻¹ • y) = g⁻¹ • A.auxDef_6224 P y from aux_sym_279.aux_lem_31005 P g⁻¹ y, _root_.dist_smul]
    exact hd

end aux_sym_5167.E.AuxStruct286
