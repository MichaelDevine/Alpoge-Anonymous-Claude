import Proofs.Derivation.DerivationMatrixDet29
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_3919 : AuxNs2456 := by
  intro hA L Ω V _ _ _ _ _ t hb ν W f ψ hν hf hψ hle
  have aux_sym_3102 := hA.mean L Ω t hb
  have hon : ∀ b : aux_sym_3292 L t, AuxNs3290 b.1 (fun c : Ω => b.1 c) (fun _ : Fin 1 => (1 : Ω)) := fun b a => by simp
  have aux_sym_2720 : Submodule.span Ω (Set.range fun _ : Fin 1 => (1 : Ω)) = ⊤ := by simp
  have aux_sym_5150 : AuxNs1126 (fun (b : aux_sym_3292 L t) (c : Ω) => b.1 c) ⊤ :=
    ⟨fun b => ⟨1, _, aux_sym_2720, hon b⟩, AuxNs345.aux_decl_417, 1, _, aux_sym_2720, fun γ b b' h a => by simpa using h (a 0),
      1, one_ne_zero, fun b _ => hon b⟩
  have hl : (fun b => aux_sym_6360 ⟨Real.exp (ψ b), (Real.exp_pos _).le⟩) = (-1 : ℝ) • ψ := by
    funext b
    change -Real.log (Real.exp (ψ b)) = -1 * ψ b
    rw [Real.log_exp, neg_one_mul]
  have h := (hA.degree L Ω t hb V Ω Ω).map_le ν (fun b c => b.1 c) f W
    (fun b => ⟨Real.exp (ψ b), (Real.exp_pos _).le⟩) hν (hf ▸ aux_sym_5150) (fun b => Real.exp_pos _)
    (hl ▸ aux_sym_3102.map₂ (fun u _ => -1 * u) ψ ψ (by simp) hψ hψ) fun b v aux_sym_6589 => hle b v aux_sym_6589
  have h1 := ((hA.degree L Ω t hb Ω Ω Ω).line _ ⊤ 1 aux_sym_5150 trivial one_ne_zero).2
  have h2 : aux_sym_6081 (fun (b : aux_sym_3292 L t) (c : Ω) => b.1 c) 1 = 0 := (aux_sym_3102.product 1 one_ne_zero).2
  rw [show (Ω ∙ (1 : Ω)) = ⊤ by simp, h2] at h1
  rw [hf, h1, hl, aux_sym_3102.fld_1035.smul _ _ hψ] at h
  simp only [finrank_top, finrank_self, Nat.cast_one] at h
  linarith

end aux_sym_5167.AuxNs6291.AuxNs3879
