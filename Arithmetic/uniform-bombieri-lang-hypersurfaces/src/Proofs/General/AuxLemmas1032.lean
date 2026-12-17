import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.MvPolynomial.MvpolySubmoduleLinearMap15
set_option autoImplicit false

namespace AuxNs2186.AuxNs6803.W
open AuxNs2186.W ChevalleyThm.MvPolynomialC

theorem aux_sym_17 (K d : ℕ) (h : d + 1 ≤ K) (i : ℕ) : aux_sym_5701 6 (4 * i) K (numBound K (fun _ => d + 1) i) ∧ aux_sym_5701 6 (4 * i) K (degBound K (fun _ => d + 1) i) := by
  induction i with
  | zero =>
    rw [numBound_zero, degBound_zero]
    exact ⟨.aux_decl_256, .aux_decl_256⟩
  | succ i ih =>
    have a : aux_sym_5701 6 (4 * i + 1 + 1) K (numBound K (fun _ => d + 1) (i + 1)) := by
      rw [numBound_succ]
      exact (ih.1.mul ih.2).mul (.aux_decl_256 h)
    refine ⟨a.mono (by omega), ?_⟩
    rw [degBound_succ]
    exact ((a.pow a).mul (ih.2.mono (by omega))).mono (by omega)

theorem rel : AuxNs2186.W.auxDef_3761 := by
  refine ⟨fun σ => (σ + 1) * degBound ((σ + 1) ^ σ + 1 + (σ + 1)) (fun _ => σ + 2) (σ + 1), fun σ => ?_,
    fun _ _ _ _ _ _ hN X L _ _ ξ a b c h ha hb => AuxNs2186.MvpolySubmoduleNs2.aux_decl_21 hN X L ξ a b c h ha hb⟩
  have a : aux_sym_5701 (6 + 1) 4 σ ((σ + 1) ^ σ + 1 + (σ + 1)) := aux_sym_5701.add (j := 3) (.aux_decl_289 (j := 2) (.pow (j := 1) (.aux_decl_289 (j := 0) .aux_decl_256) .aux_decl_256)) (.aux_decl_289 (j := 2) .aux_decl_256)
  have b : aux_sym_5701 (6 + 1) 4 σ (4 * (σ + 1)) := aux_sym_5701.mul (j := 3) (.aux_sym_373 (j := 2)) (.aux_decl_289 (j := 2) .aux_decl_256)
  have c := aux_sym_5701.aux_decl_214 (aux_sym_17 ((σ + 1) ^ σ + 1 + (σ + 1)) (σ + 1) (Nat.add_comm 1 (σ + 1) ▸ Nat.add_le_add_right (Nat.le_add_left 1 _) (σ + 1)) (σ + 1)).2 a b
  exact (aux_sym_5701.mul (j := 6) (.aux_decl_289 (j := 5) .aux_decl_256) c).mono
end AuxNs2186.AuxNs6803.W
