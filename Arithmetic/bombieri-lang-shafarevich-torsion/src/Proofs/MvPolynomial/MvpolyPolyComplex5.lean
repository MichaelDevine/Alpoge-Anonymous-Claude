import Proofs.Derivation.DerivationMvpolyMatrix23
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe4

set_option autoImplicit false
namespace aux_sym_7646
open MvPolynomial aux_sym_5167 aux_sym_5167.AuxNs5459

theorem aux_lem_24447 : auxDef_868 → mvpolyPolyComplexDef_7 → idealComplexNormDef := by
  intro aux_sym_5928 aux_sym_6909 N P u y B k pr h_step_36518 aux_sym_5811 aux_sym_8744
  obtain ⟨K, _, _, π, aux_sym_4428, fr⟩ := AuxNs5979.field P pr
  obtain ⟨n, ξ, h_step_9542⟩ := AuxNs5979.aux_decl_210 fr
  obtain ⟨x, x0, x1, aux_sym_9368⟩ := AuxNs5979.aux_decl_200 fr
  obtain ⟨t, Δ, Z, ⟨hd, ⟨Q, hQ, -, aux_sym_3308⟩, -⟩, hS⟩ := aux_sym_5928 ℂ K (Option (Fin N)) n ξ (fun o => o.elim (π u)⁻¹ fun i => π (X i))
    ⟨⟨N, x, x0, x1, aux_sym_9368⟩⟩ h_step_9542
  choose S hS using hS
  have hd' : Δ = Z.aux_sym_8326 := (hd.trans (map_id Δ)).symm
  have hQ' : Q = Z.eqn := (hQ.trans (Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (map_id _))).symm
  subst hd' hQ'
  obtain ⟨h, h1, h2, h3⟩ := AuxNs5979.aux_sym_216 fr (W := Z.aux_sym_8060) (Ω := {x | (∀ f ∈ P, eval x f = 0) ∧ eval x u ≠ 0}) Z.monic ((map_ne_zero_iff _ h_step_9542.1).2 Z.aux_sym_2307) aux_sym_3308
    (fun z => h_step_36518 ((aux_sym_4428 u).1 z)) (fun i => hS (some i)) (hS none) (fun _ => Iff.rfl) (fun x a b => ⟨fun f m => a f ((aux_sym_4428 f).2 m), b⟩) aux_sym_5811
    fun x m => aux_sym_8744 x m.1 m.2
  obtain ⟨e, he⟩ := aux_sym_6909 n Z
  obtain ⟨F, -, hF⟩ := he h (fun U σ s => h1 U σ s.2.1 s.2.2) h2
  obtain ⟨f, g, aux_sym_6713, H⟩ := h3 F e hF
  exact ⟨f, g, fun m => aux_sym_6713 ((aux_sym_4428 g).2 m), fun z hz => H z fun f a => hz f ((aux_sym_4428 f).1 a)⟩

end aux_sym_7646
