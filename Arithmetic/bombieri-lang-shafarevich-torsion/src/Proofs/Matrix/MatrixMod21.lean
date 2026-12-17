import Proofs.General.AuxDefs4
import Proofs.Derivation.DerivationMvpolyPoly7

set_option autoImplicit false

theorem aux_sym_7646.aux_lem_14212 : aux_sym_7646.AuxStruct3 → aux_sym_7646.AuxStruct32 → aux_sym_7646.auxDef_8291 → aux_sym_7646.auxDef_13400 → aux_sym_7646.derivationDef_26 → aux_sym_7646.aux_sym_8435 := by
  intro _ _ ha fn aux_sym_3644 k L _ _ _ _ B _ fg σ _ _ D m g hD hg
  refine aux_sym_7646.DerivationMvpolyNs28.aux_sym_5811 B fg (fn k L B fg) g fun _ _ _ => ha (integralClosure B L) L g fun O aux_sym_3308 h => ?_
  obtain ⟨u, h1, h2⟩ := hg O ⟨aux_sym_3308, (aux_sym_7646.DerivationMvpolyNs28.aux_decl_367 B 0 (fun _ _ => isIntegral_zero) O h).1⟩
  have j : AuxNs5267.aux_sym_2504.J.aux_sym_7980 D u ∈ O := by
    rw [AuxNs5267.aux_sym_2504.J.aux_sym_7980, Matrix.det_apply']
    exact sum_mem fun τ _ => mul_mem (intCast_mem O _) (prod_mem fun i _ =>
      (aux_sym_7646.DerivationMvpolyNs28.aux_decl_367 B (D (τ i)) (aux_sym_3644 k L B fg _ (hD _)) O h).2 _ (h1 i))
  rw [one_mul] at h2
  exact (O.valuation_le_one_iff g).1 (h2.trans (pow_le_one' ((O.valuation_le_one_iff _).2 j) m))
