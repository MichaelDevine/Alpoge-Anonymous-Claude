import Proofs.Matrix.MatrixSubmoduleIdealEq4
import Proofs.Matrix.MatrixRingHomFinset2

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_6390
theorem aux_sym_5846 (aux_sym_7314 : aux_sym_4504.auxDef_6781) : auxDef_12031 := fun s => by
  obtain ⟨c, -, hc⟩ := aux_sym_4504.aux_sym_6424.aux_decl_173 s.hH.1
  refine (AuxNs5168.aux_sym_4392 aux_sym_7314 s c).imp fun _ h => ⟨h.1, fun p e a b O _ j φ N Z u G' Γ ⟨P, M, L, _⟩ z hu aux_sym_1945 hs q => ?_⟩
  obtain ⟨c1, hp, -, -, -, hμ, co, -⟩ := h.2 p e a b
  subst a
  obtain ⟨Γ₀, w, k, up, e1, aux_sym_5336, e2⟩ := AuxNs5168.aux_sym_27 ((hc p _ hp c1 hμ).2 O _ P.2 (Ideal.mem_span_singleton_self _)) P z hu hs q
  obtain ⟨E, rfl⟩ := AuxNs5168.aux_iff_lem_1207.1 aux_sym_1945
  obtain ⟨x, hx, g, hg, aux_sym_7858⟩ := co O j φ N Γ₀ w P M L up (AuxNs5168.aux_iff_lem_1207.2 ⟨-((p : O) ^ (2 * N + 1) • (Γ₀.map φ * E)), by
    rw [← e1, mul_add, mul_one, mul_smul_comm, smul_neg, smul_smul, ← pow_add, show 2 * N + (2 * N + 1) = 4 * N + 1 by ring,
      add_neg_cancel_right]⟩)
  exact ⟨x, hx, _, AuxNs5168.aux_sym_2164 aux_sym_5336.1 hg, by rw [e2, aux_sym_7858, mul_assoc]⟩
end aux_sym_6671.aux_sym_6390
