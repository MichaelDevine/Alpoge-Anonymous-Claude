import Proofs.MvPolynomial.MvpolyMatrixDet128
import Proofs.MvPolynomial.MvpolyPolySubmoduleNe

set_option autoImplicit false

open MvPolynomial Topology aux_sym_4033

namespace aux_sym_7646

theorem aux_lem_15807 : AuxNs1114 → AuxStruct121 → auxDef_3593 := by
  intro aux_sym_5969 aux_sym_7565 N c G κ x f g y h0 h1 hy h2
  obtain ⟨σ, hσ, h3⟩ := aux_sym_7565 N c G κ x h0 h1
  obtain ⟨aux_sym_7167, aux_sym_4350⟩ := aux_sym_5969 N c ℂ G κ x h0 h1
  obtain ⟨h, n, m⟩ := aux_sym_4350 (gen G ⊔ Ideal.span {g}) f fun r => by
    obtain ⟨p, hp⟩ := AuxNs222.aux_decl_174 hy (r + 1)
    obtain ⟨q, hq, hm⟩ := aux_sym_7167 (f - g * p) (r + 1)
    obtain rfl := AuxNs222.eq_zero_of_complex_lem_150 hσ (h3.self_of_nhds.2.2 h0) (h3.mono fun _ u => ⟨u.1, u.2.1⟩) h2 hp hq hm
    rw [map_zero, sub_zero] at hm
    rw [← sub_add_cancel f (g * p)]
    exact add_mem (SetLike.le_def.1 (sup_le_sup le_sup_left (Ideal.pow_le_pow_right r.le_succ)) hm)
      (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g))))
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 m
  obtain ⟨f', rfl⟩ := Ideal.mem_span_singleton'.1 hb
  exact ⟨h, f', n, by rwa [← e, add_sub_cancel_right]⟩

end aux_sym_7646
