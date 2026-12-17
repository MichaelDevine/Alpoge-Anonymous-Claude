import Proofs.Galois.GaloisIntermediateFieldNumberField17
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero
set_option autoImplicit false

open Filter

namespace aux_sym_4033.aux_sym_7037

theorem aux_lem_26087 : mvpolyEventuallyFilterDef_2 → AuxNs302 := by
  intro wd ι L _ _ _ y t
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨P, Q, h0, e⟩ := aux_sym_2246.aux_sym_10745 y h
    filter_upwards [(wd ι P 0).2.1, (wd ι Q 0).2.1] with b hP hQ
    exact ⟨_, h0, ⟨Q, hQ, rfl⟩, P, hP, e⟩
  obtain ⟨q, h0, h1⟩ := aux_sym_2246.aux_decl_326 y h
  refine ⟨?_, ?_⟩
  · filter_upwards [(wd ι 0 0).2.1, (eventually_all_finset q.support).2 fun k _ => (wd ι (q.coeff k) 0).2.1,
      eventually_gt_atTop q.natDegree] with b hz hs hb
    refine ⟨_, (aux_sym_2246.aux_sym_299 y q h0 h1 hb).1, fun k => ⟨q.coeff k, ?_, rfl⟩, (aux_sym_2246.aux_sym_299 y q h0 h1 hb).2⟩
    by_cases hk : (k : ℕ) ∈ q.support
    · exact hs k hk
    · rw [Polynomial.notMem_support_iff.1 hk]; exact hz
  · intro _ D hD
    obtain ⟨R, e, f⟩ := aux_sym_2246.opt y t q
    filter_upwards [(wd (Option ι) R 0).2.1] with b hR
    refine ⟨R, hR, e.trans h0, f ▸ h1, fun a => (aux_sym_2246.aux_decl_49 y t (D a) a (hD a) R).trans ?_⟩
    rw [e, h0, map_zero]

end aux_sym_4033.aux_sym_7037
