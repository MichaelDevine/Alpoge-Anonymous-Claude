import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.MvPolynomial.MvpolyMatrixDetDefs5

set_option autoImplicit false
namespace AuxNs2186.AuxNs2488
open Filter aux_sym_4033.aux_sym_7037

theorem aux_sym_6591 : AuxNs2186.auxDef_12418 := by
  intro E K _ _ Ω _ _ h aux_sym_6360 b m p c τ u f ⟨p0, p1, p2, aux_sym_838, fr, aux_sym_1305, t0, v, r, aux_sym_3836⟩
  classical
  obtain ⟨ψ, a⟩ := filter_finset_exists_of_alg_hom_lem h
  obtain ⟨S, ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922⟩, z, o, h_step_35026, aux_sym_1366⟩ := (((a.aux_decl_202 fr).and ((a.aux_sym_82 aux_sym_1305).and ((eventually_all.2 fun i => a.aux_sym_82 (t0 i)).and
    ((eventually_all.2 fun j => (a.aux_sym_82 (r j).1).and (a.aux_sym_211 (u j) (v j))).and ((eventually_all.2 fun j => eventually_all.2 fun i => a.aux_sym_196 ((r j).2 i)).and
      (a.aux_sym_5928 aux_sym_3836)))))).and (a.aux_sym_256.and (a.aux_sym_62.and ((eventually_all.2 fun j => (a.aux_decl_448 (aux_sym_211 (u j) (v j) ^ m) f).and (a.pow (aux_sym_211 (u j) (v j)) m)).and
        (eventually_all.2 fun j => eventually_all.2 fun k => a.aux_sym_7269 (aux_sym_211 (u j) (v j) ^ m / f) τ (u j) 1 k))))).exists
  refine aux_sym_6360 b m p c (fun i => ψ S (τ i)) (fun j i => ψ S (u j i)) (ψ S f) ⟨p0, p1, p2, aux_sym_838, aux_sym_1323, aux_sym_1492, aux_sym_4257, fun j i i' => ψ S (v j i i'),
    fun j => ⟨(aux_sym_9620 j).2 ▸ (aux_sym_9620 j).1, aux_sym_4065 j⟩, ?_⟩
  simp only [aux_sym_1366, z, o, fun j => (h_step_35026 j).1, fun j => (h_step_35026 j).2, fun j => (aux_sym_9620 j).2] at aux_sym_3922
  exact aux_sym_3922

end AuxNs2186.AuxNs2488
