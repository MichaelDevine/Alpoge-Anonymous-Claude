import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleExists

set_option autoImplicit false
namespace AuxNs2186.AuxNs6803
open MvPolynomial Set
theorem aux_lem_26442 (aux_sym_1643 : AuxNs2186.intermediateFieldDef_44) (aux_sym_4101 : AuxNs2186.auxDef_6595) (aux_sym_7649 : aux_sym_9017.auxDef_12162) : AuxNs2186.mvpolyComplexDef_9 := by
  intro n P ir
  obtain ⟨K, _, _, z, h, t⟩ := gen ir.prime
  obtain ⟨s, hs⟩ := aux_decl_33 ir.prime h t
  have fg : (⊤ : IntermediateField ℂ K).FG := t ▸ IntermediateField.fg_adjoin_of_finite (finite_range z)
  obtain ⟨M, x, aux_sym_3591, t', hx⟩ := aux_sym_1643 ℂ K n s hs fg
  obtain ⟨D, aux_sym_4243, -⟩ := (aux_sym_7649 ℂ K fg (Fin n) s hs).1
  have tg := fun c => aux_sym_4101 ℂ K fg (Fin n) s D aux_sym_4243 (Fin (M + 1)) _ (aux_sym_138 aux_sym_3591 t' (hx c).1) (hx c).2
  obtain ⟨A, g, f, h1, h2⟩ := aux_sym_216 ir.prime h t aux_sym_3591 t' fun c => (hx c).1
  obtain ⟨aux_sym_3389, hb⟩ := aux_sym_287 fun c => aux_sym_10583.aux_sym_407 ℂ fun i => x i / x c
  obtain ⟨aux_sym_8407, d1⟩ := Finite.exists_le fun i => (A i).totalDegree
  obtain ⟨aux_sym_6691, d2⟩ := Finite.exists_le fun o : Option (Fin (n + 1)) => (o.elim g f).totalDegree
  obtain ⟨F, aux_sym_5884, hF⟩ := hb (M + aux_sym_3389 + aux_sym_8407 + aux_sym_6691) (by omega)
  refine ⟨M + aux_sym_3389 + aux_sym_8407 + aux_sym_6691, M, by omega, A, fun o => o.elim g f, F, fun i => (d1 i).trans (by omega), fun o => (d2 o).trans (by omega), aux_sym_5884, h1,
    fun w q k => (h2 w 0 q k.1 k.2.1 k.2.2).1 rfl, fun w c q k l => (h2 w c q k.1 k.2.1 k.2.2).2 _ ((hF c).le (Ideal.subset_span ⟨l, rfl⟩)), fun c q k => ?_⟩
  obtain ⟨J, aux_sym_5952⟩ := tg c q fun G hG => (aux_decl_538 k G ((hF c).ge hG)).1
  exact ⟨J, fun w hw => aux_sym_5952 w fun G hG => (aux_decl_538 k G ((hF c).ge hG)).2 w hw⟩
end AuxNs2186.AuxNs6803
