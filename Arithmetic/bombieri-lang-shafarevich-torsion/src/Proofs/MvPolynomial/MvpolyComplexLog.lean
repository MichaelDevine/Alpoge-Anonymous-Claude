import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyComplexComputableNeZero
set_option autoImplicit false

noncomputable section
open aux_sym_4970.AuxStruct245 MvPolynomial
namespace aux_sym_7646.E
def AuxNs716.mk (v : ℕ → ℕ) (t : ℕ → ℂ) : AuxStruct249 := ⟨v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, fun j => aux_decl_339 fun w => AuxNs716.aux_sym_3555 (v 0) (v 1) (v 2) (v 8) t (.inl (j, w)),
  fun i => AuxNs716.aux_sym_3555 (v 0) (v 1) (v 2) (v 8) t (.inr (.inl i)), fun i j => AuxNs716.aux_sym_3555 (v 0) (v 1) (v 2) (v 8) t (.inr (.inr (i, j)))⟩
open AuxNs716 in
theorem aux_lem_9185 : LogStruct8 → AuxNs255 := by
  intro f P aux_sym_6762 co E hE
  obtain ⟨L⟩ := f.log
  obtain ⟨G, cG, h⟩ := computable_le_lem_5 L f.toAuxStruct41 f.aux_sym_2551 (fun v t => P (mk v t)) (fun Γ v k E aux_sym_6589 hk hE =>
    have q := aux_lem_579 f.toAuxStruct41 Γ (v · 0) (v · 1) (v · 2) (v · 8) (aux_sym_6589 0) (aux_sym_6589 2)
    aux_sym_6762 Γ (fun a => mk (v a) (Γ.arr a)) k (aux_sym_6589 1) (aux_sym_6589 2) (aux_sym_6589 3) (aux_sym_6589 4) (aux_sym_6589 5) (aux_sym_6589 6) (aux_sym_6589 7) (aux_sym_6589 8) hk q.1 q.2.1 q.2.2 E hE) (fun v t => co _) hE 9
  refine ⟨G, cG, fun σ ⟨s, N, n, d, a, b, e, T, F, y, g⟩ ⟨l, dg⟩ => ?_⟩
  dsimp only at l dg
  obtain ⟨v, q, k⟩ := h σ (fun i => [σ, s, N, n, d, a, b, e, T].getD i 0) fun i => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp <;> omega
  have e0 : v 0 = σ := q 0 (by omega)
  have e1 : v 1 = s := q 1 (by omega)
  have e2 : v 2 = N := q 2 (by omega)
  have aux_sym_7858 : v 3 = n := q 3 (by omega)
  have aux_sym_755 : v 4 = d := q 4 (by omega)
  have aux_sym_6595 : v 5 = a := q 5 (by omega)
  have aux_sym_8197 : v 6 = b := q 6 (by omega)
  have h_step_33036 : v 7 = e := q 7 (by omega)
  have aux_sym_8291 : v 8 = T := q 8 (by omega)
  clear q l
  subst e0 e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595 aux_sym_8197 h_step_33036 aux_sym_8291
  obtain ⟨t, rfl, rfl, rfl⟩ := aux_sym_1139 L f.toAuxStruct41 F dg y g
  exact k t
end aux_sym_7646.E
