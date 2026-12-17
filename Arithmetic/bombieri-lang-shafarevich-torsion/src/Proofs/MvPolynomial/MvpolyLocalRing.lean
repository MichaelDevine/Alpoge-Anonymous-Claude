import Proofs.Galois.GaloisIntermediateFieldNumberField14
import Proofs.MvPolynomial.MvpolyMatrixLocalRingEqZero
set_option autoImplicit false

open MvPolynomial

namespace aux_sym_4033

theorem aux_lem_31225 : derivationMvpolyMatrixDef_4 → mvpolyCoeffDef_18 := by
  intro aux_sym_6682 n d L _ O F hF
  refine ⟨?_, fun a b m h x u v => (h x u v).imp fun j l => ((map_mul _ _ _).trans_le (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 m))).trans l,
    fun g a d3 m c lo lo' => aux_sym_3388.both O d3 hF ((aux_sym_6682 n L F).2.2.1 _ d hF) c g.inv_mul g.mul_inv m (fun x u v => (lo x u v).imp fun j l => ?_) fun x u v => (lo' x u v).imp fun j l => ?_⟩
  · rintro ⟨F₀, rfl, aux_sym_10448⟩ x u ⟨i, v⟩
    refine by_contra fun c => ?_
    have e := aux_sym_3388.aux_decl_153 O hF (fun i => ⟨x i, u i⟩) (fun j => not_le.1 fun l => c ⟨j, l⟩) i
    exact ((O.valuation_lt_one_iff ⟨x i, u i⟩).1 ((IsLocalRing.residue_eq_zero_iff _).1 (congrFun (aux_sym_10448 _ _ _ e.1 e.2) i))).ne v
  · rwa [← (aux_sym_6682 n L _).2.2.2.2.2.2.2.1, (aux_sym_6682 n L F).2.1, g.mul_inv, (aux_sym_6682 n L F).1]
  · rwa [← (aux_sym_6682 n L F).2.2.2.2.2.2.2.1]

end aux_sym_4033
