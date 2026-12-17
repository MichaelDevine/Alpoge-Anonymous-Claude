module
public import Proofs.Derivation.DerivationKaehlerMvpoly5

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open MvPolynomial AuxNs41

private lemma aux_eq_lem_8948 {B C M : Type*} [CommRing B] [LinearOrder C] [AddCommGroup M]
    [Module B M] (y : C → Module.End B M) (a : C) : finsetProdDef_20 y {a} = y a := by
  simp [finsetProdDef_20]

theorem aux_lem_14779 : mvpolyIdealAevalDef_17 := by
  intro R K C _ _ _ _ _ 𝔞 x m hx aux_sym_6589 G hG h_step_41509
  obtain ⟨N', b, -, hb⟩ := aux_sym_6589 0 (fun _ => Ideal.Quotient.mk 𝔞 G)
    (fun _ _ => ⟨⟨G, (mem_homogeneousSubmodule m G).2 hG⟩, rfl⟩) (by
      intro J aux_sym_5952
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 aux_sym_5952
      obtain ⟨n, hn⟩ := hx.aux_sym_7359 m G hG h_step_41509 a
      refine ⟨n, ?_⟩
      simp only [aux_sym_6721, aux_eq_lem_8948, Finset.sum_singleton, Finset.filter_singleton,
        lt_self_iff_false, ite_false, Finset.card_empty, pow_zero, one_smul,
        LinearMap.pow_mulLeft, LinearMap.mulLeft_apply]
      simpa [← map_pow, ← map_mul] using (Ideal.Quotient.eq_zero_iff_mem.2 hn))
  have h := hb ∅ rfl
  simp only [finsetProdDef_20, aux_sym_6721, Finset.sum_empty] at h
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h

end aux_sym_5167.aux_sym_6953.AuxNs60
