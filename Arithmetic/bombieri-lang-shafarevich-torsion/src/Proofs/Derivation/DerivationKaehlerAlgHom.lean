module
public import Proofs.Derivation.DerivationKaehlerMvpoly5

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

theorem aux_lem_25478 : derivationKaehlerSumDef := by
  intro B S _ _ _ g e
  refine ⟨fun a => (e.coord a).compDer (KaehlerDifferential.D B S), fun v => ?_, ?_, ?_⟩
  · exact (e.sum_repr _).symm
  · intro a m u v he b
    have h := congrArg (e.coord b) he
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, map_sum, map_smul,
      smul_eq_mul] at h
    change ∑ i, u i * e.repr (KaehlerDifferential.D B S (v i)) b = _
    rw [← h, Finsupp.single_apply]
  · intro s hs a v aux_sym_6589
    induction aux_sym_6589 using Algebra.adjoin_induction with
    | mem v aux_sym_6589 => exact hs v aux_sym_6589 a
    | algebraMap r => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

end aux_sym_5167.aux_sym_6953.AuxNs60
