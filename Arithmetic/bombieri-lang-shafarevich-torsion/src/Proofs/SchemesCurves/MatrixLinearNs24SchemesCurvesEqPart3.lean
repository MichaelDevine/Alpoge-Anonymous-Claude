module
public import Proofs.MatrixLinear.MatrixLinearNs24MvpolyPolyIdeal

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

theorem schemes_curves_eq_lem_3108 : SumStruct118 := by
  intro B S _ _ _ g e
  refine ⟨fun a => (e.coord a).compDer (KaehlerDifferential.D B S), fun v => ?_, ?_, ?_⟩
  · exact (e.sum_repr _).symm
  · intro a m u v he b
    have h := congrArg (e.coord b) he
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, map_sum, map_smul,
      smul_eq_mul] at h
    change ∑ i, u i * e.repr (KaehlerDifferential.D B S (v i)) b = _
    rw [← h, Finsupp.single_apply]
  · intro s hs a v core_arithmetic_eq_lem_15176
    induction core_arithmetic_eq_lem_15176 using Algebra.adjoin_induction with
    | mem v core_arithmetic_eq_lem_15176 => exact hs v core_arithmetic_eq_lem_15176 a
    | algebraMap r => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

end Arithmetic2.AbelianHeights.MatrixLinearNs24
