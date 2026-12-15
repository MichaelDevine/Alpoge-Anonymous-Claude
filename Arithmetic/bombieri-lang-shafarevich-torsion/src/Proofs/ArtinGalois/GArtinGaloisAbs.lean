import Proofs.PolynomialRings.GMatrixLinearNe

noncomputable section

open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.GeneralTypeCase MatrixLinearNs2160.MatrixLinearNs718.J

namespace ProjectiveVarieties.G

theorem CoreArithmeticNs3086.artin_galois_prop_of_abs_lem {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {x : Fin N → R}
    (h : IntermediateField.adjoin K {w | ∃ i j, w = x i / x j} = ⊤) : (⊤ : IntermediateField K R).FG :=
  h ▸ IntermediateField.fg_adjoin_of_finite ((Set.finite_range fun q : Fin N × Fin N => x q.1 / x q.2).subset
    fun _ ⟨i, j, e⟩ => ⟨(i, j), e.symm⟩)

open PolynomialRingsNs1990 AbelianHeightsNs94 in
theorem artin_galois_eq_lem_3460 : PolynomialRingsStruct178 → CoreArithmeticNs2030 → IsMvpolyPolyPropPred138 → IsValLePred4 → IsPolynomialRingsEqPred1116 := by
  intro _ matrix_linear_eq_lem_6526 matrix_deriv_coeff_eq_lem cr N n r r' K R _ _ _ _ x x' ψ ψ' v v' g ⟨z, D, m, tb, du, m0, polynomial_rings_eq_lem_3886, ge⟩ matrix_linear_le_lem_2338 O matrix_linear_eventually_lem_124
  have f := polynomial_rings_iff_lem_218 (CoreArithmeticNs3086.artin_galois_prop_of_abs_lem v.choose_spec.choose_spec.2.2.2) tb du
  obtain ⟨⟨u, c, h⟩, -⟩ := matrix_deriv_coeff_eq_lem N n K R x z D O v f matrix_linear_eventually_lem_124
  obtain ⟨⟨u', c', -⟩, -⟩ := matrix_deriv_coeff_eq_lem N n K R x' z D O v' f matrix_linear_eventually_lem_124
  obtain ⟨i, hi⟩ := ge O matrix_linear_eventually_lem_124
  have ideal_zmod_eventually_lem := pow_ne_zero m c.2.1
  have k : O.valuation (IsDerivExistsPred14 D u ^ m) ≤ O.valuation (ψ' i) := ((map_pow _ _ _).trans_le
    (pow_le_pow_left' (cr N n K R x' z D O v' f matrix_linear_eventually_lem_124 N r x ψ u' u g c' c.1) m)).trans (hi u' c'.1)
  have i0 : ψ' i ≠ 0 := (Valuation.pos_iff _).1 (((Valuation.pos_iff _).2 ideal_zmod_eventually_lem).trans_le k)
  obtain ⟨B, e, d, -⟩ := matrix_linear_eq_lem_6526 N K R x O (matrix_linear_ne_zero_of_matrix_lem_2 (h m _ (polynomial_rings_eq_lem_3886 i))) matrix_linear_eventually_lem_124
  obtain ⟨B', e', -, -, le⟩ := matrix_linear_eq_lem_6526 r' K R ψ' O (Function.ne_iff.2 ⟨i, i0⟩) matrix_linear_eventually_lem_124
  have a : ∀ j, ψ' j / IsDerivExistsPred14 D u ^ m ∈ B := fun j => by
    have := h m _ (polynomial_rings_eq_lem_3886 j)
    rwa [← e] at this
  rw [matrix_linear_le_lem_2338 O matrix_linear_eventually_lem_124, ← e, ← e']
  refine (le i i0).2 B d fun j => ?_
  rw [← div_div_div_cancel_right₀ ideal_zmod_eventually_lem, div_eq_mul_inv]
  exact B.mul_mem (a j) ((d _ (a i)).2 ((val_iff_lem_404 ideal_zmod_eventually_lem).2 (((val_iff_lem_160 ideal_zmod_eventually_lem).1 (d _ (a i)).1).antisymm k)))

end ProjectiveVarieties.G
