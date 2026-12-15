import Proofs.PolynomialRings.GCoreArithmeticNs2390
import Proofs.PolynomialRings.PolynomialRingsNs1990MatrixLinearEq

noncomputable section

open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.GeneralTypeCase MatrixLinearNs2160.MatrixLinearNs718.J

namespace ProjectiveVarieties.G

namespace AbelianHeightsNs94

variable {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {x : Fin N → R} {O : ValuationSubring R} {a : R}

theorem matrix_linear_ne_zero_of_matrix_lem_2 (h : a ∈ Local2 K x O) : x ≠ 0 := by
  obtain ⟨-, -, -, l, -, -, n, -⟩ := h
  exact Function.ne_iff.2 ⟨l, n⟩

theorem core_arithmetic_eq_lem_236 (matrix_linear_eq_lem_6526 : CoreArithmeticNs2030) (o : Over K O) (h : a ∈ Local2 K x O) : a ∈ O := by
  obtain ⟨B, e, d, -⟩ := matrix_linear_eq_lem_6526 N K R x O (matrix_linear_ne_zero_of_matrix_lem_2 h) o
  rw [← e] at h
  exact (d a h).1

theorem polynomial_rings_iff_lem_218 {z : Fin n → R} {D : Fin n → Derivation K R R} (fg : (⊤ : IntermediateField K R).FG)
    (tb : IsTranscendenceBasis K z) (du : (Matrix.of fun i j => D i (z j)) = 1) : UniformBounds.ArtinGaloisNs1316 z D :=
  ⟨fg, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩

end AbelianHeightsNs94

open PolynomialRingsNs1990 AbelianHeightsNs94 in
theorem polynomial_rings_eq_lem_6912 : PolynomialRingsStruct178 → CoreArithmeticNs2030 → IsMvpolyPolyPropPred138 → IsValLePred4 := by
  intro o matrix_linear_eq_lem_6526 matrix_deriv_coeff_eq_lem N n K R _ _ _ _ x z D O v f matrix_linear_eventually_lem_124 N' r x' ψ u u' ⟨z', D', m, tb, du, m0, polynomial_rings_eq_lem_3886, ge⟩ ch hu
  have f' := polynomial_rings_iff_lem_218 f.fg tb du
  have e := ((o.matrixLinearDef_1116 K R f.fg (Fin n) z' tb).2 z D f).2 D' f'
  obtain ⟨⟨u₀, c₀, h₀⟩, -⟩ := matrix_deriv_coeff_eq_lem N n K R x z' D' O v f' matrix_linear_eventually_lem_124
  obtain ⟨i, hi⟩ := ge O matrix_linear_eventually_lem_124
  have k : O.valuation (IsDerivExistsPred14 D' u') ^ m ≤ O.valuation (IsDerivExistsPred14 D' u₀) ^ m := (hi u' hu).trans
    (((val_iff_lem_160 (pow_ne_zero m c₀.2.1)).1 (core_arithmetic_eq_lem_236 matrix_linear_eq_lem_6526 matrix_linear_eventually_lem_124 (h₀ m _ (polynomial_rings_eq_lem_3886 i)))).trans_eq (map_pow _ _ _))
  refine le_trans ?_ (ch.2.2 u₀ c₀.1)
  rw [e u', e u₀, map_mul, map_mul]
  exact mul_le_mul' le_rfl (matrix_linear_exists_of_poly_lem m0 k)

end ProjectiveVarieties.G
