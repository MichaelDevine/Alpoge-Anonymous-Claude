import Proofs.SchemesCurves.ArtinGaloisNs880SchemesCurvesStruct138
import Proofs.ArtinGalois.CoreArithmeticNs1734CoeffExists34
import Proofs.SchemesCurves.CoreArithmeticNs1734CoprimeEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs880.A
open IntermediateField Matrix
variable {p : ℕ} [Fact p.Prime]

theorem deriv_val_exists_of_mvpoly_poly_lem (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ F : Subfield ℂ, ζ ∈ F → ∀ a ∈ K, a ∈ F := by
  obtain ⟨z, hz⟩ := Field.exists_primitive_element ℚ K
  refine ⟨z, (Algebra.IsAlgebraic.isAlgebraic z).algHom K.val, fun F h a ha => ?_⟩
  have le : ℚ⟮z⟯ ≤ (F.comap K.val.toRingHom).toIntermediateField fun q => by
      show ((algebraMap ℚ K q : K) : ℂ) ∈ F
      simp := adjoin_simple_le_iff.2 h
  exact le (hz ▸ mem_top : (⟨a, ha⟩ : K) ∈ ℚ⟮z⟯)
theorem artin_galois_eq_lem_62 (u u' : CoreArithmeticNs3786 p) (s : ℂ →+* ℂ) (h : ∀ a, u'.v.ν (s a) = u.v.ν a) (b : ℚ_[p]) : s (u.j b) = u'.j b := by
  rw [← sub_eq_zero, ← u'.v.ν.eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (u'.v.ν.nonneg _)
  obtain ⟨q, hq⟩ := Padic.rat_dense p b (half_pos e)
  have : s (u.j b) - u'.j b = s (u.j (b - q)) - u'.j (b - q) := by simp
  have t := u'.v.ν.sub_le_add (s (u.j (b - q))) (u'.j (b - q))
  rw [h, (u.hj _).2, (u'.hj _).2] at t
  rw [this]; linarith
theorem core_arithmetic_le_lem_36 {u : CoreArithmeticNs3786 p} {w : CoreArithmeticNs3762.CoreArithmeticNs226 p} (e : PolynomialRingsNs922 u w) {x : ℂ} : w.V.valuation x < 1 ↔ u.v.ν x < 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ ((Valuation.pos_iff _).2 h), ← inv_le_one₀ (u.v.ν.pos h), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e]
theorem tendsto_eq_lem_400 (polynomial_rings_eq_lem_6198 : IsMatrixLinearEqPred2020) {u : CoreArithmeticNs3786 p} {w : CoreArithmeticNs3762.CoreArithmeticNs226 p} (e : PolynomialRingsNs922 u w) : IsAdicComplete (Ideal.span {(p : w.V)}) w.V := by
  obtain ⟨w', e', c⟩ := (polynomial_rings_eq_lem_6198.2.1 p u).2
  have : w'.V = w.V := ValuationSubring.ext _ _ fun x => (e' x).trans (e x).symm
  exact this ▸ c
theorem poly_eq_of_mvpoly_lem_166 {D : PolynomialRingsNs280} (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (D := D) (D' := D) 1 y = y := by
  rw [CoreArithmeticNs3762.mvpoly_poly_eq_lem_4, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem schemes_curves_mem_lem_272 (D : PolynomialRingsNs280) : CoreArithmeticNs3762.ArtinGaloisNs3002 D D 1 1 := by
  have h : D.Hom D 1 := ⟨fun x => by simp, fun y hy => by show CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 1 y ∈ _; rwa [poly_eq_of_mvpoly_lem_166]⟩
  refine ⟨one_pos, h, 1, h, mul_one _, mul_one _, fun i j => ⟨?_, ?_⟩⟩ <;> rw [one_apply] <;> split_ifs <;> simp

end PureShimura.ArtinGaloisNs880.A
