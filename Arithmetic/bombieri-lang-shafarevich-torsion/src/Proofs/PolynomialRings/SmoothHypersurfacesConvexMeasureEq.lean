import Proofs.PolynomialRings.SmoothHypersurfacesMvpolyPolyIdeal
import Proofs.ArtinGalois.PolynomialRingsNs1130Forms

open MvPolynomial Arithmetic2 Arithmetic2.V.SchemeSetting Arithmetic2.Hyperbolic

namespace SmoothHypersurfaces

theorem PolynomialRingsNs1130.convex_measure_eq_lem_120 (polynomial_rings_eq_lem_3886 : MatrixLinearNs2330) {K : Type} [Field K] [CharZero K] {p m : ℕ} {τ : Fin p → K} {f : K} {Y : ArtinGaloisNs80 ℚ K} {Δ : WittSubspaceNs904.PolynomialRingsNs1372 Y} {j : Fin Δ.count}
    {U : ValuationSubring K → Prop} (polynomial_rings_lt_lem_158 : Δ.weight j = 0) (alt : ∀ O, Over ℚ O → U O ∨ ∃ w, Δ.MvpolyPolyStruct58 O j w ∧ O.valuation w < 1) (p0 : 0 < p)
    (ind : AlgebraicIndependent ℚ τ) (linear_recurrence_eq_lem_96 : f ≠ 0) (fr : ∀ O, Over ℚ O → ∃ ρ, Frame ℚ O {z | U O → O.valuation z = 1} τ ρ ∧ ∀ i, f * mvpoly_poly_eq_lem τ i * ρ ^ m ∈ O) :
    Δ.IsFinPlaceEqZeroPred m τ fun i => f * mvpoly_poly_eq_lem τ i := by
  refine ⟨p0, (polynomial_rings_eq_lem_3886 ℚ K p m τ f).1 ind linear_recurrence_eq_lem_96, fun i O o => ?_⟩
  obtain ⟨ρ, a, b⟩ := fr O o
  obtain ⟨t, c, z, c1, matrix_linear_mem_lem_1776, e⟩ := (polynomial_rings_eq_lem_3886 ℚ K p m τ (f * mvpoly_poly_eq_lem τ i)).2 O _ ρ o a (b i)
  have l : ∀ a, O.valuation (c a) ^ Δ.level ≤ 1 := fun a => pow_le_one' ((O.valuation_le_one_iff _).2 (c1 a)) _
  rcases alt O o with g | g
  · exact ⟨t, c, z, fun _ _ _ => none, fun a e i => (matrix_linear_mem_lem_1776 a e i).2 g, fun a => (l a).trans_eq (by simp), e⟩
  · exact ⟨t, c, z, fun _ _ _ => some j, fun _ _ _ => Or.inr ⟨polynomial_rings_lt_lem_158, g⟩, fun a => (l a).trans_eq (by simp [polynomial_rings_lt_lem_158]), e⟩

theorem abs_eq_lem_864 : WittSubspaceNs904.MvpolyPolyFinrankStruct12 → MatrixLinearNs2330 → MvpolyPolyValStruct → MvpolyPolyValStruct2 := by
  intro sum_exists_lem_330 polynomial_rings_eq_lem_3886 IsNormAbsLtPred K ι _ _ _ s p m x ψ τ f mvpolyPolySuppDef_90 polynomial_rings_eq_lem_1186 ind linear_recurrence_eq_lem_96 fr
  rcases p.eq_zero_or_pos with rfl | p0
  · exact ⟨1, fun a => a.elim0, by simp, fun a => a.elim0, fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ a => a.elim0⟩⟩
  obtain ⟨Y, Δ, j, π, h_eq_hyp_8246, hπ, polynomial_rings_lt_lem_158, alt, -, schemes_curves_prop_lem_1272⟩ := IsNormAbsLtPred K ι s x ψ mvpolyPolySuppDef_90 polynomial_rings_eq_lem_1186
  obtain ⟨e, q, c, c0, hq⟩ := PolynomialRingsNs1130.forms Y.x_zero Y.adjoin_x fun i => f * mvpoly_poly_eq_lem τ i
  obtain ⟨G, g, -, matrixLinearDef_936, h⟩ := sum_exists_lem_330 ℚ K Y Δ p m e τ _ q c (PolynomialRingsNs1130.convex_measure_eq_lem_120 polynomial_rings_eq_lem_3886 polynomial_rings_lt_lem_158 alt p0 ind linear_recurrence_eq_lem_96 fr) hq 1 one_pos
  obtain ⟨u, w, u0, hw, t⟩ := PolynomialRingsNs1130.pull h_eq_hyp_8246 hπ c0 linear_recurrence_eq_lem_96 (fun i => (hq i).2) matrixLinearDef_936
  refine ⟨u, w, u0, hw, fun r => ?_⟩
  obtain ⟨C, h⟩ := h r
  refine ⟨2 * m * r + |C|, fun F _ _ y N hr MatrixLinearNs996 on n good a => ?_⟩
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, -, matrix_linear_eq_lem_12402⟩ := t F y _ rfl on n
  have b := schemes_curves_prop_lem_1272 F y N MatrixLinearNs996 on good
  rw [hr] at b
  rw [matrix_linear_eq_lem_12402]
  exact PolynomialRingsNs1130.bound (h F hr _ ⟨t1, fun P _ _ => t2 P⟩ matrix_linear_le_lem_2088) b a

end SmoothHypersurfaces
