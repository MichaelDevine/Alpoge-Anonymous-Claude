import Proofs.PolynomialRings.ProjectiveVarietiesExpLePred14
import Proofs.PolynomialRings.PolynomialRingsNs2004MatrixLinearExists
import Proofs.PolynomialRings.PolynomialRingsNs1958MvpolyPolyExists

open MvPolynomial Arithmetic2 Arithmetic2.Hyperbolic

namespace ProjectiveVarieties
namespace PolynomialRingsNs1958

theorem artinGaloisDef_132 {p : ℕ} (S : Polynomial (MvPolynomial (Fin p) ℂ)) : mvpolyPolyMvpolyDef_172 S = S := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (map_id _)

theorem core_arithmetic_eq_lem_25148 {p m : ℕ} (Z : CombinatoricsGraphNs30 p) (S : Fin m → Polynomial (MvPolynomial (Fin p) ℂ)) :
    ∃ (B : ℝ) (c : ℕ), ∀ q ∈ Z.matrix_linear_nonempty_lem_12, ∀ i, ‖(S i).eval₂ (eval q.1) q.2‖ ≤ B * (1 + matrixNormSumDef q.1) ^ c := by
  have r : ∀ q : Z.matrix_linear_nonempty_lem_12, 1 ≤ (fun q : Z.matrix_linear_nonempty_lem_12 => 1 + matrixNormSumDef q.1.1) q := fun q => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have g : ∀ i, PolynomialRingsNs2004.PolynomialRingsNs712 (fun q : Z.matrix_linear_nonempty_lem_12 => 1 + matrixNormSumDef q.1.1) fun q => ‖(S i).eval₂ (eval q.1.1) q.1.2‖ := fun i =>
    PolynomialRingsNs2004.norm_eq_of_mvpoly_poly_lem_6 (ξ := fun q : Z.matrix_linear_nonempty_lem_12 => q.1.1) (t := fun q : Z.matrix_linear_nonempty_lem_12 => q.1.2) r (fun q => norm_sum_le_lem_72 q.1.1) Z.monic (fun q => q.2.1) (S i)
  obtain ⟨B, c, -, matrixLinearDef_1292⟩ := PolynomialRingsNs2004.PolynomialRingsNs712.core_arithmetic_prop_lem_8 (f := fun i (q : Z.matrix_linear_nonempty_lem_12) => ‖(S i).eval₂ (eval q.1.1) q.1.2‖) r Finset.univ g
  refine ⟨B, c, fun q hq i => le_trans ?_ (matrixLinearDef_1292 ⟨q, hq⟩)⟩
  exact Finset.single_le_sum (f := fun i => ‖(S i).eval₂ (eval q.1) q.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem matrixLinearDef_14 (z : IsAbelianHeightsExistsPred226) : IsMatrixLinearPropPred42 fun E _ _ p _ A τ _ _ y => ∀ g₀ : E, ∃ (t : E) (Z : CombinatoricsGraphNs30 p) (R : Subalgebra ℂ E) (_ : A ≤ R) (ev : Space2 p × ℂ → R →ₐ[ℂ] ℂ),
    mvpolyPolyDef_778 (fun i => (τ i : E)) t Z.eqn = 0 ∧ g₀ ∈ R ∧ (∀ i, ∃ S, mvpolyPolyDef_778 (k := ℂ) (fun i => (τ i : E)) t S = aeval (fun i => (τ i : E)) Z.matrix_linear_eq_lem_10600 * y i) ∧
      (∀ S, ∃ hS : mvpolyPolyDef_778 (fun i => (τ i : E)) t S ∈ R, ∀ q ∈ Z.matrix_linear_nonempty_lem_12, ev q ⟨_, hS⟩ = abelianHeightsDef_36 S q) ∧
      ∀ U σ, Z.IsDiffOnDiffMemPred U σ → ∀ a, AnalyticOnNhd ℂ (fun w => ev (w, σ w) a) U := by
  intro E _ _ p m A τ δ₀ δ y mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 g₀
  have := polynomial_rings_eq_lem_4406.mvpoly_poly_exists_lem_126
  obtain ⟨x, x0, x1, core_arithmetic_le_lem_5742⟩ := PolynomialRingsNs2004.convexMeasureDef_26 (π := aeval fun i => (y i : E)) (matrix_linear_exists_lem polynomial_rings_eq_lem_4406.gen)
  have du : ∀ i j, δ i (τ j) = if i = j then 1 else 0 := fun i j => Subtype.ext (by
    rw [polynomial_rings_eq_lem_3516, mvpoly_poly_eq_lem_1986.dual]
    split_ifs <;> simp)
  obtain ⟨t, Δ, Z, R, h, ev, ⟨hd, ⟨Q, hQ, -, val_iff_lem_160⟩, -⟩, hu, matrix_linear_eq_of_mvpoly_poly_lem_12, sh⟩ := z.val_fld_898 ℂ E (Option (Fin m)) p A τ δ (fun i => (τ i : E))
    (fun o => o.elim g₀ fun i => (y i : E)) ⟨⟨m, x, x0, x1, core_arithmetic_le_lem_5742⟩⟩ (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, polynomial_rings_eq_lem_4406.gen.symm⟩) mvpoly_poly_eq_lem_1986.basis du (fun i => ⟨δ₀ i, polynomial_rings_eq_lem_3516 i⟩) mvpoly_poly_eq_lem_1986.basis
  have hd' : Δ = Z.matrix_linear_eq_lem_10600 := (hd.trans (map_id Δ)).symm
  have hQ' : Q = Z.eqn := (hQ.trans (artinGaloisDef_132 Q)).symm
  subst hd' hQ'
  simp only [artinGaloisDef_132] at matrix_linear_eq_of_mvpoly_poly_lem_12
  exact ⟨t, Z, R, h, ev, (val_iff_lem_160 Z.eqn).2 dvd_rfl, (hu none).1, fun i => (hu (some i)).2, matrix_linear_eq_of_mvpoly_poly_lem_12, fun U σ s => (sh U σ s).1⟩
end PolynomialRingsNs1958
open PolynomialRingsNs1958

theorem complex_analytic_eq_lem_46 : IsAbelianHeightsExistsPred226 → IsNormExistsPred2 := by
  intro z E _ _ p m A τ δ₀ δ y mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 g₀ matrixLinearDef_936
  have := polynomial_rings_eq_lem_4406.mvpoly_poly_exists_lem_126
  obtain ⟨t, Z, R, h, ev, d1, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330⟩ := matrixLinearDef_14 z E p m A τ δ₀ δ y mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 (g₀ : E)⁻¹
  choose S hS using d3
  have h_ne_zero_hyp_52 : aeval (fun i => (τ i : E)) Z.matrix_linear_eq_lem_10600 ≠ 0 := (map_ne_zero_iff _ mvpoly_poly_eq_lem_1986.basis.1).2 Z.matrix_linear_ne_zero_lem_192
  obtain ⟨e, he, linear_recurrence_eq_lem_486, ⟨g₁, g1, linear_recurrence_eq_lem_500⟩, linear_recurrence_eq_lem_320⟩ := matrix_linear_prop_of_matrix_lem (τ := τ) (y := y) (t := t) (Δ := Z.matrix_linear_eq_lem_10600) (P := Z.eqn) (W := Z.matrix_linear_nonempty_lem_12) polynomial_rings_eq_lem_4406.gen (fun _ => Iff.rfl) h_ne_zero_hyp_52 d1 h ev core_arithmetic_le_lem_3474 S hS matrixLinearDef_936 d2
  obtain ⟨B, c, matrixLinearDef_1292⟩ := core_arithmetic_eq_lem_25148 Z S
  refine ⟨Z, e, g₁, B, c, g1, fun q hq => ⟨(linear_recurrence_eq_lem_486 q hq).1, fun i => ?_⟩, fun U σ s => ⟨s.1, fun a => ?_, fun w hw => (linear_recurrence_eq_lem_486 (w, σ w) (s.2.2 w hw)).2.1⟩, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩
  · rw [← norm_mul, (linear_recurrence_eq_lem_486 q hq).2.2 i]
    exact matrixLinearDef_1292 q hq i
  · simp only [he]
    exact combinatorics_graph_eq_lem_3330 U σ s (Subalgebra.inclusion h a)

end ProjectiveVarieties
