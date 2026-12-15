import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.MatrixLinear.MatrixLinearNs1552MatrixLinearEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs268CombinatoricsGraphEq

set_option autoImplicit false

namespace ProjectiveVarieties
open MvPolynomial SmoothHypersurfaces UniformBounds UniformBounds.CombinatoricsGraphNs268 ProjectiveVarieties.MatrixLinearNs1552

theorem SchemesCurvesNs550 : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsMvpolyPolyValExistsPred6 → WittSubspaceNs80 := by
  intro _ u hL E R τ κ' _ _ _ _ _ _ _ _ _ _ t y D artinGaloisDef_1418 tb polynomial_rings_iff_lem_218 ge gt va q κ w
  have := submoduleDef_248 AlgebraicNumbers E
  obtain ⟨m, hm, c, l, r, b, ψ, bi, hb⟩ := u.matrix_linear_le_of_matrix_lem_2 E R τ κ' t y D artinGaloisDef_1418 tb polynomial_rings_iff_lem_218 ge gt
  obtain ⟨s₀, hs⟩ := va r ψ bi
  obtain ⟨B, _, _, j, pj⟩ := u.pow.1 E R polynomial_rings_iff_lem_218.fg (Fin s₀ × Fin r)
  let _ : Algebra AlgebraicNumbers B := ((algebraMap E B).comp (algebraMap AlgebraicNumbers E)).toAlgebra
  have : IsScalarTower AlgebraicNumbers E B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let z : Equiv.Perm (Fin s₀ × Fin r) → B := fun π => matrix_linear_le_of_matrix_lem_2 ψ (j ∘ π) / matrix_linear_le_of_matrix_lem_2 ψ j
  obtain ⟨P, n, n0, P0, hP⟩ := hL AlgebraicNumbers B _ _ z (algebraMap E B ∘ Sum.elim b w) fun i => hs B j pj _
  obtain ⟨g, matrixLinearDef_936, hg⟩ := hb (Fin (c * n + κ * (n * m)) × Fin s₀)
  obtain ⟨L, _, _, ι, p'⟩ := u.pow.1 E R polynomial_rings_iff_lem_218.fg (Fin (Fintype.card ((Fin (c * n + κ * (n * m)) × Fin s₀) × Fin r)))
  let _ : Algebra AlgebraicNumbers L := ((algebraMap E L).comp (algebraMap AlgebraicNumbers E)).toAlgebra
  have : IsScalarTower AlgebraicNumbers E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ε⟩ : Nonempty ((Fin (c * n + κ * (n * m)) × Fin s₀) × Fin r ≃ Fin _) := ⟨Fintype.equivFin _⟩
  have h_eq_hyp_3574 := combinatorics_graph_eq_lem_2544 p' ε
  choose α β hα hα' hβ using combinatorics_graph_exists_lem_4 (F := AlgebraicNumbers) u.pow u.artin_galois_eq_lem_2130 polynomial_rings_iff_lem_218.fg ge bi pj h_eq_hyp_3574
  have matrix_linear_eq_lem_4104 : matrix_linear_le_of_matrix_lem_2 ψ (ι ∘ ε) ≠ 0 := (u.artin_galois_eq_lem_2130 AlgebraicNumbers E R polynomial_rings_iff_lem_218.fg ge r ψ bi _ L _ h_eq_hyp_3574).1
  have matrix_linear_mem_lem_1776 : z 1 = 1 := div_self (u.artin_galois_eq_lem_2130 AlgebraicNumbers E R polynomial_rings_iff_lem_218.fg ge r ψ bi _ B _ pj).1
  refine ⟨_, n * m, L, inferInstance, inferInstance, inferInstance, inferInstance, ι, (g • matrix_linear_le_of_matrix_lem_2 ψ (ι ∘ ε)) ^ n * ∏ ν, α ν (aeval z P),
    Nat.mul_pos n0 hm, p', mul_ne_zero (pow_ne_zero _ (smul_ne_zero matrixLinearDef_936 matrix_linear_eq_lem_4104)) (Finset.prod_ne_zero_iff.2 fun ν _ =>
      (map_ne_zero_iff _ (α ν).toRingHom.injective).2 P0), fun D' mvpolyPolyDerivDef_68 i O o => ?_⟩
  have ex : ∀ ν, ∃ π, O.valuation (α ν (z π)) = ht ((α ν : B →+* L) ∘ z) O := fun ν => by
    obtain ⟨x, hx, -, e⟩ := val_exists_lem_122 ((α ν : B →+* L) ∘ z) O
    rcases hx with rfl | ⟨π, rfl⟩
    · exact ⟨1, by rw [matrix_linear_mem_lem_1776, map_one, e]⟩
    · exact ⟨π, e⟩
  choose π hπ using ex
  obtain ⟨v, core_arithmetic_eq_lem_15176, le⟩ := matrix_linear_prop_lem_1018 ε (matrix_linear_prop_lem_1018 (artinGaloisDef_4 π) (hg L _ (combinatorics_graph_eq_lem_2544 h_eq_hyp_3574 (artinGaloisDef_4 π)))) D' mvpolyPolyDerivDef_68 O o
  have e1 : g • matrix_linear_le_of_matrix_lem_2 ψ ((ι ∘ ε) ∘ artinGaloisDef_4 π) = g • matrix_linear_le_of_matrix_lem_2 ψ (ι ∘ ε) * ∏ ν, α ν (z (π ν)) := by
    rw [card_prod_le_lem_40 α hα π, smul_mul_assoc, mul_div_cancel₀ _ matrix_linear_eq_lem_4104]
  rw [e1, map_mul, map_prod] at le
  refine ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_prod]
  refine matrix_linear_prop_of_mvpoly_poly_lem_14 (H := ht (algebraMap E L ∘ Sum.elim b w) O) (val_le_lem_114 _ _) (artin_galois_le_lem_3564 ?_) ?_ (fun ν => ?_) le
  · rintro _ ⟨a, rfl⟩
    exact ⟨.inl a, rfl⟩
  · refine Fin.cases ?_ (fun a => val_le_lem_190 (algebraMap E L ∘ Sum.elim b w) O (.inr a)) i
    rw [show mvpoly_poly_eq_lem w 0 = 1 from rfl, map_one, map_one]
    exact artin_galois_le_lem_100 _ _
  · have := MatrixLinearNs1552.move (α ν : B →+* L) O (hP _ fun a => by
      show α ν (algebraMap AlgebraicNumbers B a) ∈ O
      rw [(α ν).commutes]
      exact o.2 a)
    rw [show (α ν : B →+* L) ∘ algebraMap E B ∘ Sum.elim b w = algebraMap E L ∘ Sum.elim b w from _root_.funext fun a => hα' ν _] at this
    rw [hπ]
    exact this

end ProjectiveVarieties
