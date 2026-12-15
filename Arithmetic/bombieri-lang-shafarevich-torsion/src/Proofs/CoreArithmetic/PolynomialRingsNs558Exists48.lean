import Proofs.ArtinGalois.ArtinGaloisNs928CoreArithmeticLe
import Proofs.AbelianHeights.ArtinGaloisNs928ArtinGaloisLe
import Proofs.CoreArithmetic.ArtinGaloisNs226PointsMono
import Proofs.PolynomialRings.PolynomialRingsNs1226MatrixLinearMem
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs928.PolynomialRingsNs558
open Set ArtinGaloisNs3042 UniformBounds MatrixLinearNs2160.MatrixLinearNs718.J
theorem val_exists_lem_48 (matrix_linear_eq_lem_3268 : ArtinGaloisNs928.IsWittSubspaceMemPred8) (core_arithmetic_eq_lem_17810 : UniformBounds.IsProdExistsPred8) (matrix_linear_eq_lem_10120 : UniformBounds.IsSubmoduleIffPred4) (matrix_linear_exists_lem_198 : ArtinGaloisNs928.IsExpMonoSuppEventuallyPred) : ArtinGaloisNs928.IsValExistsPred42 := by
  intro Ω R _ _ _ _ n z D co ι _ J x ⟨j₀, _, x₀⟩ m m0 g artinGaloisDef_1108 kl
  have key : ∀ O : ValuationSubring R, Over Ω O → ∃ u : Fin n → R, (MatrixLinearNs2764 J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧
      ∃ _ : Unit, O.valuation g ≤ O.valuation (IsInfPlaceFinPlaceExistsPred4 D u ^ m) := fun O o => by
    by_cases matrixLinearDef_936 : g = 0
    · exact ⟨1, fun _ _ => map_one _, (), by rw [matrixLinearDef_936, map_zero]; exact zero_le⟩
    by_cases off : MatrixLinearNs2764 J O.valuation x
    · obtain ⟨j, matrix_linear_ne_zero_lem_760, l⟩ := off
      have xj : x j ≠ 0 := (Valuation.pos_iff _).1 (((Valuation.pos_iff O.valuation).2 x₀).trans_le (l j₀))
      have q : ∀ (V : ValuationSubring R) i, x i / x j ∈ V ↔ V.valuation (x i) ≤ V.valuation (x j) := fun V i => by
        rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 xj)]
      have a := ((matrix_linear_eq_lem_10120 Ω R co.1 _ z D co.polynomial_rings_iff_lem_218 _ m _).2.2 g artinGaloisDef_1108).2.2 _ (fun i => x ((Fintype.equivFin ι).symm i) / x j) fun V _ h => by
        have b : MatrixLinearNs2764 J V.valuation x := ⟨j, matrix_linear_ne_zero_lem_760, fun i => (q V i).1 (by simpa using h (Fintype.equivFin ι i))⟩
        exact ite_eq_left fun _ => b
      obtain ⟨u, artinGaloisDef_1218, b⟩ := matrix_linear_eq_lem_3268 Ω R n z D co m m0 _ _ m g (fun V v => (a V v).mono (one_mul _).le) O o fun i => (q O _).2 (l _)
      rw [one_mul] at b
      obtain ⟨y, -, core_arithmetic_le_lem_1694, y2⟩ := PolynomialRingsNs1226.zmodDef_304 (D := D) artinGaloisDef_1218 fun e => matrixLinearDef_936 (by simpa [e, m0.ne'] using b)
      exact ⟨y, fun _ => core_arithmetic_le_lem_1694, (), by rwa [map_pow, y2]⟩
    obtain ⟨l, e, h, matrix_linear_le_lem_604, -, q⟩ := core_arithmetic_eq_lem_17810 Ω R co.1 _ z D co.polynomial_rings_iff_lem_218 m m0 g matrixLinearDef_936 kl O o
    have h0 : ∏ c, h c ≠ 0 := fun a => matrixLinearDef_936 (by rw [q, a, div_zero, zero_pow m0.ne', mul_zero])
    refine ⟨h, fun a => absurd a off, (), ?_⟩
    rw [q, PolynomialRingsNs1226.matrix_det_prod_ne_zero_lem fun j => Finset.prod_ne_zero_iff.1 h0 j (Finset.mem_univ j), mul_div_cancel_left₀ _ h0, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => matrix_linear_le_lem_604 j))
  obtain ⟨U, T, H⟩ := ArtinGaloisNs226.SchemesCurvesNs32 (Ω := Ω) matrix_linear_exists_lem_198 J x (fun u : Fin n → R => u) g (fun u (_ : Unit) => IsInfPlaceFinPlaceExistsPred4 D u ^ m) key
  refine ⟨U, T, fun O => ?_⟩
  obtain ⟨u, matrix_linear_le_lem_562, a, c, c1, -, b⟩ := H O
  refine ⟨u, matrix_linear_le_lem_562, b.trans ?_, a⟩
  rw [map_mul, map_pow]
  refine mul_le_mul' ?_ le_rfl
  rcases c1 with rfl | c1
  · rw [map_one, map_one]
    exact artin_galois_le_lem_100 _ _
  · exact val_le_lem_190 (fun c : T => algebraMap Ω R c) O ⟨c, c1⟩
end ArtinGaloisNs928.PolynomialRingsNs558
