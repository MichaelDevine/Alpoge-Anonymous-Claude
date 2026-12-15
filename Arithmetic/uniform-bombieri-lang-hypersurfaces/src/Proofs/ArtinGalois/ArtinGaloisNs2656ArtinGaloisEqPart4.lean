import Proofs.PolynomialRings.UniformBoundsCoreArithmeticNs812
import Proofs.ArtinGalois.ArtinGaloisNs2274ArtinGaloisMem
import Proofs.MatrixLinear.ArtinGaloisNs2656MvpolyPolySubmodule
set_option autoImplicit false

noncomputable section
namespace UniformBounds.ArtinGaloisNs2656
open GT
open IntermediateField (adjoin adjoin_le_iff)
open Set (range range_subset_iff)
open MvPolynomial (aeval restrictTotalDegree)

theorem artin_galois_eq_lem_6722 : UniformBounds.IsPolynomialRingsEqPred232 := by
  intro matrixLinearDef_1116 _ deg core_arithmetic_eq_lem_12294 bdd k _ _ _ N δ
  obtain ⟨B, hB⟩ := deg k N δ
  choose m₀ hm using bdd
  obtain ⟨m, mm⟩ : ∃ m, ∀ n ≤ N, m₀ n ≤ m := ⟨∑ n ∈ Finset.range (N + 1), m₀ n, fun n h =>
    Finset.single_le_sum (f := m₀) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_12294 N B m
  refine ⟨max c (Module.finrank k (restrictTotalDegree (Fin N) k c)), ?_⟩
  rintro X cut e ⟨L, _, _, ξ, a, b, W, gp, -, -, hW, ne, gt⟩
  obtain ⟨K, val_fld_48, submoduleDef_184, ev⟩ := absDef_30 (k := k) ξ
  have mem : ∀ P : MvPolynomial (Fin N) k, aeval ξ P ∈ K := fun P => by rw [← ev]; exact Subtype.property _
  have le : W ≤ K := hW.le.trans (adjoin_le_iff.2 (range_subset_iff.2 fun i => div_mem (mem _) (mem _)))
  letI : Algebra W K := (IntermediateField.inclusion le).toRingHom.toAlgebra
  haveI : IsScalarTower k W K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨-, n, z, D, _, _, tb, matrixLinearDef_510, -⟩ := id gt
  obtain ⟨nN, σ, _, _, y, E, φ, polynomial_rings_iff_lem_218, artin_galois_le_lem_2234, schemesCurvesDef_408, h⟩ := pull matrixLinearDef_1116 (fun O o => UniformBounds.ArtinGaloisNs2274.artin_galois_mem_lem_396 O o _) val_fld_48 submoduleDef_184 tb matrixLinearDef_510
  have core_arithmetic_exists_lem_404 : ∀ P, aeval val_fld_48 P = 0 ↔ ∀ x ∈ X, MvPolynomial.eval x P = 0 := fun P => by
    rw [← gp, ← ev]
    exact Subtype.ext_iff
  obtain ⟨d, d0, hd⟩ := hc k K polynomial_rings_iff_lem_218.fg σ y E polynomial_rings_iff_lem_218 val_fld_48 artin_galois_le_lem_2234 submoduleDef_184 fun θ hθ => opt polynomial_rings_iff_lem_218.tb θ fun n e => hB X cut K val_fld_48 core_arithmetic_exists_lem_404 n _ fun i => by
    show Option.elim (e i) θ y ∈ _
    rcases e i with _ | s
    · exact hθ
    · exact Submodule.subset_span (artin_galois_le_lem_2234 ⟨s, rfl⟩)
  obtain ⟨a', b', h1, h2, h3⟩ := complex_analytic_eq_lem_98 ξ W (Regular2 D m) (hm n m (mm n nN) k W z D polynomial_rings_eq_lem_2166 gt tb matrixLinearDef_510) ne (d := ((d * φ ^ m : K) : L))
    (fun e => mul_ne_zero d0 (pow_ne_zero _ schemesCurvesDef_408) (Subtype.ext e)) (fun g r => by
      obtain ⟨P, p, q⟩ := mvpoly_poly_submodule_iff_lem_2 val_fld_48 c _ (hd _ (h m g r))
      exact ⟨P, p, by rw [← ev, q, ← mul_assoc]; rfl⟩) (le_max_right c _)
  exact ⟨L, _, _, ξ, a', b', W, gp, fun i => (h1 i).trans (le_max_left _ _), h2.trans (le_max_left _ _), h3, ne, gt⟩
end UniformBounds.ArtinGaloisNs2656
