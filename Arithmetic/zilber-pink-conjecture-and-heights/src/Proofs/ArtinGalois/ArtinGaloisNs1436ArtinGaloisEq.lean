import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CorePrimeSpectrumPrime
import Proofs.AbelianHeights.VAbs186
import Proofs.WittSubspace.GMvpolyPolySupp
import Proofs.ArtinGalois.FFramesFrame
import Proofs.AbelianHeights.GLogHeightFinrank
import Proofs.AbelianHeights.FAbelianHeightsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.F.ArtinGaloisNs1436

open AbelianHeightsNs446 AbelianHeightsNs446.F AbelianHeightsNs446.G Polynomial WeierstrassCurve.Affine

theorem artin_galois_eq_zero_lem_642 : IsAbelianHeightsExistsPred170 := by
  intro towerBound h_step_hyp_47390 _ _ _ _ _ _ φ l m hm C _
  have hm0 : ∀ P, m P = 0 → P = 0 := by
    intro P hP
    cases P with
    | zero => rfl
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e] at hP
      exact absurd hP (Point.some_ne_zero _)
  have hinj : Function.Injective m := (injective_iff_map_eq_zero m).2 hm0
  have hxc : ∀ P, wittSubspaceDef_1026 (m P) = φ (wittSubspaceDef_1026 P) := by
    intro P
    cases P with
    | zero =>
      have : m Point.zero = 0 := map_zero m
      rw [this]
      exact (map_zero φ).symm
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e]
      rfl
  have h_closed_hyp_32 : abelianHeightsDef_522 (φ l) (C.map m) = m '' abelianHeightsDef_522 l C := by
    have h0 : abelianHeightsDef_522 (φ l) (C.map m) = ((C.map m : AddSubgroup _) : Set _) \ {0} := rfl
    rw [h0, AddSubgroup.coe_map, Set.image_sdiff hinj, Set.image_singleton, map_zero]
  have hfin : (abelianHeightsDef_522 l C).Finite := (Set.toFinite (C : Set _)).subset Set.sdiff_subset
  have hsum : ∀ (g : towerBound → towerBound) (g' : h_step_hyp_47390 → h_step_hyp_47390), (∀ x, g' (φ x) = φ (g x)) →
      ∑ᶠ T ∈ abelianHeightsDef_522 (φ l) (C.map m), g' (wittSubspaceDef_1026 T) = φ (∑ᶠ T ∈ abelianHeightsDef_522 l C, g (wittSubspaceDef_1026 T)) := by
    intro g g' hg
    rw [h_closed_hyp_32, finsum_mem_image hinj.injOn]
    have := φ.toAddMonoidHom.map_finsum_mem (fun T => g (wittSubspaceDef_1026 T)) hfin
    refine Eq.trans ?_ this.symm
    exact finsum_mem_congr rfl (fun T _ => by rw [hxc, hg]; rfl)
  have h_step_hyp_30152 : nat_deg_exists_lem (φ l) (C.map m) = nat_deg_exists_lem l C :=
    Nat.card_congr (C.equivMapOfInjective m hinj).toEquiv.symm
  have h_eq_hyp_9050 : ((nat_deg_exists_lem (φ l) (C.map m) : ℕ) : h_step_hyp_47390) = φ (nat_deg_exists_lem l C : towerBound) := by rw [h_step_hyp_30152, map_natCast]
  have hf : f (φ l) = (f l).map φ := by simp [f]
  have hfe : ∀ x, (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
    intro x; rw [hf, eval_map, eval₂_at_apply]
  have hfd : ∀ x, (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
    intro x; rw [hf, derivative_map, eval_map, eval₂_at_apply]
  have matrix_linear_eq_lem_2406 : polynomial_rings_le_lem_2 (φ l) = φ (polynomial_rings_le_lem_2 l) := by simp [polynomial_rings_le_lem_2]
  have hsx : matrixLinearDef_1608 (φ l) (C.map m) = φ (matrixLinearDef_1608 l C) := by
    unfold matrixLinearDef_1608; exact hsum (fun x => x) (fun x => x) (fun _ => rfl)
  have core_arithmetic_eq_lem_1284 : lin_indep_iff_of_mvpoly_poly_lem (φ l) (C.map m) = φ (lin_indep_iff_of_mvpoly_poly_lem l C) := by
    unfold lin_indep_iff_of_mvpoly_poly_lem
    exact hsum (fun x => (derivative (f l)).eval x) (fun x => (derivative (f (φ l))).eval x) hfd
  have polynomial_rings_eq_lem_2624 : matrix_linear_iff_of_mvpoly_poly_lem_2 (φ l) (C.map m) = φ (matrix_linear_iff_of_mvpoly_poly_lem_2 l C) := by
    unfold matrix_linear_iff_of_mvpoly_poly_lem_2
    exact hsum (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x)
      (fun x => by rw [map_add, map_mul, map_mul, hfe, hfd, map_ofNat])
  refine ⟨⟨h_step_hyp_30152, ?_, ?_, ?_⟩, hsx, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624, by simp [g, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624, matrix_linear_eq_lem_2406, map_ofNat, Polynomial.map_ofNat]⟩
  · intro i
    fin_cases i
    · simp [derivCoeffSumDef]
    · simp [derivCoeffSumDef, a, map_ofNat]
    · simp [derivCoeffSumDef, P, p, hsx, h_eq_hyp_9050, matrix_linear_eq_lem_2406, map_ofNat]
    · simp [derivCoeffSumDef, Q, core_arithmetic_eq_lem_1284, h_eq_hyp_9050, matrix_linear_eq_lem_2406, map_ofNat]
    · simp [derivCoeffSumDef, R, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624, h_eq_hyp_9050, matrix_linear_eq_lem_2406, map_ofNat]
  · unfold CoreArithmeticNs3878
    rw [h_closed_hyp_32, finprod_mem_image hinj.injOn]
    have := (Polynomial.mapRingHom φ).toMonoidHom.map_finprod_mem (fun T => X - Polynomial.C (wittSubspaceDef_1026 T)) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)
  · unfold V.artinGaloisDef_1432
    rw [h_closed_hyp_32, finprod_mem_image hinj.injOn, map_mul]
    congr 1
    have := φ.toMonoidHom.map_finprod_mem (fun T => l / wittSubspaceDef_1026 T ^ 2) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)


open Polynomial in
theorem poly_eq_lem_316 : FinrankStruct26 := by
  intro K _ _ W
  have hsplit : ((W.twoTorsionPolynomial.toPoly).map (algebraMap K (AlgebraicClosure K))).Splits :=
    IsAlgClosed.splits _
  have : Fact ((W.twoTorsionPolynomial.toPoly).map (algebraMap K (AlgebraicClosure K))).Splits := ⟨hsplit⟩
  have : (W.twoTorsionPolynomial.toPoly).IsSplittingField K (CoreArithmeticNs2718 W) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    Normal.of_isSplittingField (W.twoTorsionPolynomial.toPoly)
  have : IsGalois K (W.twoTorsionPolynomial.toPoly).SplittingField := {}
  have h1 : Nat.card (W.twoTorsionPolynomial.toPoly).Gal =
      Module.finrank K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    IsGalois.card_aut_eq_finrank K _
  have h2 : Module.finrank K (CoreArithmeticNs2718 W) = Module.finrank K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    (IsSplittingField.algEquiv (CoreArithmeticNs2718 W) (W.twoTorsionPolynomial.toPoly)).toLinearEquiv.finrank_eq
  have h3 : Nat.card (W.twoTorsionPolynomial.toPoly).Gal ≤
      Nat.card (Equiv.Perm ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K))) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective (W.twoTorsionPolynomial.toPoly) (AlgebraicClosure K))
  have h4 : Nat.card ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K)) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    refine (Polynomial.ncard_rootSet_le _ _).trans ?_
    exact (Cubic.natDegree_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial])).le
  have h5 : Nat.card (Equiv.Perm ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K))) ≤ 6 := by
    rw [Nat.card_perm]
    exact (Nat.factorial_le h4).trans (by decide)
  have core_arithmetic_eq_lem_23628 : Module.finrank K (CoreArithmeticNs2718 W) ≤ 6 := by omega
  have h7 : Module.finrank ℚ K * Module.finrank K (CoreArithmeticNs2718 W) = Module.finrank ℚ (CoreArithmeticNs2718 W) :=
    Module.finrank_mul_finrank ℚ K (CoreArithmeticNs2718 W)
  rw [← h7]
  nlinarith



end AbelianHeightsNs446.F.ArtinGaloisNs1436

namespace AbelianHeightsNs446.F

theorem artin_galois_eq_lem_10422 : IsAbelianHeightsExistsPred170 := ArtinGaloisNs1436.artin_galois_eq_zero_lem_642

theorem artin_galois_eq_lem_700 : IsAbelianHeightsExistsPred48 := fun towerBound h_step_hyp_47390 _ _ _ _ _ _ φ l m hm C _ =>
  (artin_galois_eq_lem_10422 towerBound h_step_hyp_47390 φ l m hm C).1

theorem artin_galois_eq_lem_3592 : FinrankStruct26 := ArtinGaloisNs1436.poly_eq_lem_316

end AbelianHeightsNs446.F
