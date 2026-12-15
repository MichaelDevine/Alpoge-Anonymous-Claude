import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.PolynomialRings.PolynomialRingsNs1328PolynomialRingsEq
set_option autoImplicit false

open Polynomial

namespace ProjectiveVarieties.B
open PolynomialRingsNs1328

theorem artin_galois_eq_lem_2526 : PolynomialRingsStruct298 → IsMvpolyPolyCoeffIffPred → MatrixLinearNs24 := fun _ ad K Ω _ _ _ _ _ _ p τ E f polynomial_rings_eq_lem_3548 hE σ _ _ O u i B ι _ s fg val_iff_lem_160 hs => by
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : IsAlgClosed E := by
    rw [show E = (algebraicClosure (IntermediateField.adjoin ℚ (Set.range (algebraMap K Ω ∘ τ))) Ω).restrictScalars ℚ from
      IntermediateField.ext fun z => (hE z).trans mem_algebraicClosure_iff.symm]
    exact (algebraicClosure.isAlgClosure _ Ω).isAlgClosed
  rcases ad K Ω p τ E f polynomial_rings_eq_lem_3548 hE σ O u i val_iff_lem_160 with h | ⟨q, w, θ, V, χ, ev, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, artin_galois_le_lem_2288, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩
  · obtain ⟨φ⟩ := convexMeasureDef_606 (B.fg_iff_finiteType.1 fg)
    refine ⟨φ, fun a => ?_⟩
    generalize φ (s a) = e
    have i := ((hE e).1 e.2).isIntegral
    have l : ∀ y : IntermediateField.adjoin ℚ (Set.range (algebraMap K Ω ∘ τ)), algebraMap _ Ω y ∈ E := fun y =>
      (hE _).2 (isAlgebraic_algebraMap y)
    exact ⟨h e.2, fun D k => deriv_sum_eq_of_coeff_lem D (fun y => k _ (IntermediateField.adjoin_le_iff (T := (algebraMap K Ω).toRatAlgHom.fieldRange).2
      (Set.range_comp_subset_range τ _) y.2) (h (l y))) (h e.2) (minpoly.aeval _ _)
      ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)) (h (inv_mem (pm l e.2 _)))⟩
  have := Fintype.ofFinite ι
  choose k hk using fun a => (hs a).2
  choose a b c1 c2 using fun j => mvpoly_poly_eq_lem_1986 (k j) (hk j ▸ (hs j).1)
  obtain ⟨φ, ρ, x, d1, d2, ⟨d3, core_arithmetic_le_lem_3474⟩, combinatorics_graph_eq_lem_3330⟩ := IsCoreArithmeticEqPred2 (g := χ.derivative * ∏ j, b j) (fun n => by
    by_cases z : n = 0
    · simp [z]
    simpa using (ValuationSubring.valuation_le_one_iff _ _).1 (val_iff_lem_160.2.2 (MvPolynomial.C (n : ℚ)⁻¹) (by simpa using z) (by simp)).le)
    a1 a2 a3 (fun P => (polynomial_rings_le_lem_1128 P).2) polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 (by simp only [eval₂_mul, eval₂_finsetProd, map_mul, map_prod, artin_galois_le_lem_2288, c1]; simp) fg
  have h_mem_hyp_776 : ∀ P, ρ P ∈ O := d1 O.toSubring a3
  have val_mem_fld := polynomial_rings_mem_lem_438 h_mem_hyp_776 polynomial_rings_exists_lem_148 d2
  have mvpoly_poly_det_exists_lem_2 : ∀ y, y ∣ χ.derivative * ∏ j, b j → y.eval₂ ρ x ≠ 0 ∧ (y.eval₂ ρ x)⁻¹ ∈ O := fun y ⟨y', e⟩ => by
    rw [e, eval₂_mul] at d3 core_arithmetic_le_lem_3474
    have := mul_mem core_arithmetic_le_lem_3474 (pm h_mem_hyp_776 val_mem_fld y')
    rw [mul_inv, inv_mul_cancel_right₀ (right_ne_zero_of_mul d3)] at this
    exact ⟨left_ne_zero_of_mul d3, this⟩
  refine ⟨φ, fun j => ?_⟩
  obtain ⟨n, m⟩ := mvpoly_poly_det_exists_lem_2 (b j) ((Finset.dvd_prod_of_mem b (Finset.mem_univ j)).mul_left _)
  rw [show (φ (s j) : Ω) = _ from (eq_mul_inv_iff_mul_eq₀ n).2 (combinatorics_graph_eq_lem_3330 (s j) (a j) (b j) (hk j ▸ c2 j))]
  refine ⟨mul_mem (pm h_mem_hyp_776 val_mem_fld _) m, fun D abs_ne_zero_lem_140 => ?_⟩
  let S : Subring Ω :=
    { carrier := {y | y ∈ O ∧ D y ∈ O}
      mul_mem' := fun {y z} p q => ⟨mul_mem p.1 q.1, D.leibniz y z ▸ add_mem (mul_mem p.1 q.2) (mul_mem q.1 p.2)⟩
      one_mem' := ⟨one_mem _, by simp⟩
      add_mem' := fun {y z} p q => ⟨add_mem p.1 q.1, map_add D y z ▸ add_mem p.2 q.2⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      neg_mem' := fun {y} p => ⟨neg_mem p.1, map_neg D y ▸ neg_mem p.2⟩ }
  have h_witt_hyp_12 := d1 S fun v => ⟨a3 v, polynomial_rings_eq_lem_4406 D abs_ne_zero_lem_140 v⟩
  have IsCoreArithmeticLtPred36 : x ∈ S := ⟨val_mem_fld, deriv_sum_eq_of_coeff_lem D (fun P => (h_witt_hyp_12 P).2) val_mem_fld d2 (mvpoly_poly_det_exists_lem_2 _ (dvd_mul_right _ _)).1 (mvpoly_poly_det_exists_lem_2 _ (dvd_mul_right _ _)).2⟩
  refine (S.mul_mem (pm h_witt_hyp_12 IsCoreArithmeticLtPred36 _) ⟨m, ?_⟩).2
  rw [Derivation.leibniz_inv]
  exact mul_mem (neg_mem (pow_mem m 2)) (pm h_witt_hyp_12 IsCoreArithmeticLtPred36 _).2

end ProjectiveVarieties.B
