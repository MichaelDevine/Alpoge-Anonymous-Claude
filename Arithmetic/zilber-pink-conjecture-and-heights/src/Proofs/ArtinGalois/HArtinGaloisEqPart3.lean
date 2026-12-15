import Proofs.CombinatoricsGraph.HAbsLe1170
import Proofs.PolynomialRings.PolynomialRingsNs768PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.ArtinGalois.MatrixLinearNs1030ArtinGaloisNs818

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.H
open PureShimura PureShimura.H ArtinGaloisNs2270 MvPolynomial PolynomialRingsNs768
open MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220 (polynomial_rings_eq_lem_1784 mvpoly_poly_eq_lem_1596 mvpoly_poly_eq_lem_2430 polynomial_rings_eq_lem_1320)
open scoped IntermediateField

theorem artin_galois_eq_lem_9418 : IsCoreArithmeticExistsPred256 := fun D K R abs_lt_lem_418 hr cl ⟨h_step_hyp_11688, a₀, z₀, m, hm, c, hc, matrix_linear_le_lem_2338⟩ => by
  classical
  obtain ⟨-, -, ζ, a1, a2, a3, polynomial_rings_le_lem_1128, -⟩ := PureShimuraBounds.K.CoreArithmeticNs186.polynomialRingsDef_528 R {z | PolynomialRingsNs410 R z} abs_lt_lem_418 fun _ h => h
  have m0 : ℚ⟮h_step_hyp_11688⟯ ≤ ℚ⟮ζ⟯ := IntermediateField.adjoin_simple_le_iff.2 (a3 ▸ IntermediateField.subset_adjoin _ _ a₀)
  have r1 : K.r 3 ≤ R := by omega
  have abelianHeightsDef_526 : R ≤ R := le_rfl
  obtain ⟨b, hb⟩ : ∃ b, b = A 1 R := ⟨_, rfl⟩
  have mvpoly_poly_eq_lem_1986 : b ≤ A 1 R := hb.le
  rw [← hb] at polynomial_rings_le_lem_1128
  have g : ∀ z, ∃ g : MvPolynomial (Option (Fin (K.r 3))) ℤ, PolynomialRingsNs410 R z → MatrixLinearNs2372.CurveReduction.PolynomialRingsNs220.PolynomialRingsNs8 g (b + (b.factorial * b + b * 1)) ∧
      ∀ u, aeval (fun o : Option _ => o.elim ζ u) g = b.factorial * z := fun z => by
    by_cases h : PolynomialRingsNs410 R z
    swap
    · exact ⟨0, fun k => (h k).elim⟩
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, rfl⟩ := polynomial_rings_le_lem_1128 z h
    have matrix_linear_ne_zero_lem_334 := fun i => (PureShimuraBounds.K.CoreArithmeticNs186.norm_le_lem_130 b _ (PureShimuraBounds.K.MatrixLinearNs2644.coeff_ne_zero_lem_18 (Rat.castHom ℂ) (core_arithmetic_exists_lem_182 i))).2.2.2.2.2.2 _ rfl
    choose d hd using fun i => Nat.dvd_factorial (q.coeff i).den_pos (matrix_linear_ne_zero_lem_334 i).1
    refine ⟨∑ i ∈ Finset.range (b + 1), C (d i * (q.coeff i).num) * X none ^ i, fun _ => ⟨mvpoly_poly_card_le_lem_42 (fun i k => polynomial_rings_eq_lem_1784 (abs_lt_of_mvpoly_poly_lem ?_)
      (polynomial_rings_eq_lem_1320 (mvpoly_poly_eq_lem_1596 (mvpoly_poly_eq_lem_2430 _) i) (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.1 k)))))
      ((Finset.card_range _).trans_le Nat.lt_two_pow_self), fun u => ?_⟩⟩
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.le_of_dvd b.factorial_pos (Dvd.intro_left _ (hd i).symm))
        (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (matrix_linear_ne_zero_lem_334 i).2))
    · rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le witt_subspace_eq_lem_336), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : ((q.coeff i).num : ℂ) = (q.coeff i : ℂ) * (q.coeff i).den := by exact_mod_cast (q.coeff i).mul_den_eq_num.symm
      simp only [map_mul, map_pow, aeval_X, eq_intCast, map_intCast, map_natCast, Option.elim, Algebra.smul_def, eq_ratCast, e]
      rw [hd i]
      push_cast
      ring
  choose g hg using g
  refine ⟨ζ, core_arithmetic_eq_lem_17296 a1 (core_arithmetic_le_lem_5182 (by decide)), ⟨a2, m0 z₀.2⟩, fun c₀ => ?_, m, hm, c, hc, fun Z N x y w => (matrix_linear_le_lem_2338 Z N x y w).imp fun l h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.map fun Λ => { Λ with
      galois_mem_lem_4 := fun σ x x' u e => Λ.galois_mem_lem_4 σ x x' u ((IntermediateField.adjoin_simple_le_iff
        (K := (σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2 e
          (m0 (IntermediateField.mem_adjoin_simple_self ℚ h_step_hyp_11688))) }⟩⟩
  obtain ⟨𝓟, p1, p2⟩ := cl c₀
  clear polynomial_rings_le_lem_1128 a3 a1 a2 m0 matrix_linear_le_lem_2338 hc hm z₀ a₀ cl hb hr
  let f : MvPolynomial (Fin (K.r 3)) ℂ → MvPolynomial (Option (Fin (K.r 3))) ℤ := fun P =>
    ∑ ν ∈ P.support, g (P.coeff ν) * ∏ i, X (some i) ^ ν i
  have f1 : ∀ P ∈ 𝓟, ∀ u, aeval (fun o : Option _ => o.elim ζ u) (f P) = 0 ↔ eval u P = 0 := fun P k u => by
    have : aeval (fun o : Option _ => o.elim ζ u) (f P) = b.factorial * eval u P := by
      rw [eval_eq', Finset.mul_sum]
      refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun ν _ => ?_)
      rw [map_mul, (hg _ ((p1 P k).2 ν)).2, map_prod, mul_assoc]
      simp only [map_pow, aeval_X]
      rfl
    rw [this, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 b.factorial_ne_zero)]
  obtain ⟨𝓔, e1, e2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (Option (Fin (K.r 3))) ℤ) (f '' 𝓟)).1
    (IsNoetherian.noetherian _)
  refine ⟨𝓔, fun x k => ?_, fun u o => .trans ⟨fun h P k => (f1 P k u).1 ?_, fun h x k => ?_⟩ (p2 u o)⟩
  · obtain ⟨P, k', rfl⟩ := e1 k
    have dg : ∀ ν ∈ P.support, Finsupp.degree ν ≤ R := fun ν n => (le_totalDegree n).trans (p1 P k').1
    refine polynomial_rings_eq_lem_1320 (mvpoly_poly_card_le_lem_42 (X := (R + 1) ^ K.r 3) (fun ν n => polynomial_rings_eq_lem_1784 (hg _ ((p1 P k').2 ν)).1 (card_prod_mem_lem_46 _ fun i _ => polynomial_rings_eq_lem_1320
      (mvpoly_poly_eq_lem_1596 (mvpoly_poly_eq_lem_2430 _) _) (Nat.mul_le_mul_right 1 ((Finsupp.le_degree i ν).trans (dg ν n))))) (((Finset.card_le_card fun ν n =>
        N.MatrixLinearNs1030.polynomial_rings_mem_lem_214.2 (dg ν n)).trans N.MatrixLinearNs1030.card_ncard_abs_le_lem_12).trans Nat.lt_two_pow_self.le)) ?_
    rw [Finset.card_fin]
    repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad abs_lt_lem_418 | apply core_arithmetic_le_lem_90 abs_lt_lem_418 | apply tensorPower abs_lt_lem_418 | apply linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  · exact (Submodule.span_le (p := RingHom.ker (aeval (R := ℤ) fun o : Option _ => o.elim ζ u).toRingHom)).2 h
      (e2 ▸ Submodule.subset_span ⟨P, k, rfl⟩)
  · obtain ⟨P, k', rfl⟩ := e1 k
    exact (f1 P k' u).2 (h P k')
end PureShimuraBounds.H
