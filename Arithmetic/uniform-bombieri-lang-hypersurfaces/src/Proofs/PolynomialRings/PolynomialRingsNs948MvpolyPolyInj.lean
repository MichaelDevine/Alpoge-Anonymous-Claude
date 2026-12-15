import Proofs.CoreArithmetic.PolynomialRingsNs948CoreArithmeticNs2390
import Proofs.ArtinGalois.PolynomialRingsNs948ArtinGaloisEq

open Arithmetic2.Hyperbolic MvPolynomial

namespace Arithmetic2.Hyperbolic.PolynomialRingsNs948

variable {k K F : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  [Algebra (MvPolynomial (Fin n) k) K]

theorem mvpoly_poly_inj_prop_lem_12 (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) :
    Function.Injective (algebraMap (MvPolynomial (Fin n) k) K) := by
  intro p q h
  rw [hφ, hφ] at h
  exact (algebraicIndependent_iff_injective_aeval.1 hξ) h

theorem mvpoly_poly_prop_lem_26 (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) :
    Module.IsTorsionFree (MvPolynomial (Fin n) k) K :=
  Module.isTorsionFree_iff_algebraMap_injective.2 (mvpoly_poly_inj_prop_lem_12 hξ hφ)

theorem poly_eq_of_mvpoly_lem_62 (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) (w : K)
    (Q : Polynomial (MvPolynomial (Fin n) k)) : mvpolyPolyDef_778 ξ w Q = Polynomial.aeval w Q := by
  have e : (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom =
      algebraMap (MvPolynomial (Fin n) k) K := RingHom.ext fun p => (hφ p).symm
  rw [mvpolyPolyDef_778, e, Polynomial.aeval_def]

theorem tot_deg_eq_of_mvpoly_poly_lem_10 {l : MvPolynomial (Fin n) k} (hl : l ≠ 0) (N : ℕ) :
    (l ^ N).totalDegree = N * l.totalDegree := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hl) hl, ih]
    ring

theorem mvpoly_poly_coeff_le_lem_16 (h_step_hyp_8570 : MvpolyPolyIrredStruct2) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {J : ℕ} {w : K}
    (h : CoreArithmeticNs2390 k ξ J w) : IsIntegral (MvPolynomial (Fin n) k) w ∧
      ∀ r, ((minpoly (MvPolynomial (Fin n) k) w).coeff r).totalDegree ≤
        J * ((minpoly (MvPolynomial (Fin n) k) w).natDegree - r) := by
  have := mvpoly_poly_prop_lem_26 hξ hφ
  obtain ⟨Q, h_eq_hyp_5318, hQi, h_eq_hyp_7032, hQb⟩ := (h_step_hyp_8570 k K n J ξ w hξ).1 h
  rw [poly_eq_of_mvpoly_lem_62 hφ] at h_eq_hyp_7032
  have hw : IsIntegral (MvPolynomial (Fin n) k) w := ⟨Q, h_eq_hyp_5318, h_eq_hyp_7032⟩
  obtain ⟨c, hc⟩ := minpoly.isIntegrallyClosed_dvd hw h_eq_hyp_7032
  have hcu : IsUnit c := (hQi.isUnit_or_isUnit hc).resolve_left (minpoly.not_isUnit _ _)
  have hQ : minpoly (MvPolynomial (Fin n) k) w = Q :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hw) h_eq_hyp_5318
      ⟨hcu.unit, by rw [IsUnit.unit_spec]; exact hc.symm⟩
  rw [hQ]
  exact ⟨hw, hQb⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_676 (h_step_hyp_8570 : MvpolyPolyIrredStruct2) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {J : ℕ} {w : K}
    (hw : IsIntegral (MvPolynomial (Fin n) k) w)
    (h : ∀ r, ((minpoly (MvPolynomial (Fin n) k) w).coeff r).totalDegree ≤
      J * ((minpoly (MvPolynomial (Fin n) k) w).natDegree - r)) : CoreArithmeticNs2390 k ξ J w := by
  have := mvpoly_poly_prop_lem_26 hξ hφ
  refine (h_step_hyp_8570 k K n J ξ w hξ).2 ⟨minpoly _ w, minpoly.monic hw,
    (minpoly.prime_of_isIntegrallyClosed hw).irreducible, ?_, h⟩
  rw [poly_eq_of_mvpoly_lem_62 hφ]
  exact minpoly.aeval _ w

theorem polynomial_rings_exists_of_mvpoly_poly_lem_74 (h_step_hyp_8570 : MvpolyPolyIrredStruct2) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {w : K}
    (hw : IsIntegral (MvPolynomial (Fin n) k) w) : ∃ J, CoreArithmeticNs2390 k ξ J w := by
  set q := minpoly (MvPolynomial (Fin n) k) w with hq
  refine ⟨(Finset.range (q.natDegree + 1)).sup fun r => (q.coeff r).totalDegree,
    polynomial_rings_prop_of_mvpoly_poly_lem_676 h_step_hyp_8570 hξ hφ hw fun r => ?_⟩
  rw [← hq]
  rcases lt_or_ge r q.natDegree with hr | hr
  · calc (q.coeff r).totalDegree
        ≤ (Finset.range (q.natDegree + 1)).sup fun r => (q.coeff r).totalDegree :=
          Finset.le_sup (f := fun r => (q.coeff r).totalDegree) (Finset.mem_range.2 (by omega))
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  · rcases hr.eq_or_lt with hr | hr
    · rw [← hr, Polynomial.coeff_natDegree, (minpoly.monic hw).leadingCoeff]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hr]
      simp

variable [Field F] [Algebra (MvPolynomial (Fin n) k) F] [IsFractionRing (MvPolynomial (Fin n) k) F]
  [Algebra F K] [IsScalarTower (MvPolynomial (Fin n) k) F K] [FiniteDimensional F K]

theorem mvpoly_poly_tot_deg_le_lem_72 (h_step_hyp_8570 : MvpolyPolyIrredStruct2) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {J : ℕ} {w : K}
    (h : CoreArithmeticNs2390 k ξ J w) : ∃ p : MvPolynomial (Fin n) k, p.totalDegree ≤ J ∧
      Algebra.trace F K w = algebraMap (MvPolynomial (Fin n) k) F p := by
  obtain ⟨hw, hb⟩ := mvpoly_poly_coeff_le_lem_16 h_step_hyp_8570 hξ hφ h
  obtain ⟨N, hN⟩ := artin_galois_eq_lem_4290 (F := F) hw
  refine ⟨(N : MvPolynomial (Fin n) k) * -(minpoly (MvPolynomial (Fin n) k) w).nextCoeff, ?_, hN⟩
  have hnc : (minpoly (MvPolynomial (Fin n) k) w).nextCoeff.totalDegree ≤ J := by
    rw [Polynomial.nextCoeff]
    split_ifs with h0
    · simp
    · have h1 := hb ((minpoly (MvPolynomial (Fin n) k) w).natDegree - 1)
      rwa [show (minpoly (MvPolynomial (Fin n) k) w).natDegree -
        ((minpoly (MvPolynomial (Fin n) k) w).natDegree - 1) = 1 by omega, mul_one] at h1
  refine (totalDegree_mul _ _).trans ?_
  rw [← map_natCast (C : k →+* MvPolynomial (Fin n) k) N, totalDegree_C, totalDegree_neg, zero_add]
  exact hnc

include F in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_480 (h_step_hyp_8570 : MvpolyPolyIrredStruct2) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {l g : MvPolynomial (Fin n) k}
    (hl : Prime l) (val_fld_1682 : l.totalDegree = 1) (hlg : ¬ l ∣ g) {J i : ℕ} {u : K}
    (hw : CoreArithmeticNs2390 k ξ (J + i) (algebraMap (MvPolynomial (Fin n) k) K l ^ i * u))
    (hg : IsIntegral (MvPolynomial (Fin n) k) (algebraMap (MvPolynomial (Fin n) k) K g * u)) :
    CoreArithmeticNs2390 k ξ J u := by
  obtain ⟨hwi, hwb⟩ := mvpoly_poly_coeff_le_lem_16 h_step_hyp_8570 hξ hφ hw
  obtain ⟨hu, IsPolyCoeffNatDegLePred6, h_step_hyp_40776⟩ := coeff_nat_deg_eq_of_prime_lem (F := F) hl hlg hwi hg
  refine polynomial_rings_prop_of_mvpoly_poly_lem_676 h_step_hyp_8570 hξ hφ hu fun r => ?_
  by_cases hc : (minpoly (MvPolynomial (Fin n) k) u).coeff r = 0
  · rw [hc]
    simp
  have h1 := hwb r
  rw [← h_step_hyp_40776 r, ← IsPolyCoeffNatDegLePred6, totalDegree_mul_of_isDomain hc (pow_ne_zero _ hl.ne_zero),
    tot_deg_eq_of_mvpoly_poly_lem_10 hl.ne_zero, val_fld_1682, mul_one, add_mul] at h1
  linarith

end Arithmetic2.Hyperbolic.PolynomialRingsNs948
