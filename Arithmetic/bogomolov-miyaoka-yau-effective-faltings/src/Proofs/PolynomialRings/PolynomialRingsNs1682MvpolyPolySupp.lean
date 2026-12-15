import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace PolynomialRingsNs472

open MvPolynomial Arithmetic2.V.SchemeSetting

def IsMvpolyPolySuppLePred16 {n : ℕ} (e : ℕ) (g : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ i ∈ Finset.range (e + 1), X 0 ^ (e - i) * homogeneousComponent i g

theorem artin_galois_prop_of_mvpoly_poly_lem_372 {n : ℕ} (e : ℕ) (g : MvPolynomial (Fin (n + 1)) ℂ) :
    (IsMvpolyPolySuppLePred16 e g).IsHomogeneous e := by
  apply IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have := (isHomogeneous_X_pow (R := ℂ) (0 : Fin (n + 1)) (e - i)).mul
    (homogeneousComponent_isHomogeneous i g)
  rwa [Nat.sub_add_cancel hi'] at this

theorem supp_sum_mem_of_mvpoly_poly_lem {n e : ℕ} (g : MvPolynomial (Fin (n + 1)) ℂ) (he : g.totalDegree ≤ e) :
    ∑ i ∈ Finset.range (e + 1), homogeneousComponent i g = g := by
  conv_rhs => rw [← sum_homogeneousComponent g]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_range] at *
    omega
  · intro i _ hi
    apply homogeneousComponent_eq_zero
    simp only [Finset.mem_range] at hi
    omega

theorem polynomial_rings_eq_of_mvpoly_poly_lem_304 {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] (y : Fin (n + 1) → A)
    (hy : y 0 = 1) {e : ℕ} (g : MvPolynomial (Fin (n + 1)) ℂ) (he : g.totalDegree ≤ e) :
    aeval y (IsMvpolyPolySuppLePred16 e g) = aeval y g := by
  conv_rhs => rw [← supp_sum_mem_of_mvpoly_poly_lem g he]
  simp [IsMvpolyPolySuppLePred16, map_sum, hy]

theorem mvpoly_poly_ne_zero_lem_8 {K : Type} [Field K] [Algebra ℂ K] (X : ArtinGaloisNs80 ℂ K)
    (h : MvPolynomial (Fin (X.M + 1)) ℂ) (hh : aeval X.x h ≠ 0) :
    ∃ y, IsArtinGaloisPropPred76 X y ∧ y 0 = 1 ∧ aeval y h ≠ 0 := by
  classical
  set P : Ideal (MvPolynomial (Fin (X.M + 1)) ℂ) := RingHom.ker (aeval (R := ℂ) X.x)
  have : P.IsPrime := RingHom.ker_isPrime _
  have hP : h ∉ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P]
    exact fun hm => hh (RingHom.mem_ker.mp hm)
  simp only [mem_vanishingIdeal_iff, not_forall] at hP
  obtain ⟨y, hy, hyh⟩ := hP
  have h0 : y 0 = 1 := by
    have hm : (MvPolynomial.X 0 - 1 : MvPolynomial (Fin (X.M + 1)) ℂ) ∈ P := by
      rw [RingHom.mem_ker]
      simp [Arithmetic2.V.SchemeSetting.ArtinGaloisNs80.x_zero]
    have := hy _ hm
    simp only [map_sub, aeval_X, map_one] at this
    exact sub_eq_zero.mp this
  refine ⟨y, ⟨fun hz => ?_, fun G e _ hG => hy G (RingHom.mem_ker.mpr hG)⟩, h0, hyh⟩
  have := congrFun hz 0
  simp [h0] at this

end PolynomialRingsNs472

theorem PolynomialRingsNs472 : MvpolyPolyStruct362 := by
  intro K _ _ X
  classical
  refine ⟨fun G e _ core_arithmetic_eq_lem_7230 => ?_, fun T => ?_⟩
  · by_contra coeff_ne_zero_of_val_lem
    obtain ⟨y, hy, -, h_tendsto_hyp_40⟩ := Arithmetic2.PolynomialRingsNs1682.PolynomialRingsNs472.mvpoly_poly_ne_zero_lem_8 X G coeff_ne_zero_of_val_lem
    exact h_tendsto_hyp_40 (core_arithmetic_eq_lem_7230 y hy)
  · have rep : ∀ r : K, ∃ g h : MvPolynomial (Fin (X.M + 1)) ℂ,
        MvPolynomial.aeval X.x h ≠ 0 ∧
          r = MvPolynomial.aeval X.x g / MvPolynomial.aeval X.x h := by
      intro r
      obtain ⟨a, s, ha, hs, hs0, rfl⟩ := polynomial_rings_exists_of_ideal_prime_lem_8 X 0 r
      have hx : (fun i => X.x i / X.x 0) = X.x := by
        funext i
        rw [X.x_zero, div_one]
      rw [Arithmetic2.V.SchemeSetting.ArtinGaloisNs80.artin_galois_eq_lem_7100, hx, Algebra.adjoin_range_eq_range_aeval] at ha hs
      obtain ⟨g, rfl⟩ := (AlgHom.mem_range _).mp ha
      obtain ⟨h, rfl⟩ := (AlgHom.mem_range _).mp hs
      exact ⟨g, h, hs0, rfl⟩
    choose g h hh hr using rep
    have mvpoly_poly_tot_deg_le_lem_206 : MvPolynomial.aeval X.x (∏ r ∈ T, h r) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun r _ => hh r
    obtain ⟨y, hy, hy0, hyh⟩ := Arithmetic2.PolynomialRingsNs1682.PolynomialRingsNs472.mvpoly_poly_ne_zero_lem_8 X _ mvpoly_poly_tot_deg_le_lem_206
    rw [map_prod] at hyh
    refine ⟨y, hy, fun r h_mem_hyp_1330 => ?_⟩
    have hyr : MvPolynomial.aeval y (h r) ≠ 0 := Finset.prod_ne_zero_iff.mp hyh r h_mem_hyp_1330
    set e := max (g r).totalDegree (h r).totalDegree
    have hg : (g r).totalDegree ≤ e := le_max_left _ _
    have hh' : (h r).totalDegree ≤ e := le_max_right _ _
    refine ⟨_, Arithmetic2.PolynomialRingsNs1682.PolynomialRingsNs472.IsMvpolyPolySuppLePred16 e (g r),
      Arithmetic2.PolynomialRingsNs1682.PolynomialRingsNs472.IsMvpolyPolySuppLePred16 e (h r), e,
      Arithmetic2.PolynomialRingsNs1682.PolynomialRingsNs472.artin_galois_prop_of_mvpoly_poly_lem_372 e _,
      Arithmetic2.PolynomialRingsNs1682.PolynomialRingsNs472.artin_galois_prop_of_mvpoly_poly_lem_372 e _, ?_, ?_, rfl⟩
    · rwa [Arithmetic2.PolynomialRingsNs1682.PolynomialRingsNs472.polynomial_rings_eq_of_mvpoly_poly_lem_304 y hy0 _ hh']
    · rw [Arithmetic2.PolynomialRingsNs1682.PolynomialRingsNs472.polynomial_rings_eq_of_mvpoly_poly_lem_304 X.x X.x_zero _ hg,
        Arithmetic2.PolynomialRingsNs1682.PolynomialRingsNs472.polynomial_rings_eq_of_mvpoly_poly_lem_304 X.x X.x_zero _ hh']
      exact hr r

end Arithmetic2.PolynomialRingsNs1682
