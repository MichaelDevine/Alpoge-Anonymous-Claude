import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open MvPolynomial

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs2018

open Arithmetic2.MilnorWood.PolynomialRingsNs482

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_662 {σ R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {P : MvPolynomial σ R} {n : ℕ} (h : P.IsHomogeneous n) (c : B) (x : σ → B) :
    aeval (c • x) P = c ^ n * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    IsPolyCoeffNatDegLePred6]
  ring

private lemma artin_galois_eq_of_mvpoly_poly_lem_134 {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : PolynomialRingsNs232 B) : value_2 Δ (map f G) = f (value_2 Δ G) := by
  simp only [value_2, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ B)) (algebraMap ℤ C)]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_226 {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    {P : MvPolynomial (Fin 3) B} {n : ℕ} (h : P.IsHomogeneous n) (c : C) (Y : Fin 3 → B) :
    aeval (c • fun k => f (Y k)) (map f P) = c ^ n * f (eval Y P) := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 (h.map f)]
  congr 1
  rw [aeval_def, eval₂_map, MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left]
  rfl

theorem schemes_curves_eq_of_ideal_lem_12 (hsq : PolynomialRingsNs1300) {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ)
    (hΔ : IsSuppCoeffSumIffPred δ Δ) {A K : Type} [CommRing A] [Field K] (ι : A →+* K) {G : PolynomialRingsNs232 A}
    (hG : G.IsHomogeneous δ) {Y : Fin 3 → A} (hY : eval Y G = 0) {t : K}
    (ht : ∀ k, t * ι (eval Y (pderiv k G)) ∈ ι.range) (j : Fin 3) :
    (∃ (n : ℕ) (a : A), t ^ 2 * ι (value_2 Δ G) * ι (Y j) ^ n = ι a) ∧
      ∃ (n : ℕ) (a : A), t * ι (value_2 Δ G) * ι (Y j) ^ n = ι a := by
  by_cases h0 : ι (Y j) = 0
  · exact ⟨⟨1, 0, by simp [h0]⟩, ⟨1, 0, by simp [h0]⟩⟩
  have hu : IsUnit (ι (Y j)) := isUnit_iff_ne_zero.mpr h0
  let R := Localization.Away (Y j)
  let φ : R →+* K := IsLocalization.Away.lift (Y j) hu
  have hφ : ∀ a : A, φ (algebraMap A R a) = ι a := IsLocalization.Away.lift_eq (Y j) hu
  let u : R := IsLocalization.Away.invSelf (Y j)
  let x : Fin 3 → R := u • fun k => algebraMap A R (Y k)
  let MatrixLinearNs1452 : PolynomialRingsNs232 R := map (algebraMap A R) G
  let S : Subring K := φ.range
  have h_inj_hyp_178 : ∀ a : A, ι a ∈ S := fun a => ⟨algebraMap A R a, hφ a⟩
  have h_step_hyp_32750 : ∀ r : R, φ r ∈ S := fun r => ⟨r, rfl⟩
  have hx : x j = 1 := by
    simp only [x, Pi.smul_apply, smul_eq_mul, u]
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (Y j)
  have h_log_height_hyp_54 : ∀ k, deriv_sum_eq_lem_42 MatrixLinearNs1452 x k = u ^ (δ - 1) * algebraMap A R (eval Y (pderiv k G)) := by
    intro k
    simp only [deriv_sum_eq_lem_42, MatrixLinearNs1452, x]
    rw [pderiv_map, polynomial_rings_eq_of_mvpoly_poly_lem_226 (algebraMap A R) hG.pderiv u Y]
  have witt_subspace_eq_zero_lem_174 : eval x MatrixLinearNs1452 = 0 := by
    have h := polynomial_rings_eq_of_mvpoly_poly_lem_226 (algebraMap A R) hG u Y
    change (aeval x) MatrixLinearNs1452 = 0
    simp only [MatrixLinearNs1452, x]
    rw [h, hY, map_zero, mul_zero]
  let I : Ideal R := Ideal.span (Set.range (deriv_sum_eq_lem_42 MatrixLinearNs1452 x))
  have h_ideal_eq_hyp_6 := (hsq δ Δ hδ hΔ R MatrixLinearNs1452 x j I (hG.map _) hx (fun k => Ideal.subset_span ⟨k, rfl⟩)).1 witt_subspace_eq_zero_lem_174
  have zmodDef_48 : φ (value_2 Δ MatrixLinearNs1452) = ι (value_2 Δ G) := by
    simp only [MatrixLinearNs1452]
    rw [artin_galois_eq_of_mvpoly_poly_lem_134, hφ]
  let T : Ideal R :=
    { carrier := {z | t * φ z ∈ S}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
        exact S.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, mul_zero]; exact S.zero_mem
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        rw [mul_left_comm]
        exact S.mul_mem (h_step_hyp_32750 c) hz }
  let MatrixLinearNs352 : Ideal R :=
    { carrier := {z | t ^ 2 * φ z ∈ S}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
        exact S.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, mul_zero]; exact S.zero_mem
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        rw [mul_left_comm]
        exact S.mul_mem (h_step_hyp_32750 c) hz }
  have h_subset_hyp_46 : I ≤ T := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    show t * φ (deriv_sum_eq_lem_42 MatrixLinearNs1452 x k) ∈ S
    rw [h_log_height_hyp_54, map_mul, map_pow, hφ, mul_left_comm]
    obtain ⟨a, ha⟩ := ht k
    refine S.mul_mem (S.pow_mem (h_step_hyp_32750 u) _) ?_
    rw [← ha]
    exact h_inj_hyp_178 a
  have h_le_hyp_9750 : I ^ 2 ≤ MatrixLinearNs352 := by
    rw [pow_two]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    show t ^ 2 * φ (a * b) ∈ S
    have h1 : t * φ a ∈ S := h_subset_hyp_46 ha
    have h2 : t * φ b ∈ S := h_subset_hyp_46 hb
    rw [map_mul, show t ^ 2 * (φ a * φ b) = (t * φ a) * (t * φ b) by ring]
    exact S.mul_mem h1 h2
  have h_mem_hyp_2744 : t * φ (value_2 Δ MatrixLinearNs1452) ∈ S := h_subset_hyp_46 (Ideal.pow_le_self two_ne_zero h_ideal_eq_hyp_6)
  have h_mem_hyp_668 : t ^ 2 * φ (value_2 Δ MatrixLinearNs1452) ∈ S := h_le_hyp_9750 h_ideal_eq_hyp_6
  rw [zmodDef_48] at h_mem_hyp_2744 h_mem_hyp_668
  have h_step_hyp_50840 : ∀ s ∈ S, ∃ (n : ℕ) (a : A), s * ι (Y j) ^ n = ι a := by
    rintro s ⟨r, rfl⟩
    obtain ⟨⟨a, ⟨y, hy⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Y j)) r
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hy
    refine ⟨n, a, ?_⟩
    have := congrArg φ (IsLocalization.mk'_spec R a (⟨Y j ^ n, hy⟩ : Submonoid.powers (Y j)))
    rw [map_mul, hφ, hφ, map_pow] at this
    exact this
  exact ⟨h_step_hyp_50840 _ h_mem_hyp_668, h_step_hyp_50840 _ h_mem_hyp_2744⟩

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.PolynomialRingsNs2032.PolynomialRingsNs2018
