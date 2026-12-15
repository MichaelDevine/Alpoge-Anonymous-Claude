import Proofs.PolynomialRings.UCoeffAbsEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.PolynomialRingsNs1370.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 PolynomialRingsNs1702)
open scoped Classical
open PolynomialRingsNs (deg_ne_lem Place)
theorem star {e : ℕ} (ψ : ArtinGaloisNs2890.ArtinGaloisNs82 ArtinGaloisStruct462 1 e) (e0 : 0 < e) : ∃ φ : Φ →ₐ[ArtinGaloisStruct462] Φ, (∀ u, deg_ne_lem ArtinGaloisStruct462 (φ u) = e * deg_ne_lem ArtinGaloisStruct462 u) ∧
    ∃ c ≠ 0, ∀ (G : MatrixLinearNs2040 ArtinGaloisStruct462 1) d, G.IsHomogeneous d → φ (aeval coeff_abs_eq_zero_lem G) = c ^ d * aeval coeff_abs_eq_zero_lem (bind₁ ψ.F G) := by
  have h := polynomial_rings_eq_lem_1240 ψ.hom (toD ψ e0).prop_fld_1726
  have n : aeval coeff_abs_eq_zero_lem (ψ.F 1) ≠ 0 := fun z => ψ.matrix_linear_ne_zero_lem_328 e0 (X_ne_zero 1) ((bind₁_X_right _ _).trans (poly_eq_zero_lem_34 (ψ.hom 1) z))
  obtain ⟨s, hs⟩ : ∃ s, ((aeval coeff_abs_eq_zero_lem (ψ.F 1))⁻¹ • fun i => aeval coeff_abs_eq_zero_lem (ψ.F i)) = ![s, 1] :=
    ⟨_, funext fun i => by fin_cases i; exacts [rfl, inv_mul_cancel₀ n]⟩
  rw [← PolynomialRingsNs.artin_galois_eq_zero_lem_886 _ (inv_ne_zero n), hs] at h
  have t : Transcendental ArtinGaloisStruct462 s := PolynomialRingsNs.matrix_linear_ne_lem_2.2 fun c z => by
    rw [z, polynomial_rings_eq_lem_2624, polynomial_rings_eq_zero_lem_356] at h
    exact (mul_pos (Nat.cast_pos.2 e0) polynomial_rings_le_lem_814).ne h
  obtain ⟨φ, hφ⟩ : ∃ φ : Φ →ₐ[ArtinGaloisStruct462] Φ, φ RatFunc.X = s := ⟨IsFractionRing.liftAlgHom (g := Polynomial.aeval s)
    (transcendental_iff_injective.1 t), by rw [← RatFunc.algebraMap_X]; simp [-RatFunc.algebraMap_X]⟩
  have k : ∀ u, (fun i => φ (![u, 1] i)) = ![φ u, 1] := fun u => funext fun i => by fin_cases i <;> simp
  have linear_recurrence_eq_lem_476 : (fun i => φ (coeff_abs_eq_zero_lem i)) = ![s, 1] := hφ ▸ k _
  have r := mul_right_cancel₀ polynomial_rings_le_lem_814.ne' ((PolynomialRingsNs.linear_recurrence_eq_lem_410 φ coeff_abs_eq_zero_lem).symm.trans (linear_recurrence_eq_lem_476 ▸ h))
  refine ⟨φ, fun u => ?_, _, inv_ne_zero n, fun G d g => ?_⟩
  · have := PolynomialRingsNs.linear_recurrence_eq_lem_410 φ ![u, 1]
    rw [k, polynomial_rings_eq_lem_2624, polynomial_rings_eq_lem_2624, r] at this
    exact_mod_cast this
  · rw [PolynomialRingsNs.polynomial_rings_eq_of_mvpoly_poly_lem_640, linear_recurrence_eq_lem_476, ← hs, PolynomialRingsNs.matrix_linear_eq_lem_5798 g, aeval_bind₁]
theorem lin_indep_card_sum_eq_zero_lem (r : ℕ) (hr : 0 < r) : ∃ K : ℕ, ∀ (G : Fin (r + 1) → MatrixLinearNs2040 ArtinGaloisStruct462 1) (D : ℕ) (T : Finset PolynomialRingsNs244),
    (∀ i, (G i).IsHomogeneous D) → ∑ i, aeval coeff_abs_eq_zero_lem (G i) = 0 → LinearIndependent ArtinGaloisStruct462 (fun i : Fin r => aeval coeff_abs_eq_zero_lem (G i.succ)) →
    (∀ i (a : PolynomialRingsNs244), eval a.rep (G i) = 0 → a ∈ T) → ∀ i, deg_ne_lem ArtinGaloisStruct462 (aeval coeff_abs_eq_zero_lem (G i) / aeval coeff_abs_eq_zero_lem (G 0)) ≤ K * (T.card + 1) := by
  refine ⟨r.choose 2 * ((PolynomialRingsNs.ht ArtinGaloisStruct462 coeff_abs_eq_zero_lem).natAbs + (PolynomialRingsNs.polynomial_rings_prop_of_mvpoly_poly_lem_412 ArtinGaloisStruct462 Φ).natAbs), fun G D T h s l z i => ?_⟩
  have hL := IsHomogeneous.prod T (fun a => matrix_linear_prop_of_mvpoly_poly_lem_16 a.rep) (fun _ => 1) fun a _ => polynomial_rings_iff_lem_338 _
  rw [← Finset.card_eq_sum_ones] at hL
  have h_eq_hyp_7516 := mt (poly_eq_zero_lem_34 hL) (Finset.prod_ne_zero_iff.2 fun a _ z => polynomial_rings_eq_lem_668 (u := 0) a.rep_nonzero (by simp [z, IsDerivEqZeroPred10]))
  have c := PolynomialRingsNs.card_le_lem_814 hL h_eq_hyp_7516 (PolynomialRingsNs.abs_eq_lem_1278 hL h_eq_hyp_7516).toFinset fun v core_arithmetic_eq_lem_15176 => (PolynomialRingsNs.abs_eq_lem_1278 hL h_eq_hyp_7516).mem_toFinset.1 core_arithmetic_eq_lem_15176
  have := (PolynomialRingsNs.artin_galois_le_lem_2252 (k := ArtinGaloisStruct462) _ i 0).trans (PolynomialRingsNs.card_le_of_lin_indep_sum_lem (fun i => aeval coeff_abs_eq_zero_lem (G i)) 1 hr
    (fun _ => one_ne_zero) (by simpa using s) l (PolynomialRingsNs.abs_eq_lem_1278 hL h_eq_hyp_7516).toFinset fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨x, hx⟩ := v.polynomial_rings_exists_lem_780 polynomial_rings_ne_zero_lem_78
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ArtinGaloisStruct462 x hx.1
      have k : ∀ i, v.nat_deg_exists_lem (aeval coeff_abs_eq_zero_lem (G i)) = D * v.artinGaloisDef_1198 coeff_abs_eq_zero_lem := fun i => by
        have a : ¬ v.ArtinGaloisNs3068 (aeval coeff_abs_eq_zero_lem (G i)) (D * v.artinGaloisDef_1198 coeff_abs_eq_zero_lem + 1) := fun a => core_arithmetic_eq_lem_15176 ((PolynomialRingsNs.abs_eq_lem_1278 hL h_eq_hyp_7516).mem_toFinset.2
          ((hx.polynomial_rings_iff_lem_258 hL).2 ((map_prod _ _ _).trans (Finset.prod_eq_zero (z i (.mk ArtinGaloisStruct462 x hx.1) (by
            rw [← hu, Units.smul_def, matrix_linear_eq_lem_136 (h i), (hx.polynomial_rings_iff_lem_258 (h i)).1 ((Place.polynomial_rings_iff_lem_258 (h i)).2 a), mul_zero]))
            ((polynomial_rings_iff_lem_148 (Projectivization.rep_nonzero _) hx.1).2 (Projectivization.mk_rep _).symm)))))
        have b := (Place.polynomial_rings_iff_lem_258 (h i)).1 (v.polynomial_rings_le_of_mvpoly_poly_lem_182 coeff_abs_eq_zero_lem _)
        rw [Place.artin_galois_iff_lem_442, not_or] at a
        have := (v.artin_galois_iff_lem_16 a.1).1 b
        omega
      exact fun i j => (k i).trans (k j).symm)
  zify
  refine this.trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  nlinarith [abs_of_pos polynomial_rings_le_lem_814, neg_abs_le (PolynomialRingsNs.polynomial_rings_prop_of_mvpoly_poly_lem_412 ArtinGaloisStruct462 Φ), abs_nonneg (PolynomialRingsNs.polynomial_rings_prop_of_mvpoly_poly_lem_412 ArtinGaloisStruct462 Φ), polynomial_rings_le_lem_814, Nat.cast_nonneg (α := ℤ) T.card]

end ArtinGaloisNs2890.PolynomialRingsNs1370.U
