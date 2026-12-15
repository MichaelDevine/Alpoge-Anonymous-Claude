module
public import Mathlib

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs260

private theorem core_arithmetic_eq_of_inj_lem_102 {R S k : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [Field k] [IsAlgClosed k] (ev : R →+* k)
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : Function.Surjective ev) (det_exists_lem_30 : RingHom.ker (algebraMap R S) ≤ RingHom.ker ev) :
    ∃ ψ : S →+* k, ψ.comp (algebraMap R S) = ev := by
  have : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective ev matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨Q, hQ, h_le_hyp_10838⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (RingHom.ker ev) det_exists_lem_30
  have := hQ
  let : Field (S ⧸ Q) := Ideal.Quotient.field Q
  let e₁ : R ⧸ Q.comap (algebraMap R S) ≃+* k :=
    (Ideal.quotEquivOfEq h_le_hyp_10838).trans (RingHom.quotientKerEquivOfSurjective matrix_linear_eq_of_mvpoly_poly_lem_12)
  have he₁ : ∀ r : R, e₁.symm (ev r) = Ideal.Quotient.mk _ r := fun r => by
    rw [RingEquiv.symm_apply_eq]
    rfl
  let g : k →+* S ⧸ Q := (Ideal.quotientMap Q (algebraMap R S) le_rfl).comp e₁.symm.toRingHom
  have hg : g.IsIntegral :=
    RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ e₁.symm.surjective)
      (RingHom.IsIntegral.quotient _ fun x => Algebra.IsIntegral.isIntegral x)
  let e := RingEquiv.ofBijective g (IsAlgClosed.ringHom_bijective_of_isIntegral g hg)
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun r => ?_⟩
  change e.symm (Ideal.Quotient.mk Q (algebraMap R S r)) = ev r
  rw [RingEquiv.symm_apply_eq]
  change _ = Ideal.quotientMap Q (algebraMap R S) le_rfl (e₁.symm (ev r))
  rw [he₁, Ideal.quotientMap_mk]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_594 {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    {s : ℕ} (z : Fin s → A) (hz : AlgebraicIndependent ℂ z)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range z)) A) (P : A)
    (μ : Polynomial (MvPolynomial (Fin s) ℂ)) (hμ : Polynomial.eval₂ (MvPolynomial.aeval z).toRingHom P μ = 0)
    (hirr : Irreducible (μ.map (algebraMap (MvPolynomial (Fin s) ℂ) (FractionRing (MvPolynomial (Fin s) ℂ))))) :
    ∃ h : MvPolynomial (Fin s) ℂ, h ≠ 0 ∧ ∀ z₀ : Fin s → ℂ, MvPolynomial.eval z₀ h ≠ 0 → ∀ p₀ : ℂ,
      (μ.map (MvPolynomial.eval z₀)).eval p₀ = 0 → ∃ φ : A →ₐ[ℂ] ℂ, (∀ i, φ (z i) = z₀ i) ∧ φ P = p₀ := by
  classical
  set ι : MvPolynomial (Fin s) ℂ →ₐ[ℂ] A := MvPolynomial.aeval z with h_step_hyp_33100
  have hι : Function.Injective ι := hz
  let _ : Algebra (MvPolynomial (Fin s) ℂ) A := ι.toRingHom.toAlgebra
  have h_step_hyp_51844 : ∀ a : A, IsAlgebraic (MvPolynomial (Fin s) ℂ) a := fun a =>
    IsAlgebraic.of_ringHom_of_comp_eq
      (hz.aevalEquiv.toRingEquiv.toRingHom : MvPolynomial (Fin s) ℂ →+* Algebra.adjoin ℂ (Set.range z))
      (RingHom.id A) (halg.isAlgebraic a) hz.aevalEquiv.surjective Function.injective_id
      (RingHom.ext fun p => hz.algebraMap_aevalEquiv p)
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  choose y hy0 h_step_hyp_7018 using fun a : A => (h_step_hyp_51844 a).exists_integral_multiple
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  refine ⟨μ.leadingCoeff * ∏ t ∈ T, y t, mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hμ0)
    (Finset.prod_ne_zero_iff.2 fun t _ => hy0 t), ?_⟩
  set h := μ.leadingCoeff * ∏ t ∈ T, y t
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hμ0)
    (Finset.prod_ne_zero_iff.2 fun t _ => hy0 t)
  intro z₀ hz₀ p₀ hp₀
  obtain ⟨j, hj⟩ : ∃ j : Localization.Away h →+* Localization.Away (ι h),
      ∀ b, j (algebraMap _ _ b) = algebraMap A _ (ι b) :=
    ⟨IsLocalization.Away.lift h (g := (algebraMap A (Localization.Away (ι h))).comp ι.toRingHom)
      (IsLocalization.Away.algebraMap_isUnit (ι h)), fun b => IsLocalization.Away.lift_eq _ _ _⟩
  obtain ⟨abelianHeightsDef_758, h_step_hyp_53752⟩ : ∃ abelianHeightsDef_758 : Localization.Away h →+* ℂ,
      ∀ b, abelianHeightsDef_758 (algebraMap _ _ b) = MvPolynomial.eval z₀ b :=
    ⟨IsLocalization.Away.lift h (g := MvPolynomial.eval z₀) hz₀.isUnit,
      fun b => IsLocalization.Away.lift_eq _ _ _⟩
  let ArtinGaloisNs1868 := algebraMap A (Localization.Away (ι h)) P
  let _ : Algebra (Polynomial (Localization.Away h)) (Localization.Away (ι h)) :=
    (Polynomial.eval₂RingHom j ArtinGaloisNs1868).toAlgebra
  have h_step_hyp_2784 : ∀ r, algebraMap (Polynomial (Localization.Away h)) (Localization.Away (ι h)) r =
      r.eval₂ j ArtinGaloisNs1868 := fun _ => rfl
  have hC : ∀ b, algebraMap (Polynomial (Localization.Away h)) (Localization.Away (ι h))
      (Polynomial.C (algebraMap _ _ b)) = algebraMap A _ (ι b) := by
    intro b
    rw [h_step_hyp_2784, Polynomial.eval₂_C, hj]
  have hunit : ∀ b, IsUnit (algebraMap (MvPolynomial (Fin s) ℂ) (Localization.Away h) b) →
      ∃ r, algebraMap (Polynomial (Localization.Away h)) (Localization.Away (ι h)) r *
        algebraMap A _ (ι b) = 1 := by
    intro b hb
    refine ⟨Polynomial.C ↑hb.unit⁻¹, ?_⟩
    rw [h_step_hyp_2784, Polynomial.eval₂_C, ← hj, ← map_mul, hb.val_inv_mul, map_one]
  have hintA : ∀ a : A, IsIntegral (Polynomial (Localization.Away h))
      (algebraMap A (Localization.Away (ι h)) a) := by
    intro a
    have ha : a ∈ Algebra.adjoin ℂ (T : Set A) := hT ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem t ht =>
      have polynomial_rings_le_lem_1006 : IsIntegral (Polynomial (Localization.Away h))
          (algebraMap A (Localization.Away (ι h)) (y t • t)) :=
        (h_step_hyp_7018 t).map_of_comp_eq (Polynomial.C.comp (algebraMap (MvPolynomial (Fin s) ℂ) (Localization.Away h))) _
          (RingHom.ext fun b => hC b)
      obtain ⟨r, hr⟩ := hunit (y t) (IsLocalization.Away.isUnit_of_dvd h
        (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem y ht) _))
      refine IsIntegral.of_mul_unit hr ?_
      rw [← map_mul, mul_comm]
      exact polynomial_rings_le_lem_1006
    | algebraMap c =>
      have : algebraMap A (Localization.Away (ι h)) (algebraMap ℂ A c) =
          algebraMap (Polynomial (Localization.Away h)) _
            (Polynomial.C (algebraMap _ _ (MvPolynomial.C c : MvPolynomial (Fin s) ℂ))) := by
        rw [hC, h_step_hyp_33100, MvPolynomial.aeval_C]
      rw [this]
      exact isIntegral_algebraMap
    | add a b _ _ ha hb =>
      rw [map_add _ a b]
      exact ha.add hb
    | mul a b _ _ ha hb =>
      rw [map_mul _ a b]
      exact ha.mul hb
  have hint : Algebra.IsIntegral (Polynomial (Localization.Away h)) (Localization.Away (ι h)) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (ι h)) x
    dsimp only
    obtain ⟨r, hr⟩ := hunit (h ^ n) (by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit h).pow n)
    rw [map_pow ι] at hr
    refine IsIntegral.of_mul_unit hr ?_
    convert hintA a using 1
    exact IsLocalization.mk'_spec _ _ _
  let ev : Polynomial (Localization.Away h) →+* ℂ := Polynomial.eval₂RingHom abelianHeightsDef_758 p₀
  have h_eq_hyp_8762 : ∀ b, ev (Polynomial.C (algebraMap _ _ b)) = MvPolynomial.eval z₀ b := by
    intro b
    simp [ev, h_step_hyp_53752]
  have hsurj : Function.Surjective ev := fun c =>
    ⟨_, (h_eq_hyp_8762 (MvPolynomial.C c)).trans (MvPolynomial.eval_C c)⟩
  have h_inj_hyp_308 : Function.Injective (algebraMap (MvPolynomial (Fin s) ℂ) (Localization.Away h)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors infPlaceFinPlaceDiscrDef)
  have : IsDomain (Localization.Away h) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors infPlaceFinPlaceDiscrDef)
  have hℓ : IsUnit (algebraMap (MvPolynomial (Fin s) ℂ) (Localization.Away h) μ.leadingCoeff) :=
    IsLocalization.Away.isUnit_of_dvd h (dvd_mul_right _ _)
  set μ' := Polynomial.C (↑hℓ.unit⁻¹ : Localization.Away h) *
    μ.map (algebraMap _ (Localization.Away h)) with hμ'
  have h_step_hyp_18768 : μ'.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by
    rw [Polynomial.leadingCoeff_map_of_injective h_inj_hyp_308, hℓ.val_inv_mul])
  have h_deg_hyp_6 : μ'.degree = μ.degree := by
    rw [hμ', Polynomial.degree_C_mul (Units.ne_zero _),
      Polynomial.degree_map_eq_of_injective h_inj_hyp_308]
  have h_step_hyp_28680 : ev μ' = 0 := by
    change Polynomial.eval₂ abelianHeightsDef_758 p₀ μ' = 0
    rw [hμ', Polynomial.eval₂_mul, Polynomial.eval₂_map,
      show abelianHeightsDef_758.comp (algebraMap _ _) = MvPolynomial.eval z₀ from RingHom.ext h_step_hyp_53752,
      ← Polynomial.eval_map (MvPolynomial.eval z₀), hp₀, mul_zero]
  have h_step_hyp_25052 : algebraMap _ (Localization.Away (ι h)) μ' = 0 := by
    rw [h_step_hyp_2784, hμ', Polynomial.eval₂_mul, Polynomial.eval₂_map,
      show j.comp (algebraMap _ _) = (algebraMap A _).comp ι.toRingHom from RingHom.ext hj,
      ← Polynomial.hom_eval₂, hμ, map_zero, mul_zero]
  have det_exists_lem_30 : RingHom.ker (algebraMap (Polynomial (Localization.Away h)) (Localization.Away (ι h))) ≤
      RingHom.ker ev := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    have log_height_le_lem_26 := Polynomial.modByMonic_add_div f μ'
    set r := f.modByMonic μ'
    have hr0 : algebraMap _ (Localization.Away (ι h)) r = 0 := by
      rw [← log_height_le_lem_26, map_add (algebraMap _ (Localization.Away (ι h))),
        map_mul (algebraMap _ (Localization.Away (ι h))), h_step_hyp_25052, zero_mul, add_zero] at hf
      exact hf
    suffices r = 0 by
      rw [← log_height_le_lem_26, map_add ev, map_mul ev, h_step_hyp_28680, zero_mul, add_zero, this, map_zero]
    by_contra h_eq_hyp_4180
    have h_eq_hyp_3748 := IsFractionRing.injective A (FractionRing A)
    have h_inj_hyp_78 := IsFractionRing.injective (MvPolynomial (Fin s) ℂ)
      (FractionRing (MvPolynomial (Fin s) ℂ))
    obtain ⟨κ, hκ⟩ : ∃ κ : FractionRing (MvPolynomial (Fin s) ℂ) →+* FractionRing A,
        ∀ b, κ (algebraMap _ _ b) = algebraMap A _ (ι b) :=
      ⟨IsFractionRing.lift (g := (algebraMap A (FractionRing A)).comp ι.toRingHom)
        (h_eq_hyp_3748.comp hι), fun b => IsFractionRing.lift_algebraMap _ _⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : Localization.Away h →+* FractionRing (MvPolynomial (Fin s) ℂ),
        ∀ b, σ (algebraMap _ _ b) = algebraMap _ _ b :=
      ⟨IsLocalization.Away.lift h (g := algebraMap _ (FractionRing (MvPolynomial (Fin s) ℂ)))
        ((map_ne_zero_iff _ h_inj_hyp_78).2 infPlaceFinPlaceDiscrDef).isUnit, fun b => IsLocalization.Away.lift_eq _ _ _⟩
    have h_ne_zero_hyp_546 : ι h ≠ 0 := fun e => infPlaceFinPlaceDiscrDef (hι (by rw [e, map_zero]))
    obtain ⟨τ, hτ⟩ : ∃ τ : Localization.Away (ι h) →+* FractionRing A,
        ∀ a, τ (algebraMap _ _ a) = algebraMap A _ a :=
      ⟨IsLocalization.Away.lift (ι h) (g := algebraMap A (FractionRing A))
        ((map_ne_zero_iff _ h_eq_hyp_3748).2 h_ne_zero_hyp_546).isUnit, fun a => IsLocalization.Away.lift_eq _ _ _⟩
    have hcomm : κ.comp σ = τ.comp j := IsLocalization.ringHom_ext (Submonoid.powers h)
      (RingHom.ext fun b => by simp only [RingHom.comp_apply, hσ, hκ, hj, hτ])
    have h_inj_hyp_160 : Function.Injective σ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨⟨b, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) x
      dsimp only at hx ⊢
      have e := congrArg σ (IsLocalization.mk'_spec (Localization.Away h) b m)
      rw [map_mul, hx, zero_mul, hσ, eq_comm, map_eq_zero_iff _ h_inj_hyp_78] at e
      rw [e, IsLocalization.mk'_zero]
    let _ : Algebra (FractionRing (MvPolynomial (Fin s) ℂ)) (FractionRing A) := κ.toAlgebra
    have hμK : Polynomial.aeval (algebraMap A (FractionRing A) P)
        (μ.map (algebraMap _ (FractionRing (MvPolynomial (Fin s) ℂ)))) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      change Polynomial.eval₂ (κ.comp _) _ μ = 0
      rw [show κ.comp (algebraMap _ _) = (algebraMap A (FractionRing A)).comp ι.toRingHom from
        RingHom.ext hκ, ← Polynomial.hom_eval₂, hμ, map_zero]
    have h_norm_le_hyp_162 : Polynomial.aeval (algebraMap A (FractionRing A) P) (r.map σ) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      change Polynomial.eval₂ (κ.comp σ) _ r = 0
      rw [hcomm, ← hτ P, ← Polynomial.hom_eval₂, ← h_step_hyp_2784, hr0, map_zero]
    have IsPolyCoeffNatDegLePred6 := Polynomial.degree_le_of_dvd (minpoly.dvd _ _ h_norm_le_hyp_162)
      ((Polynomial.map_ne_zero_iff h_inj_hyp_160).2 h_eq_hyp_4180)
    rw [← minpoly.eq_of_irreducible hirr hμK,
      Polynomial.degree_mul_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hirr.ne_zero)),
      Polynomial.degree_map_eq_of_injective h_inj_hyp_78,
      Polynomial.degree_map_eq_of_injective h_inj_hyp_160] at IsPolyCoeffNatDegLePred6
    have hlt := Polynomial.degree_modByMonic_lt f h_step_hyp_18768
    rw [h_deg_hyp_6] at hlt
    exact lt_irrefl _ (IsPolyCoeffNatDegLePred6.trans_lt hlt)
  obtain ⟨ψ, hψ⟩ := core_arithmetic_eq_of_inj_lem_102 ev hsurj det_exists_lem_30
  have h_step_hyp_58592 : ∀ b, ψ (algebraMap A (Localization.Away (ι h)) (ι b)) = MvPolynomial.eval z₀ b := by
    intro b
    rw [← hC, ← RingHom.comp_apply, hψ, h_eq_hyp_8762]
  refine ⟨{ ψ.comp (algebraMap A (Localization.Away (ι h))) with commutes' := fun c => ?_ },
    fun i => ?_, ?_⟩
  · change ψ (algebraMap A _ (algebraMap ℂ A c)) = c
    rw [show algebraMap ℂ A c = ι (MvPolynomial.C c) by rw [h_step_hyp_33100, MvPolynomial.aeval_C], h_step_hyp_58592,
      MvPolynomial.eval_C]
  · change ψ (algebraMap A _ (z i)) = z₀ i
    rw [show z i = ι (MvPolynomial.X i) by rw [h_step_hyp_33100, MvPolynomial.aeval_X], h_step_hyp_58592,
      MvPolynomial.eval_X]
  · change ψ (algebraMap A _ P) = p₀
    rw [show algebraMap A (Localization.Away (ι h)) P =
      algebraMap (Polynomial (Localization.Away h)) _ Polynomial.X from
        (Polynomial.eval₂_X _ _).symm, ← RingHom.comp_apply, hψ]
    simp [ev]

end Arithmetic2.PolynomialRingsNs260
