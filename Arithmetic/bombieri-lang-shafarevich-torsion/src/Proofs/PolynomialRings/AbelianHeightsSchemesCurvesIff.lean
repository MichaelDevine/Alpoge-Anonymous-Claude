module
public import Proofs.PolynomialRings.AbelianHeightsMatrixExistsPred48

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private theorem schemes_curves_iff_of_mvpoly_poly_lem_10 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    P ∈ mvpolyPolyIdealDef_176 L i τ M ↔
      ∀ z, eval (fun c => matrixDef_362 M τ z c) (P.map i) = 0 := by
  rw [mvpolyPolyIdealDef_176, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => matrixDef_362 M τ z c) P
  rw [MvPolynomial.coe_eval₂Hom, Pi.zero_apply, MvPolynomial.eval_map]
  exact Eq.congr_left h

private theorem polynomial_rings_eq_lem_5366 (hM : 0 < M) (c : CoreArithmeticNs3768 g M) :
    polynomialRingsDef_1190 hM 1 c = c := by
  refine Prod.ext rfl (funext fun j => Fin.ext ?_)
  simp [polynomialRingsDef_1190, Nat.mod_eq_of_lt (c.2 j).isLt]

private theorem polynomial_rings_exists_lem_754 (c : CoreArithmeticNs3768 g M) : IsSumLtPred22 M 1 c = 1 := by
  simp [IsSumLtPred22, Nat.div_eq_of_lt (c.2 _).isLt]

private theorem polynomial_rings_eq_lem_4916 (hM : 0 < M) {L : Type} [Field L] (i : L →+* ℂ)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) (φ : ℂ ≃+* ℂ) (hφ : ∀ a, φ (i a) = i a) :
    φ (IsPolynomialRingsLtPred52 M 1) = IsPolynomialRingsLtPred52 M 1 := by
  obtain ⟨ζ, hζ⟩ := hζ
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero _ hM.ne'
  have hi : IsPrimitiveRoot (i ζ) (M ^ 2) := hζ.map_of_injective i.injective
  have he : IsPrimitiveRoot (IsPolynomialRingsLtPred52 M 1) (M ^ 2) := by
    have := Complex.isPrimitiveRoot_exp (M ^ 2) hM2
    simpa [IsPolynomialRingsLtPred52, mul_div_assoc] using this
  have : NeZero (M ^ 2) := ⟨hM2⟩
  obtain ⟨j, -, hj⟩ := hi.eq_pow_of_pow_eq_one he.pow_eq_one
  rw [← hj, ← map_pow, hφ]

variable (M) in
private theorem polynomial_rings_prop_of_matrix_lem_10 (hM : 0 < M)
    (h_step_hyp_28710 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → matrixDef_668 M τ ≠ 0)
    (hC : IsMvpolyPolyMatrixExistsPred6 g M hM) (hS : IsMatrixExistsPred242 g M)
    (hR : ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      IsMvpolyPolyMatrixMemPred M γ → Siegel τ →
        mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) (matrixMatrixDef_20 γ τ) M = mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ M)
    (hD : MvpolyPolyIdealStruct184) : IsMvpolyPolyIdealExistsPred6 g M := by
  intro τ hτ L _ _ i y hy hζ
  obtain ⟨inf_place_fld_8, h_le_hyp_8596⟩ := hy
  have h_step_hyp_23066 : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) →
      ∀ P ∈ mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ M,
        P.map (φ : ℂ →+* ℂ) ∈ mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ M := by
    intro φ hφ P hP
    obtain ⟨τ', κ, hτ', hθ, hrel⟩ := hC φ 1 (Nat.coprime_one_left M)
      (by simpa using polynomial_rings_eq_lem_4916 hM i hζ φ hφ) (Equiv.refl _)
      (fun c => (polynomial_rings_eq_lem_5366 hM c).symm) τ hτ
    simp only [polynomial_rings_exists_lem_754, one_mul, Equiv.refl_apply] at hθ hrel
    have h_step_hyp_27092 : matrixDef_668 M τ' = (κ * φ inf_place_fld_8) • (i ∘ y) := by
      funext c
      have := congrFun hθ c
      rw [h_le_hyp_8596] at this
      simpa [hφ, mul_assoc] using this
    have h_ne_zero_hyp_370 : inf_place_fld_8 ≠ 0 := by
      rintro rfl
      exact h_step_hyp_28710 τ hτ (by simpa using h_le_hyp_8596)
    have h_step_hyp_2004 : matrixDef_668 M τ' = (κ * φ inf_place_fld_8 / inf_place_fld_8) • matrixDef_668 M τ := by
      rw [h_step_hyp_27092, h_le_hyp_8596, smul_smul, div_mul_cancel₀ _ h_ne_zero_hyp_370]
    have coeff_ne_zero_of_val_lem : κ * φ inf_place_fld_8 / inf_place_fld_8 ≠ 0 := by
      intro h0
      exact h_step_hyp_28710 τ' hτ' (by rw [h_step_hyp_2004, h0, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hS τ τ' hτ hτ' ⟨_, coeff_ne_zero_of_val_lem, h_step_hyp_2004⟩
    rw [← hR γ τ hγ hτ, schemes_curves_iff_of_mvpoly_poly_lem_10, MvPolynomial.map_id]
    rw [schemes_curves_iff_of_mvpoly_poly_lem_10, MvPolynomial.map_id] at hP
    exact (hrel P).mp hP
  have hcomap : Ideal.comap (MvPolynomial.map i) (mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ M) =
      mvpolyPolyIdealDef_176 L i τ M := by
    ext P
    rw [Ideal.mem_comap, schemes_curves_iff_of_mvpoly_poly_lem_10, schemes_curves_iff_of_mvpoly_poly_lem_10, MvPolynomial.map_id]
  rw [← hcomap]
  exact hD L i _ _ h_step_hyp_23066

theorem polynomial_rings_eq_lem_6504 : IsPolynomialRingsExistsPred306 := by
  intro h_step_hyp_28710 hC hS hR hD g
  obtain ⟨M₁, hM₁, h₁⟩ := hC g
  obtain ⟨M₂, hM₂, h₂⟩ := hS g
  obtain ⟨M₃, h_eq_hyp_1848, h₃⟩ := hR g
  obtain ⟨M₄, h_eq_hyp_1144, h₄⟩ := h_step_hyp_28710 g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity, fun M hM hdvd => ?_⟩
  have d₁ : M₁ ∣ M :=
    (Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd))
  have d₂ : M₂ ∣ M :=
    (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd))
  have d₃ : M₃ ∣ M := (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans hdvd)
  have h_step_hyp_28846 : M₄ ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  exact polynomial_rings_prop_of_matrix_lem_10 M hM (h₄ M hM h_step_hyp_28846) (h₁ M hM d₁) (h₂ M hM d₂)
    (fun γ τ hγ hτ => h₃ M hM d₃ γ τ hγ hτ) hD

end Arithmetic2.AbelianHeights
