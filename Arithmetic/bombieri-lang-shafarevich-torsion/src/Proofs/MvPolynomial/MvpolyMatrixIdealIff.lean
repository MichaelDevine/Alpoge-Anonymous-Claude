module
public import Proofs.NumberField.NumberFieldMvpolyMatrix25

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

private theorem eval_iff_of_mvpoly_lem_6 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (aux_sym_10374 g M) L) :
    P ∈ mvpolyMatrixIdealDef_10 L i τ M ↔
      ∀ z, eval (fun c => aux_sym_3667 M τ z c) (P.map i) = 0 := by
  rw [mvpolyMatrixIdealDef_10, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => aux_sym_3667 M τ z c) P
  rw [MvPolynomial.coe_eval₂Hom, Pi.zero_apply, MvPolynomial.eval_map]
  exact Eq.congr_left h

private theorem aux_eq_lem_11982 (hM : 0 < M) (c : aux_sym_10374 g M) :
    auxDef_13416 hM 1 c = c := by
  refine Prod.ext rfl (funext fun j => Fin.ext ?_)
  simp [auxDef_13416, Nat.mod_eq_of_lt (c.2 j).isLt]

private theorem aux_eq_lem_14654 (c : aux_sym_10374 g M) : complexExpSumDef_5 M 1 c = 1 := by
  simp [complexExpSumDef_5, Nat.div_eq_of_lt (c.2 _).isLt]

private theorem eq_of_ring_hom_complex_lem_72 (hM : 0 < M) {L : Type} [Field L] (i : L →+* ℂ)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) (φ : ℂ ≃+* ℂ) (hφ : ∀ a, φ (i a) = i a) :
    φ (complexExpDef_8 M 1) = complexExpDef_8 M 1 := by
  obtain ⟨ζ, hζ⟩ := hζ
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero _ hM.ne'
  have hi : IsPrimitiveRoot (i ζ) (M ^ 2) := hζ.map_of_injective i.injective
  have he : IsPrimitiveRoot (complexExpDef_8 M 1) (M ^ 2) := by
    have := Complex.isPrimitiveRoot_exp (M ^ 2) hM2
    simpa [complexExpDef_8, mul_div_assoc] using this
  have : NeZero (M ^ 2) := ⟨hM2⟩
  obtain ⟨j, -, hj⟩ := hi.eq_pow_of_pow_eq_one he.pow_eq_one
  rw [← hj, ← map_pow, hφ]

variable (M) in
private theorem of_matrix_ring_hom_lem_2 (hM : 0 < M)
    (h_step_25364 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixComplexDef_138 M τ ≠ 0)
    (hC : mvpolyMatrixRingHomDef g M hM) (hS : matrixComplexDef_196 g M)
    (hR : ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      matrixDef_304 M γ → AuxNs1421 τ →
        mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) (matrixComplexDef_3 γ τ) M = mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M)
    (hD : numberFieldMvpolyIdealDef_14) : numberFieldMvpolyMatrixDef_7 g M := by
  intro τ hτ L _ _ i y hy hζ
  obtain ⟨aux_sym_6518, h_step_30784⟩ := hy
  have h_step_20424 : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) →
      ∀ P ∈ mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M,
        P.map (φ : ℂ →+* ℂ) ∈ mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M := by
    intro φ hφ P hP
    obtain ⟨τ', κ, hτ', hθ, hrel⟩ := hC φ 1 (Nat.coprime_one_left M)
      (by simpa using eq_of_ring_hom_complex_lem_72 hM i hζ φ hφ) (Equiv.refl _)
      (fun c => (aux_eq_lem_11982 hM c).symm) τ hτ
    simp only [aux_eq_lem_14654, one_mul, Equiv.refl_apply] at hθ hrel
    have h_step_23956 : matrixComplexDef_138 M τ' = (κ * φ aux_sym_6518) • (i ∘ y) := by
      funext c
      have := congrFun hθ c
      rw [h_step_30784] at this
      simpa [hφ, mul_assoc] using this
    have h_step_11041 : aux_sym_6518 ≠ 0 := by
      rintro rfl
      exact h_step_25364 τ hτ (by simpa using h_step_30784)
    have h_step_1732 : matrixComplexDef_138 M τ' = (κ * φ aux_sym_6518 / aux_sym_6518) • matrixComplexDef_138 M τ := by
      rw [h_step_23956, h_step_30784, smul_smul, div_mul_cancel₀ _ h_step_11041]
    have aux_sym_8036 : κ * φ aux_sym_6518 / aux_sym_6518 ≠ 0 := by
      intro h0
      exact h_step_25364 τ' hτ' (by rw [h_step_1732, h0, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hS τ τ' hτ hτ' ⟨_, aux_sym_8036, h_step_1732⟩
    rw [← hR γ τ hγ hτ, eval_iff_of_mvpoly_lem_6, MvPolynomial.map_id]
    rw [eval_iff_of_mvpoly_lem_6, MvPolynomial.map_id] at hP
    exact (hrel P).mp hP
  have hcomap : Ideal.comap (MvPolynomial.map i) (mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M) =
      mvpolyMatrixIdealDef_10 L i τ M := by
    ext P
    rw [Ideal.mem_comap, eval_iff_of_mvpoly_lem_6, eval_iff_of_mvpoly_lem_6, MvPolynomial.map_id]
  rw [← hcomap]
  exact hD L i _ _ h_step_20424

theorem aux_lem_29103 : auxDef_8572 := by
  intro h_step_25364 hC hS hR hD g
  obtain ⟨M₁, hM₁, h₁⟩ := hC g
  obtain ⟨M₂, hM₂, h₂⟩ := hS g
  obtain ⟨M₃, h_step_10582, h₃⟩ := hR g
  obtain ⟨M₄, h_step_6531, h₄⟩ := h_step_25364 g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity, fun M hM hdvd => ?_⟩
  have d₁ : M₁ ∣ M :=
    (Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd))
  have d₂ : M₂ ∣ M :=
    (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd))
  have d₃ : M₃ ∣ M := (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans hdvd)
  have h_step_25487 : M₄ ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  exact of_matrix_ring_hom_lem_2 M hM (h₄ M hM h_step_25487) (h₁ M hM d₁) (h₂ M hM d₂)
    (fun γ τ hγ hτ => h₃ M hM d₃ γ τ hγ hτ) hD

end aux_sym_5167.aux_sym_6953
