module
public import Proofs.MatrixLinear.MatrixLinearNs2836MatrixLinearNe
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.AbelianHeightsNs546
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module Fintype Matrix

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : PolynomialRingsNs1488 g q) : PolynomialRingsNs1488 g' q :=
  ⟨hq.1.trans h, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hq.2 k)⟩

theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (ht : Exceptional e t) : Exceptional e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

theorem polynomial_rings_prop_lem_1250 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {t : σ → A}
    (ht : Exceptional e t) : Exceptional e (f ∘ t) := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  refine ⟨H, h0, hb, ?_⟩
  have : aeval (f ∘ t) H = f (aeval t H) := by
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  rw [this, hz, map_zero]

theorem abelian_heights_prop_of_mvpoly_poly_lem_40 {σ : Type} {g g' : ℕ} (h : g ≤ g') {I : Ideal (MvPolynomial σ ℤ)}
    (hI : ArtinGaloisNs1256.ArtinGaloisNs2364 g I) : ArtinGaloisNs1256.ArtinGaloisNs2364 g' I := by
  obtain ⟨f, hf, h_mem_hyp_2074⟩ := hI
  refine ⟨fun j => if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < g
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, witt_subspace_prop_of_mvpoly_poly_lem_190 h (hf _).2⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [Bounded2]⟩
  · obtain ⟨a, ha⟩ := h_mem_hyp_2074 F hF
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
    have hle : Ideal.span (Set.range f) ≤ Ideal.span (Set.range fun j : Fin g' =>
        if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0) := by
      refine Ideal.span_mono ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨j, j.2.trans_le h⟩, ?_⟩
      simp [j.2]
    refine ⟨a, ?_⟩
    have : Nat.factorial g' ^ a • F = ((q ^ a : ℕ) : MvPolynomial σ ℤ) * (Nat.factorial g ^ a • F) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, hq, mul_pow]
      push_cast
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hle ha)

variable {𝒞 : Cone} {g : ℕ} {𝓗 : WittSubspaceLawsNs2 𝒞 g}

theorem polynomial_rings_prop_lem_1226 {s s' : ℕ} (h : s ≤ s') (hS : 𝓗.Sized2 s) : 𝓗.Sized2 s' where
  matrix_linear_le_lem_2140 := hS.matrix_linear_le_lem_2140.trans h
  forms := ⟨fun f => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hS.forms.1 f), fun E => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hS.forms.2.1 E),
    fun a e e' c => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hS.forms.2.2.1 a e e' c), fun α => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hS.forms.2.2.2 α)⟩
  generated := abelian_heights_prop_of_mvpoly_poly_lem_40 h hS.generated
  integral := fun y =>
    let ⟨q, hq, hb, hI⟩ := hS.integral y
    ⟨q, hq, witt_subspace_prop_of_mvpoly_poly_lem_18 h hb, hI⟩

theorem polynomial_rings_le_lem_72 {b s s' : ℕ} (h : s ≤ s') (hC : 𝓗.WittSubspaceNs788 b s) : 𝓗.WittSubspaceNs788 b s' :=
  fun p _ hp => hC p (h.trans_lt hp)

theorem polynomial_rings_prop_lem_384 {s s' : ℕ} (h : s ≤ s') {E : ArtinGaloisNs758} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {deriv_sum_eq_of_coeff_lem : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hG : ArtinGaloisNs1996 s E w a₀ T deriv_sum_eq_of_coeff_lem x v) : ArtinGaloisNs1996 s' E w a₀ T deriv_sum_eq_of_coeff_lem x v where
  lin_indep_exists_lem := ⟨hG.lin_indep_exists_lem.1.trans h, hG.lin_indep_exists_lem.2.1.trans h, fun l => abelian_heights_prop_lem_178 h (hG.lin_indep_exists_lem.2.2 l)⟩
  one := hG.one
  free := hG.free
  dual := hG.dual
  mvpoly_poly_eq_lem_874 := hG.mvpoly_poly_eq_lem_874

theorem polynomial_rings_prop_lem_566 {τ τ' K F : Type} [CommRing K] [CommRing F] (f : τ' → τ) {w : τ → K} {w' : τ → F}
    (h : Specialises w w') : Specialises (w ∘ f) (w' ∘ f) := fun P hP => by
  have := h (rename f P) (by rw [aeval_rename]; exact hP)
  rwa [aeval_rename] at this

theorem polynomial_rings_eq_lem_2638 {s : ℕ} {E : ArtinGaloisNs758} [DecidableEq E.τ] {θ η F : Type} [Fintype θ] [Fintype η] [Field F]
    {w : θ ⊕ η → E.K} {a₀ : θ} {T : E.τ → θ} {deriv_sum_eq_of_coeff_lem : E.τ → Derivation ℚ E.K E.K} {x : θ ⊕ η → F}
    {v : E.τ → θ ⊕ η → F} (hG : ArtinGaloisNs1996 s E w (.inl a₀) (.inl ∘ T) deriv_sum_eq_of_coeff_lem x v) :
    ArtinGaloisNs1996 s E (w ∘ .inl) a₀ T deriv_sum_eq_of_coeff_lem (x ∘ .inl) (fun t => v t ∘ .inl) where
  lin_indep_exists_lem := ⟨hG.lin_indep_exists_lem.1, le_trans (by rw [Fintype.card_sum]; exact Nat.le_add_right _ _) hG.lin_indep_exists_lem.2.1,
    fun l => hG.lin_indep_exists_lem.2.2 (.inl l)⟩
  one := hG.one
  free := hG.free
  dual := hG.dual
  mvpoly_poly_eq_lem_874 := by
    have := polynomial_rings_prop_lem_566 (Sum.map Sum.inl (Prod.map id Sum.inl)) hG.mvpoly_poly_eq_lem_874
    convert this using 1 <;> funext q <;> rcases q with q | q <;> rfl

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.AbelianHeightsNs546
