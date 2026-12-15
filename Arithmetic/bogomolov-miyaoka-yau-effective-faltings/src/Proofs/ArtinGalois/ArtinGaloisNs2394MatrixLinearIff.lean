module
public import Proofs.PolynomialRings.PolynomialRingsNs1982PolynomialRingsNe
public import Proofs.PolynomialRings.ArtinGaloisNs2394MvpolyPolyExists
public import Proofs.ArtinGalois.ArtinGaloisNs2394ArtinGalois2228
public import Proofs.ArtinGalois.ArtinGaloisNs2394ArtinGalois2116

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2394
open MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs1982

theorem matrix_linear_iff_lem_602 {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : AlgOfSize g y a) : AlgOfSize g (y ∘ e) a := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_ne_zero_hyp_280 ?_, h_step_hyp_60686.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem artin_galois_prop_lem_1112 {G : ℕ → ℕ} (hT : PolynomialRingsNs54 G) (hG : CoreArithmeticNs3170 G) (S : MatrixLinearNs708) {g₁ g₂ : ℕ} {θ : S.k} {Ω : Type}
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {ArtinGaloisNs444 : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (Ψ : S.PolynomialRingsNs368 g₁ ArtinGaloisNs444 o ξ T) {R : ℕ} (hR : R ≠ 0) {o' : Fin (S.r + 1)} {val_fld_48 : Fin (S.r + 1) → Ω}
    (C : IntermediateField S.E Ω) (Γ : S.PolynomialRingsNs1844 g₂ θ (R • ArtinGaloisNs444) o' val_fld_48 C) {N : ℕ} (y : Fin N → Fin (S.r + 1) → C)
    (h_step_hyp_14332 : ∀ D' : Derivation S.E C C, (∀ j l, D' (y j l) = 0) → D' = 0)
    (hind : AlgebraicIndependent ℚ fun t : T => ξ t) {e : ℕ} (hcard : T.card + N * (S.r + 1) + 1 ≤ e)
    (hsy : ∀ j l, AlgOfSize e (fun t : T => ξ t) (algebraMap C Ω (y j l)))
    (hη : ∀ l, AlgOfSize e (fun t : T => ξ t) (Ψ.η l)) (l : Fin (S.r + 1)) :
    ∃ PolynomialRingsNs756 : Polynomial (MvPolynomial (Fin N × Fin (S.r + 1)) ℤ), PolynomialRingsNs1488 (G (G e)) PolynomialRingsNs756 ∧
      (∃ k, aeval (fun q => algebraMap C Ω (y q.1 q.2)) (PolynomialRingsNs756.coeff k) ≠ 0) ∧
      PolynomialRingsNs756.eval₂ (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom (Ψ.η l) = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨eT⟩ : Nonempty (Fin T.card ≃ T) := ⟨T.equivFin.symm⟩
  have hc : T.card + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ e := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hcard
  let u : Fin T.card → Ω := (fun t : T => ξ t) ∘ eT
  exact mvpoly_poly_exists_of_card_lem_2 hT.1 hG (E := S.E) u (hind.comp eT eT.injective) _ hc
    (fun q => matrix_linear_iff_lem_602 eT (hsy q.1 q.2)) (Ψ.η l) (matrix_linear_iff_lem_602 eT (hη l))
    fun D hD => artin_galois_prop_lem_2116 S Ψ hR C Γ y h_step_hyp_14332 D (fun j l => hD (j, l)) l

theorem artin_galois_exists_lem_510 {E Ω ι ν : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [Algebra E Ω] {W : ι → Ω} {x : ι → E} {T : Finset ι} {e : ℕ} (hgen : General e W T x) (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a) (h_step_hyp_45492 : ∀ i, W i ∈ A)
    (h_mem_hyp_2224 : ∀ i, φ ⟨W i, h_step_hyp_45492 i⟩ = x i) (hind : AlgebraicIndependent ℚ fun t : T => W t) (η : ν → Ω)
    (hη : ∀ l, AlgOfSize e (fun t : T => W t) (η l)) :
    ∃ (A' : Subalgebra E Ω) (hA : A ≤ A') (φ' : A' →ₐ[E] E) (_ : ∀ l, η l ∈ A'), ∀ a : A, φ' ⟨a, hA a.2⟩ = φ a := by
  choose h_step_hyp_54666 h_step_hyp_454 h_step_hyp_51988 h_le_hyp_5690 using fun l => mvpoly_poly_ne_zero_lem_278 hind (hη l)
  let h_step_hyp_45304 : MvPolynomial T ℤ →+* A := (aeval fun t : T => (⟨W t, h_step_hyp_45492 t⟩ : A)).toRingHom
  have h_le_hyp_9082 : (algebraMap A Ω).comp h_step_hyp_45304 = (aeval fun t : T => W t).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by simp [h_step_hyp_45304]) (fun t => by simp [h_step_hyp_45304])
  have h_step_hyp_13148 : ∀ q, φ (h_step_hyp_45304 q) = aeval (fun t : T => x t) q := fun q => by
    have h : φ.toRingHom.comp h_step_hyp_45304 = (aeval fun t : T => x t).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp [h_step_hyp_45304]) (fun t => by simp [h_step_hyp_45304, h_mem_hyp_2224])
    exact RingHom.congr_fun h q
  refine convex_measure_nonempty_lem A φ hunit η (fun l => (h_step_hyp_54666 l).map h_step_hyp_45304)
    (fun l => by rw [Polynomial.eval₂_map, h_le_hyp_9082]; exact h_le_hyp_5690 l) fun l => ?_
  have coeff_ne_zero_of_val_lem : h_step_hyp_45304 (h_step_hyp_54666 l).leadingCoeff ≠ 0 := fun h0 => h_step_hyp_51988 l (by
    have h := RingHom.congr_fun h_le_hyp_9082 (h_step_hyp_54666 l).leadingCoeff
    rw [RingHom.comp_apply, h0, map_zero] at h
    exact h.symm)
  rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero h_step_hyp_45304 coeff_ne_zero_of_val_lem, h_step_hyp_13148]
  intro h0
  refine hgen.2 ⟨(h_step_hyp_54666 l).leadingCoeff, fun h1 => h_step_hyp_51988 l ?_, (h_step_hyp_454 l).2 _, h0⟩
  rw [h1, map_zero]

end Corollaries.LogCotangent.ArtinGaloisNs2394
