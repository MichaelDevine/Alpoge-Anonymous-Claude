module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero12
public import Proofs.MvPolynomial.MvpolyPolyIdealNeZero8
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly83
public import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomEqZero

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5236
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs5908

theorem aux_lem_15362 {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : aux_sym_9536 g y a) : aux_sym_9536 g (y ∘ e) a := by
  obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_step_8519 ?_, h_step_53716.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem mvpoly_poly_ne_zero_of_intermediate_field_lem {G : ℕ → ℕ} (hT : AuxNs210 G) (hG : aux_sym_8606 G) (S : AuxNs1802) {g₁ g₂ : ℕ} {θ : S.k} {Ω : Type}
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {aux_sym_1448 : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (Ψ : S.AuxNs1184 g₁ aux_sym_1448 o ξ T) {R : ℕ} (hR : R ≠ 0) {o' : Fin (S.r + 1)} {aux_sym_444 : Fin (S.r + 1) → Ω}
    (C : IntermediateField S.E Ω) (Γ : S.AuxNs5504 g₂ θ (R • aux_sym_1448) o' aux_sym_444 C) {N : ℕ} (y : Fin N → Fin (S.r + 1) → C)
    (h_step_12634 : ∀ D' : Derivation S.E C C, (∀ j l, D' (y j l) = 0) → D' = 0)
    (hind : AlgebraicIndependent ℚ fun t : T => ξ t) {e : ℕ} (hcard : T.card + N * (S.r + 1) + 1 ≤ e)
    (hsy : ∀ j l, aux_sym_9536 e (fun t : T => ξ t) (algebraMap C Ω (y j l)))
    (hη : ∀ l, aux_sym_9536 e (fun t : T => ξ t) (Ψ.η l)) (l : Fin (S.r + 1)) :
    ∃ aux_sym_3505 : Polynomial (MvPolynomial (Fin N × Fin (S.r + 1)) ℤ), AuxNs4315 (G (G e)) aux_sym_3505 ∧
      (∃ k, aeval (fun q => algebraMap C Ω (y q.1 q.2)) (aux_sym_3505.coeff k) ≠ 0) ∧
      aux_sym_3505.eval₂ (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom (Ψ.η l) = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨eT⟩ : Nonempty (Fin T.card ≃ T) := ⟨T.equivFin.symm⟩
  have hc : T.card + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ e := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hcard
  let u : Fin T.card → Ω := (fun t : T => ξ t) ∘ eT
  exact mvpoly_poly_ne_zero_of_derivation_lem hT.1 hG (E := S.E) u (hind.comp eT eT.injective) _ hc
    (fun q => aux_lem_15362 eT (hsy q.1 q.2)) (Ψ.η l) (aux_lem_15362 eT (hη l))
    fun D hD => eq_zero_of_intermediate_field_derivation_lem_13 S Ψ hR C Γ y h_step_12634 D (fun j l => hD (j, l)) l

theorem alg_hom_subalgebra_le_of_finset_lem {E Ω ι ν : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [Algebra E Ω] {W : ι → Ω} {x : ι → E} {T : Finset ι} {e : ℕ} (hgen : AuxNs1889 e W T x) (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a) (h_step_40153 : ∀ i, W i ∈ A)
    (h_step_28984 : ∀ i, φ ⟨W i, h_step_40153 i⟩ = x i) (hind : AlgebraicIndependent ℚ fun t : T => W t) (η : ν → Ω)
    (hη : ∀ l, aux_sym_9536 e (fun t : T => W t) (η l)) :
    ∃ (A' : Subalgebra E Ω) (hA : A ≤ A') (φ' : A' →ₐ[E] E) (_ : ∀ l, η l ∈ A'), ∀ a : A, φ' ⟨a, hA a.2⟩ = φ a := by
  choose h_step_48415 h_step_359 h_step_46032 h_step_20430 using fun l => mvpoly_poly_ne_zero_lem_28 hind (hη l)
  let h_step_39995 : MvPolynomial T ℤ →+* A := (aeval fun t : T => (⟨W t, h_step_40153 t⟩ : A)).toRingHom
  have h_step_32397 : (algebraMap A Ω).comp h_step_39995 = (aeval fun t : T => W t).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by simp [h_step_39995]) (fun t => by simp [h_step_39995])
  have h_step_11597 : ∀ q, φ (h_step_39995 q) = aeval (fun t : T => x t) q := fun q => by
    have h : φ.toRingHom.comp h_step_39995 = (aeval fun t : T => x t).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp [h_step_39995]) (fun t => by simp [h_step_39995, h_step_28984])
    exact RingHom.congr_fun h q
  refine aux_lem_131 A φ hunit η (fun l => (h_step_48415 l).map h_step_39995)
    (fun l => by rw [Polynomial.eval₂_map, h_step_32397]; exact h_step_20430 l) fun l => ?_
  have aux_sym_8036 : h_step_39995 (h_step_48415 l).leadingCoeff ≠ 0 := fun h0 => h_step_46032 l (by
    have h := RingHom.congr_fun h_step_32397 (h_step_48415 l).leadingCoeff
    rw [RingHom.comp_apply, h0, map_zero] at h
    exact h.symm)
  rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero h_step_39995 aux_sym_8036, h_step_11597]
  intro h0
  refine hgen.2 ⟨(h_step_48415 l).leadingCoeff, fun h1 => h_step_46032 l ?_, (h_step_359 l).2 _, h0⟩
  rw [h1, map_zero]

end AuxNs3019.AuxNs3294.AuxNs5236
