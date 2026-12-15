import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14

noncomputable section

open Polynomial Arithmetic2.V

namespace Arithmetic2.WittSubspaceNs904.PolynomialRingsNs2292

private theorem inj_prop_lem_38 {R D L : Type*} [CommRing R] [Nontrivial R]
    [CommRing D] [IsDomain D] [Algebra R D] [Algebra.IsIntegral R D] [Field L] (f : D →+* L)
    (hf : Function.Injective (f.comp (algebraMap R D))) : Function.Injective f := by
  rw [injective_iff_map_eq_zero']
  intro x
  refine ⟨fun hx => ?_, fun hx => hx ▸ map_zero f⟩
  have det_exists_lem_30 : (RingHom.ker f).under R = ⊥ := by
    rw [Ideal.under_def, RingHom.comap_ker, ← RingHom.injective_iff_ker_eq_bot]
    exact hf
  have := Ideal.eq_bot_of_under_eq_bot det_exists_lem_30
  rw [← RingHom.mem_ker, this, Ideal.mem_bot] at hx
  exact hx

theorem polynomial_rings_eq_of_mvpoly_poly_lem_194 {F K : Type} [Field F] [CharZero F] [Field K] (r : ℕ) (t : Fin r → F) (θ : F)
    (P : Polynomial (MvPolynomial (Fin r) ℚ)) (ψ : MvPolynomial (Fin r) ℚ →+* K) (hψ : Function.Injective ψ)
    (ρ : K) (ht : AlgebraicIndependent ℚ t) (hgen : IntermediateField.adjoin ℚ (insert θ (Set.range t)) = ⊤)
    (hP : P.Monic) (hirr : Irreducible P)
    (hθ : P.eval₂ (MvPolynomial.aeval t : MvPolynomial (Fin r) ℚ →ₐ[ℚ] F).toRingHom θ = 0)
    (hρ : P.eval₂ ψ ρ = 0) : ∃ ι : F →+* K, ι θ = ρ ∧ ∀ i, ι (t i) = ψ (MvPolynomial.X i) := by
  have : IsDomain (AdjoinRoot P) := AdjoinRoot.isDomain_of_prime hirr.prime
  have : Module.Finite (MvPolynomial (Fin r) ℚ) (AdjoinRoot P) := hP.finite_adjoinRoot
  let IsArtinGaloisExistsPred252 : AdjoinRoot P →+* F := AdjoinRoot.lift (MvPolynomial.aeval t).toRingHom θ hθ
  let artinGaloisDef_710 : AdjoinRoot P →+* K := AdjoinRoot.lift ψ ρ hρ
  have h_mem_hyp_1680 : Function.Injective IsArtinGaloisExistsPred252 := by
    refine inj_prop_lem_38 (R := MvPolynomial (Fin r) ℚ) IsArtinGaloisExistsPred252 ?_
    have : IsArtinGaloisExistsPred252.comp (algebraMap (MvPolynomial (Fin r) ℚ) (AdjoinRoot P)) = (MvPolynomial.aeval t).toRingHom :=
      RingHom.ext fun x => by simp [IsArtinGaloisExistsPred252, AdjoinRoot.algebraMap_eq]
    rw [this]
    exact ht
  have hfK : Function.Injective artinGaloisDef_710 := by
    refine inj_prop_lem_38 (R := MvPolynomial (Fin r) ℚ) artinGaloisDef_710 ?_
    have : artinGaloisDef_710.comp (algebraMap (MvPolynomial (Fin r) ℚ) (AdjoinRoot P)) = ψ :=
      RingHom.ext fun x => by simp [artinGaloisDef_710, AdjoinRoot.algebraMap_eq]
    rw [this]
    exact hψ
  let L := FractionRing (AdjoinRoot P)
  let j : L →+* F := IsFractionRing.lift h_mem_hyp_1680
  have h_step_hyp_32970 : j (algebraMap (AdjoinRoot P) L (AdjoinRoot.root P)) = θ := by
    simp [j, IsArtinGaloisExistsPred252, IsFractionRing.lift_algebraMap, AdjoinRoot.lift_root]
  have h_step_hyp_17044 : ∀ i, j (algebraMap (AdjoinRoot P) L (AdjoinRoot.of P (MvPolynomial.X i))) = t i := by
    intro i
    simp [j, IsArtinGaloisExistsPred252, IsFractionRing.lift_algebraMap, AdjoinRoot.lift_of]
  let E : IntermediateField ℚ F := j.fieldRange.toIntermediateField fun x => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem _ x
  have hE : IntermediateField.adjoin ℚ (insert θ (Set.range t)) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (rfl | ⟨i, rfl⟩)
    · exact ⟨_, h_step_hyp_32970⟩
    · exact ⟨_, h_step_hyp_17044 i⟩
  have hsurj : Function.Surjective j := by
    intro y
    have hy : y ∈ E := hE (hgen ▸ IntermediateField.mem_top)
    exact hy
  let e : L ≃+* F := RingEquiv.ofBijective j ⟨j.injective, hsurj⟩
  refine ⟨(IsFractionRing.lift hfK).comp e.symm.toRingHom, ?_, fun i => ?_⟩
  · have : e.symm θ = algebraMap (AdjoinRoot P) L (AdjoinRoot.root P) := by
      rw [e.symm_apply_eq]
      exact h_step_hyp_32970.symm
    simp [this, artinGaloisDef_710, IsFractionRing.lift_algebraMap, AdjoinRoot.lift_root]
  · have : e.symm (t i) = algebraMap (AdjoinRoot P) L (AdjoinRoot.of P (MvPolynomial.X i)) := by
      rw [e.symm_apply_eq]
      exact (h_step_hyp_17044 i).symm
    simp [this, artinGaloisDef_710, IsFractionRing.lift_algebraMap, AdjoinRoot.lift_of]

end Arithmetic2.WittSubspaceNs904.PolynomialRingsNs2292
