import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8

noncomputable section

open Polynomial aux_sym_5167.V

namespace aux_sym_5167.AuxNs5216.AuxNs6766

private theorem injective_of_ring_hom_alg_hom_lem {R D L : Type*} [CommRing R] [Nontrivial R]
    [CommRing D] [IsDomain D] [Algebra R D] [Algebra.IsIntegral R D] [Field L] (f : D →+* L)
    (hf : Function.Injective (f.comp (algebraMap R D))) : Function.Injective f := by
  rw [injective_iff_map_eq_zero']
  intro x
  refine ⟨fun hx => ?_, fun hx => hx ▸ map_zero f⟩
  have aux_sym_5181 : (RingHom.ker f).under R = ⊥ := by
    rw [Ideal.under_def, RingHom.comap_ker, ← RingHom.injective_iff_ker_eq_bot]
    exact hf
  have := Ideal.eq_bot_of_under_eq_bot aux_sym_5181
  rw [← RingHom.mem_ker, this, Ideal.mem_bot] at hx
  exact hx

theorem mvpoly_ring_hom_eq_of_intermediate_field_lem {F K : Type} [Field F] [CharZero F] [Field K] (r : ℕ) (t : Fin r → F) (θ : F)
    (P : Polynomial (MvPolynomial (Fin r) ℚ)) (ψ : MvPolynomial (Fin r) ℚ →+* K) (hψ : Function.Injective ψ)
    (ρ : K) (ht : AlgebraicIndependent ℚ t) (hgen : IntermediateField.adjoin ℚ (insert θ (Set.range t)) = ⊤)
    (hP : P.Monic) (hirr : Irreducible P)
    (hθ : P.eval₂ (MvPolynomial.aeval t : MvPolynomial (Fin r) ℚ →ₐ[ℚ] F).toRingHom θ = 0)
    (hρ : P.eval₂ ψ ρ = 0) : ∃ ι : F →+* K, ι θ = ρ ∧ ∀ i, ι (t i) = ψ (MvPolynomial.X i) := by
  have : IsDomain (AdjoinRoot P) := AdjoinRoot.isDomain_of_prime hirr.prime
  have : Module.Finite (MvPolynomial (Fin r) ℚ) (AdjoinRoot P) := hP.finite_adjoinRoot
  let aux_sym_5389 : AdjoinRoot P →+* F := AdjoinRoot.lift (MvPolynomial.aeval t).toRingHom θ hθ
  let aux_sym_4889 : AdjoinRoot P →+* K := AdjoinRoot.lift ψ ρ hρ
  have h_step_20863 : Function.Injective aux_sym_5389 := by
    refine injective_of_ring_hom_alg_hom_lem (R := MvPolynomial (Fin r) ℚ) aux_sym_5389 ?_
    have : aux_sym_5389.comp (algebraMap (MvPolynomial (Fin r) ℚ) (AdjoinRoot P)) = (MvPolynomial.aeval t).toRingHom :=
      RingHom.ext fun x => by simp [aux_sym_5389, AdjoinRoot.algebraMap_eq]
    rw [this]
    exact ht
  have hfK : Function.Injective aux_sym_4889 := by
    refine injective_of_ring_hom_alg_hom_lem (R := MvPolynomial (Fin r) ℚ) aux_sym_4889 ?_
    have : aux_sym_4889.comp (algebraMap (MvPolynomial (Fin r) ℚ) (AdjoinRoot P)) = ψ :=
      RingHom.ext fun x => by simp [aux_sym_4889, AdjoinRoot.algebraMap_eq]
    rw [this]
    exact hψ
  let L := FractionRing (AdjoinRoot P)
  let j : L →+* F := IsFractionRing.lift h_step_20863
  have h_step_29051 : j (algebraMap (AdjoinRoot P) L (AdjoinRoot.root P)) = θ := by
    simp [j, aux_sym_5389, IsFractionRing.lift_algebraMap, AdjoinRoot.lift_root]
  have h_step_15035 : ∀ i, j (algebraMap (AdjoinRoot P) L (AdjoinRoot.of P (MvPolynomial.X i))) = t i := by
    intro i
    simp [j, aux_sym_5389, IsFractionRing.lift_algebraMap, AdjoinRoot.lift_of]
  let E : IntermediateField ℚ F := j.fieldRange.toIntermediateField fun x => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem _ x
  have hE : IntermediateField.adjoin ℚ (insert θ (Set.range t)) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (rfl | ⟨i, rfl⟩)
    · exact ⟨_, h_step_29051⟩
    · exact ⟨_, h_step_15035 i⟩
  have hsurj : Function.Surjective j := by
    intro y
    have hy : y ∈ E := hE (hgen ▸ IntermediateField.mem_top)
    exact hy
  let e : L ≃+* F := RingEquiv.ofBijective j ⟨j.injective, hsurj⟩
  refine ⟨(IsFractionRing.lift hfK).comp e.symm.toRingHom, ?_, fun i => ?_⟩
  · have : e.symm θ = algebraMap (AdjoinRoot P) L (AdjoinRoot.root P) := by
      rw [e.symm_apply_eq]
      exact h_step_29051.symm
    simp [this, aux_sym_4889, IsFractionRing.lift_algebraMap, AdjoinRoot.lift_root]
  · have : e.symm (t i) = algebraMap (AdjoinRoot P) L (AdjoinRoot.of P (MvPolynomial.X i)) := by
      rw [e.symm_apply_eq]
      exact (h_step_15035 i).symm
    simp [this, aux_sym_4889, IsFractionRing.lift_algebraMap, AdjoinRoot.lift_of]

end aux_sym_5167.AuxNs5216.AuxNs6766
