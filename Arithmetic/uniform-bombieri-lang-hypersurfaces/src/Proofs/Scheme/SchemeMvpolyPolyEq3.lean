module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly25

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry

attribute [-instance] AuxNs4306.witt_lem_2

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma poly_eval_eq_of_ring_hom_lem_2 {R : Type*} [CommRing R] (φ : Polynomial ℚ →+* R)
    (p : Polynomial ℚ) : φ p = p.eval₂ (φ.comp Polynomial.C) (φ Polynomial.X) := by
  have h : φ = Polynomial.eval₂RingHom (φ.comp Polynomial.C) (φ Polynomial.X) :=
    Polynomial.ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun ψ : Polynomial ℚ →+* R => ψ p) h

private lemma aux_lem_15022 (Z : TopologicalSpace.Closeds aux_sym_3157) (aux_sym_5944 : Z ≠ ⊤) :
    genericPoint aux_sym_3157 ∉ Z := by
  intro h
  apply aux_sym_5944
  ext x
  simp only [TopologicalSpace.Closeds.coe_top, Set.mem_univ, iff_true]
  exact (genericPoint_specializes x).mem_closed Z.isClosed h

private lemma aux_ne_zero_lem_937 (Z : TopologicalSpace.Closeds aux_sym_3157)
    (aux_sym_5944 : Z ≠ ⊤) : ∃ g : Γ(aux_sym_3157, auxDef_10157 0), g ≠ 0 ∧
      ∀ x ∈ auxDef_10157 0, x ∈ Z → x ∉ aux_sym_3157.basicOpen g := by
  have hU : IsAffineOpen (auxDef_10157 0) :=
    Proj.isAffineOpen_basicOpen _ _ (aux_sym_3373 0) one_pos
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (Z.isClosed.preimage hU.fromSpec.continuous)
  have hη : genericPoint aux_sym_3157 ∈ auxDef_10157 0 := by
    obtain ⟨y⟩ := (inferInstance : Nonempty (auxDef_10157 0))
    exact (genericPoint_specializes y.1).mem_open (auxDef_10157 0).isOpen y.2
  have hmem : ∀ x (hx : x ∈ auxDef_10157 0), x ∈ Z →
      I ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro x hx h_step_48475
    have hq : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹' (Z : Set aux_sym_3157) := by
      change hU.fromSpec _ ∈ (Z : Set aux_sym_3157)
      rw [hU.fromSpec_primeIdealOf]
      exact h_step_48475
    rw [hI] at hq
    exact (PrimeSpectrum.mem_zeroLocus _ _).1 hq
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    apply aux_lem_15022 Z aux_sym_5944
    have hq : hU.primeIdealOf ⟨_, hη⟩ ∈ hU.fromSpec ⁻¹' (Z : Set aux_sym_3157) := by
      rw [hI]
      simp only [Submodule.bot_coe, PrimeSpectrum.zeroLocus_singleton_zero]
      exact Set.mem_univ _
    have h2 : hU.fromSpec (hU.primeIdealOf ⟨_, hη⟩) ∈ Z := hq
    rwa [hU.fromSpec_primeIdealOf] at h2
  obtain ⟨g, h_step_13974, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  refine ⟨g, hg0, fun x hx h_step_48475 hxg => ?_⟩
  have hb : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ aux_sym_3157.basicOpen g := by
    change hU.fromSpec _ ∈ aux_sym_3157.basicOpen g
    rw [hU.fromSpec_primeIdealOf]
    exact hxg
  rw [hU.fromSpec_preimage_basicOpen] at hb
  exact (PrimeSpectrum.mem_basicOpen _ _).1 hb (hmem x hx h_step_48475 h_step_13974)

private lemma poly_aeval_eq_zero_of_ring_hom_lem (e : Γ(aux_sym_3157, auxDef_10157 0) ≃+* Polynomial ℚ)
    (he : ∀ (x : aux_sym_3157) (hx : x ∈ auxDef_10157 0),
      algebraMap _ aux_sym_3157.functionField
          (aux_sym_3157.presheaf.germ (auxDef_10157 0) x hx (e.symm Polynomial.X)) =
        aux_sym_8884 (0 + 1) / aux_sym_8884 0)
    (g : Γ(aux_sym_3157, auxDef_10157 0)) (x : aux_sym_3157) (hx : x ∈ auxDef_10157 0)
    (hxg : x ∉ aux_sym_3157.basicOpen g) (s : aux_sym_3157.presheaf.stalk x)
    (hs : algebraMap _ aux_sym_3157.functionField s = auxDef_1694)
    (F : Type) [Field F] [Algebra ℚ F] (ι : aux_sym_3157.residueField x ≃+* F) :
    Polynomial.aeval (ι ((aux_sym_3157.residue x).hom s)) (e g) = 0 := by
  have hX : aux_sym_3157.presheaf.germ (auxDef_10157 0) x hx (e.symm Polynomial.X) = s := by
    apply IsFractionRing.injective (aux_sym_3157.presheaf.stalk x)
      aux_sym_3157.functionField
    rw [he x hx, hs]
    simp [aux_sym_8884]
  let φ : Polynomial ℚ →+* aux_sym_3157.presheaf.stalk x :=
    (aux_sym_3157.presheaf.germ (auxDef_10157 0) x hx).hom.comp e.symm.toRingHom
  let ψ : aux_sym_3157.presheaf.stalk x →+* F :=
    ι.toRingHom.comp (aux_sym_3157.residue x).hom
  have hφ : φ (e g) = aux_sym_3157.presheaf.germ (auxDef_10157 0) x hx g := by
    simp [φ]
  have h_step_13830 : ¬ IsUnit (aux_sym_3157.presheaf.germ (auxDef_10157 0) x hx g) :=
    fun h => hxg ((Scheme.mem_basicOpen _ _ _ hx).2 h)
  have hres : ψ (φ (e g)) = 0 := by
    have h0 : IsLocalRing.residue _ (aux_sym_3157.presheaf.germ (auxDef_10157 0) x hx g) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 h_step_13830
    simp only [ψ, RingHom.coe_comp, Function.comp_apply, hφ]
    exact (congrArg ι h0).trans (map_zero _)
  have hC : (ψ.comp φ).comp Polynomial.C = algebraMap ℚ F :=
    RingHom.ext fun q => by rw [eq_ratCast, eq_ratCast]
  have aux_sym_398 : (ψ.comp φ) Polynomial.X = ι ((aux_sym_3157.residue x).hom s) := by
    simp only [RingHom.coe_comp, Function.comp_apply, ψ, φ, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, hX]
  rw [Polynomial.aeval_def, ← hC, ← aux_sym_398, ← poly_eval_eq_of_ring_hom_lem_2]
  exact hres

theorem aux_lem_32537 : auxDef_7899 := by
  intro aux_sym_8159 Z aux_sym_5944
  obtain ⟨e, he⟩ := aux_sym_8159 0
  obtain ⟨g, hg0, h_step_25692⟩ := aux_ne_zero_lem_937 Z aux_sym_5944
  have aux_sym_706 : e g ≠ 0 := (map_ne_zero_iff e e.injective).2 hg0
  refine ⟨e g * Polynomial.C (e g).leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv aux_sym_706, ?_⟩
  intro F _ _ P s hs h_step_8033
  let x : aux_sym_3157 := P.pt
  let s' : aux_sym_3157.presheaf.stalk x := s
  have hs' : algebraMap _ aux_sym_3157.functionField s' = auxDef_1694 := hs
  have hx : x ∈ auxDef_10157 0 := (aux_lem_16601 x).1.2 ⟨s', hs'⟩
  have aux_sym_5102 :
      Polynomial.aeval (P.iso ((matrixDef_191.X.residue P.pt).hom s)) (e g) = 0 :=
    poly_aeval_eq_zero_of_ring_hom_lem e he g x hx (h_step_25692 x hx h_step_8033) s' hs' F P.iso
  simp [aux_sym_5102]

end aux_sym_5167.V.aux_sym_956
