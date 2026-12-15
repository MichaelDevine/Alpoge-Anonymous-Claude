module
public import Proofs.ArtinGalois.SchemeSettingAttributeArtinGaloisEq

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma poly_eq_lem_324 {R : Type*} [CommRing R] (φ : Polynomial ℚ →+* R)
    (p : Polynomial ℚ) : φ p = p.eval₂ (φ.comp Polynomial.C) (φ Polynomial.X) := by
  have h : φ = Polynomial.eval₂RingHom (φ.comp Polynomial.C) (φ Polynomial.X) :=
    Polynomial.ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun ψ : Polynomial ℚ →+* R => ψ p) h

private lemma schemes_curves_prop_lem_716 (Z : TopologicalSpace.Closeds mvpolyPolySchemeDef_2) (IsConvexMeasureExistsPred82 : Z ≠ ⊤) :
    genericPoint mvpolyPolySchemeDef_2 ∉ Z := by
  intro h
  apply IsConvexMeasureExistsPred82
  ext x
  simp only [TopologicalSpace.Closeds.coe_top, Set.mem_univ, iff_true]
  exact (genericPoint_specializes x).mem_closed Z.isClosed h

private lemma schemes_curves_ne_zero_lem_152 (Z : TopologicalSpace.Closeds mvpolyPolySchemeDef_2)
    (IsConvexMeasureExistsPred82 : Z ≠ ⊤) : ∃ g : Γ(mvpolyPolySchemeDef_2, coreArithmeticDef_2152 0), g ≠ 0 ∧
      ∀ x ∈ coreArithmeticDef_2152 0, x ∈ Z → x ∉ mvpolyPolySchemeDef_2.basicOpen g := by
  have hU : IsAffineOpen (coreArithmeticDef_2152 0) :=
    Proj.isAffineOpen_basicOpen _ _ (mvpoly_poly_mem_lem_104 0) one_pos
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (Z.isClosed.preimage hU.fromSpec.continuous)
  have hη : genericPoint mvpolyPolySchemeDef_2 ∈ coreArithmeticDef_2152 0 := by
    obtain ⟨y⟩ := (inferInstance : Nonempty (coreArithmeticDef_2152 0))
    exact (genericPoint_specializes y.1).mem_open (coreArithmeticDef_2152 0).isOpen y.2
  have hmem : ∀ x (hx : x ∈ coreArithmeticDef_2152 0), x ∈ Z →
      I ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro x hx h_step_hyp_54742
    have hq : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹' (Z : Set mvpolyPolySchemeDef_2) := by
      change hU.fromSpec _ ∈ (Z : Set mvpolyPolySchemeDef_2)
      rw [hU.fromSpec_primeIdealOf]
      exact h_step_hyp_54742
    rw [hI] at hq
    exact (PrimeSpectrum.mem_zeroLocus _ _).1 hq
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    apply schemes_curves_prop_lem_716 Z IsConvexMeasureExistsPred82
    have hq : hU.primeIdealOf ⟨_, hη⟩ ∈ hU.fromSpec ⁻¹' (Z : Set mvpolyPolySchemeDef_2) := by
      rw [hI]
      simp only [Submodule.bot_coe, PrimeSpectrum.zeroLocus_singleton_zero]
      exact Set.mem_univ _
    have h2 : hU.fromSpec (hU.primeIdealOf ⟨_, hη⟩) ∈ Z := hq
    rwa [hU.fromSpec_primeIdealOf] at h2
  obtain ⟨g, h_exists_hyp_126, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  refine ⟨g, hg0, fun x hx h_step_hyp_54742 hxg => ?_⟩
  have hb : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ mvpolyPolySchemeDef_2.basicOpen g := by
    change hU.fromSpec _ ∈ mvpolyPolySchemeDef_2.basicOpen g
    rw [hU.fromSpec_primeIdealOf]
    exact hxg
  rw [hU.fromSpec_preimage_basicOpen] at hb
  exact (PrimeSpectrum.mem_basicOpen _ _).1 hb (hmem x hx h_step_hyp_54742 h_exists_hyp_126)

private lemma schemes_curves_prop_of_poly_lem (e : Γ(mvpolyPolySchemeDef_2, coreArithmeticDef_2152 0) ≃+* Polynomial ℚ)
    (he : ∀ (x : mvpolyPolySchemeDef_2) (hx : x ∈ coreArithmeticDef_2152 0),
      algebraMap _ mvpolyPolySchemeDef_2.functionField
          (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 0) x hx (e.symm Polynomial.X)) =
        schemesCurvesDef_714 (0 + 1) / schemesCurvesDef_714 0)
    (g : Γ(mvpolyPolySchemeDef_2, coreArithmeticDef_2152 0)) (x : mvpolyPolySchemeDef_2) (hx : x ∈ coreArithmeticDef_2152 0)
    (hxg : x ∉ mvpolyPolySchemeDef_2.basicOpen g) (s : mvpolyPolySchemeDef_2.presheaf.stalk x)
    (hs : algebraMap _ mvpolyPolySchemeDef_2.functionField s = schemesCurvesDef_108)
    (F : Type) [Field F] [Algebra ℚ F] (ι : mvpolyPolySchemeDef_2.residueField x ≃+* F) :
    Polynomial.aeval (ι ((mvpolyPolySchemeDef_2.residue x).hom s)) (e g) = 0 := by
  have hX : mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 0) x hx (e.symm Polynomial.X) = s := by
    apply IsFractionRing.injective (mvpolyPolySchemeDef_2.presheaf.stalk x)
      mvpolyPolySchemeDef_2.functionField
    rw [he x hx, hs]
    simp [schemesCurvesDef_714]
  let φ : Polynomial ℚ →+* mvpolyPolySchemeDef_2.presheaf.stalk x :=
    (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 0) x hx).hom.comp e.symm.toRingHom
  let ψ : mvpolyPolySchemeDef_2.presheaf.stalk x →+* F :=
    ι.toRingHom.comp (mvpolyPolySchemeDef_2.residue x).hom
  have hφ : φ (e g) = mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 0) x hx g := by
    simp [φ]
  have h_eq_hyp_2426 : ¬ IsUnit (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 0) x hx g) :=
    fun h => hxg ((Scheme.mem_basicOpen _ _ _ hx).2 h)
  have hres : ψ (φ (e g)) = 0 := by
    have h0 : IsLocalRing.residue _ (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 0) x hx g) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 h_eq_hyp_2426
    simp only [ψ, RingHom.coe_comp, Function.comp_apply, hφ]
    exact (congrArg ι h0).trans (map_zero _)
  have hC : (ψ.comp φ).comp Polynomial.C = algebraMap ℚ F :=
    RingHom.ext fun q => by rw [eq_ratCast, eq_ratCast]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (ψ.comp φ) Polynomial.X = ι ((mvpolyPolySchemeDef_2.residue x).hom s) := by
    simp only [RingHom.coe_comp, Function.comp_apply, ψ, φ, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, hX]
  rw [Polynomial.aeval_def, ← hC, ← matrix_linear_eq_of_mvpoly_poly_lem_12, ← poly_eq_lem_324]
  exact hres

theorem schemes_curves_eq_lem_3988 : IsArtinGaloisEqPred1212 := by
  intro matrix_linear_eq_of_mvpoly_poly_lem_444 Z IsConvexMeasureExistsPred82
  obtain ⟨e, he⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 0
  obtain ⟨g, hg0, h_lt_hyp_1028⟩ := schemes_curves_ne_zero_lem_152 Z IsConvexMeasureExistsPred82
  have core_arithmetic_eq_zero_lem_46 : e g ≠ 0 := (map_ne_zero_iff e e.injective).2 hg0
  refine ⟨e g * Polynomial.C (e g).leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv core_arithmetic_eq_zero_lem_46, ?_⟩
  intro F _ _ P s hs h_le_hyp_2190
  let x : mvpolyPolySchemeDef_2 := P.pt
  let s' : mvpolyPolySchemeDef_2.presheaf.stalk x := s
  have hs' : algebraMap _ mvpolyPolySchemeDef_2.functionField s' = schemesCurvesDef_108 := hs
  have hx : x ∈ coreArithmeticDef_2152 0 := (schemes_curves_mem_lem_234 x).1.2 ⟨s', hs'⟩
  have witt_subspace_prop_of_mvpoly_poly_lem_138 :
      Polynomial.aeval (P.iso ((schemesCurvesDef_468.X.residue P.pt).hom s)) (e g) = 0 :=
    schemes_curves_prop_of_poly_lem e he g x hx (h_lt_hyp_1028 x hx h_le_hyp_2190) s' hs' F P.iso
  simp [witt_subspace_prop_of_mvpoly_poly_lem_138]

end Arithmetic2.V.SchemeSetting
