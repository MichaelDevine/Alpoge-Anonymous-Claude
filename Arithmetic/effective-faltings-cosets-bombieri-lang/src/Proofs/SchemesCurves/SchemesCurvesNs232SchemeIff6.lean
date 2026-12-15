import Proofs.SchemesCurves.SchemesCurvesNs232Constants2
import Proofs.SchemesCurves.SchemesCurvesNs232PolynomialRingsEq

namespace AbelianSetting.SchemesCurvesNs232

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries.LogCotangent

noncomputable section

namespace SchemesCurvesNs192

theorem scheme_iff_lem_6 {X : Scheme} (x : X) (U : X.Opens) : x ∈ U ↔ ⊤ ≤ X.fromSpecResidueField x ⁻¹ᵁ U := by
  constructor
  · intro h s _
    change (X.fromSpecResidueField x) s ∈ U
    rwa [Scheme.fromSpecResidueField_apply]
  · intro h
    obtain ⟨s⟩ : Nonempty (Spec (X.residueField x)) := inferInstanceAs (Nonempty (PrimeSpectrum _))
    have hs := h (show s ∈ (⊤ : (Spec (X.residueField x)).Opens) from trivial)
    change (X.fromSpecResidueField x) s ∈ U at hs
    rwa [Scheme.fromSpecResidueField_apply] at hs

variable {K : Ground} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : SchemesCurvesNs232 K}
  {T : PolynomialRingsNs1094 ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.ArtinGaloisNs1088 R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X)}
  (hψ : PolynomialRingsNs1922 T ψ)

omit hψ in
theorem schemes_curves_iff_lem_184 (x : G.X.left) : ∃ (L : Type) (_ : Field L) (_ : Algebra K L)
    (f : Spec (.of L) ⟶ G.X.left), f ≫ G.X.hom = specMap (algebraMap K L) ∧
      ∀ U : G.X.left.Opens, x ∈ U ↔ ⊤ ≤ f ⁻¹ᵁ U :=
  ⟨G.X.left.residueField x, inferInstance,
    RingHom.toAlgebra (Spec.preimage (G.X.left.fromSpecResidueField x ≫ G.X.hom)).hom,
    G.X.left.fromSpecResidueField x, (Spec.map_preimage _).symm, scheme_iff_lem_6 x⟩

theorem schemes_curves_eq_lem_2834 : ⨆ j : {j // T.IsChart j}, IsSchemesCurvesIffPred34 hψ j.1 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨L, _, _, f, hK, hmem⟩ := schemes_curves_iff_lem_184 (G := G) x
  have hP := schemes_curves_prop_lem_790 (ψ := ψ) f hK
  obtain ⟨j, y, hy⟩ := T.cover (wittCoeffDef_12 (ψ := ψ) f hK)
  have h := (schemes_curves_iff_lem_248 hψ _ j).2 ⟨y, hy⟩
  rw [hP] at h
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨j, T.schemes_curves_mem_lem_198 hy⟩, (hmem _).2 h⟩

variable {j : Fin (r + 1)} (hj : T.IsChart j)

theorem schemes_curves_eq_lem_3790 {i : Fin (r + 1)} (hi : T.IsChart i) :
    IsSchemesCurvesIffPred34 hψ j ⊓ IsSchemesCurvesIffPred34 hψ i = G.X.left.basicOpen (artin_galois_eq_lem_56 hψ hj i) := by
  ext x
  obtain ⟨L, _, _, f, hK, hmem⟩ := schemes_curves_iff_lem_184 (G := G) x
  have hP := schemes_curves_prop_lem_790 (ψ := ψ) f hK
  rw [SetLike.mem_coe, SetLike.mem_coe, TopologicalSpace.Opens.mem_inf, hmem, hmem, hmem, ← hP]
  constructor
  · rintro ⟨hxj, hxi⟩
    exact (schemes_curves_iff_lem_242 hxj _).2 ((schemes_curves_iff_lem_18 hψ hj hi _ hxj).1 hxi)
  · intro hx
    have hxj : ⊤ ≤ _ ⁻¹ᵁ IsSchemesCurvesIffPred34 hψ j := 
      hx.trans (Scheme.Hom.preimage_mono _ (G.X.left.basicOpen_le (artin_galois_eq_lem_56 hψ hj i)))
    exact ⟨hxj, (schemes_curves_iff_lem_18 hψ hj hi _ hxj).2 ((schemes_curves_iff_lem_242 hxj _).1 hx)⟩

theorem schemes_curves_eq_lem_1636 {i : Fin (r + 1)} (hi : T.IsChart i) {R : Type} [CommRing R]
    (P : Spec (.of R) ⟶ G.X.left) (h_i : ⊤ ≤ P ⁻¹ᵁ IsSchemesCurvesIffPred34 hψ i) (h_le_hyp_11708 : ⊤ ≤ P ⁻¹ᵁ IsSchemesCurvesIffPred34 hψ j)
    (l : Fin (r + 1)) : value_2 P _ (artin_galois_eq_lem_56 hψ hj l) = value_2 P _ (artin_galois_eq_lem_56 hψ hj i) * value_2 P _ (artin_galois_eq_lem_56 hψ hi l) := by
  letI : Algebra K R := (Spec.preimage (P ≫ G.X.hom)).hom.toAlgebra
  have hK : P ≫ G.X.hom = specMap (algebraMap K R) := (Spec.map_preimage _).symm
  have hP := schemes_curves_prop_lem_790 (ψ := ψ) P hK
  have h_eq_hyp_6280 := schemes_curves_eq_lem_870 hψ hj (wittCoeffDef_12 (ψ := ψ) P hK) (by rw [hP]; exact h_le_hyp_11708)
  have h_eq_hyp_9750 := schemes_curves_eq_lem_870 hψ hi (wittCoeffDef_12 (ψ := ψ) P hK) (by rw [hP]; exact h_i)
  rw [hP] at h_eq_hyp_6280 h_eq_hyp_9750
  exact congrFun (T.prop_fld_2234 h_eq_hyp_6280 h_eq_hyp_9750) l

omit hj in
def artin_galois_iff_of_mvpoly_poly_lem_72 : G.WittSubspaceNs1084 (r + 1) where
  IsChart := T.IsChart
  domain j := IsSchemesCurvesIffPred34 hψ j.1
  ratio j := artin_galois_eq_lem_56 hψ j.2
  affine j := schemes_curves_eq_lem_162 j.2 hψ
  cover := schemes_curves_eq_lem_2834 hψ
  ratio_self j := ratio_self hψ j.2
  inf_eq i j := schemes_curves_eq_lem_3790 hψ j.2 i.2
  ratio_mul _ _ P i j l hi hj := schemes_curves_eq_lem_1636 hψ j.2 i.2 P hi hj l
  generate j s := by
    obtain ⟨p, hp⟩ := schemes_curves_le_of_mvpoly_poly_lem hψ j.2 s
    exact ⟨p, fun R _ e P h => hp R e P.left (Over.w P) h⟩

omit hj in
theorem schemes_curves_iff_lem_138 (P : T.ArtinGaloisNs1088 Algebraic2) (y : Fin (r + 1) → Algebraic2) :
    T.ConvexMeasureNs74 P y ↔ (artin_galois_iff_of_mvpoly_poly_lem_72 hψ).SchemesCurvesNs798 (ψ Algebraic2 P).toMul y := by
  constructor
  · rintro ⟨j, hy, hat⟩
    have hj := T.schemes_curves_mem_lem_198 hat
    have h := (schemes_curves_iff_lem_248 hψ P j).2 ⟨_, hat⟩
    refine ⟨⟨j, hj⟩, h, hy, fun i => ?_⟩
    have e := congrFun (T.prop_fld_2234 hat (schemes_curves_eq_lem_870 hψ hj P h)) i
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [inv_mul_cancel₀ hy, _root_.one_mul] at e
    change y i = y j * value_2 _ _ (artin_galois_eq_lem_56 hψ hj i)
    rw [← e, ← _root_.mul_assoc, mul_inv_cancel₀ hy, _root_.one_mul]
  · rintro ⟨⟨j, hj⟩, h, hy, core_arithmetic_eq_lem_15176⟩
    refine ⟨j, hy, ?_⟩
    convert schemes_curves_eq_lem_870 hψ hj P h using 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [core_arithmetic_eq_lem_15176 i, ← _root_.mul_assoc, inv_mul_cancel₀ hy, _root_.one_mul]
    rfl

end SchemesCurvesNs192

open SchemesCurvesNs192 in
theorem schemes_curves_eq_lem_2940 : SchemesCurvesNs192 := by
  intro K G r κ ρ T ψ hψ
  exact ⟨⟨artin_galois_iff_of_mvpoly_poly_lem_72 hψ, fun _ => Iff.rfl, schemes_curves_iff_lem_138 hψ⟩, mvpoly_poly_iff_of_closed_lem_2 hψ⟩

end

end AbelianSetting.SchemesCurvesNs232
