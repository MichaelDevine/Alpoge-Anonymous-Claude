import Proofs.SchemesCurves.SchemesCurvesNs232SchemesCurvesLe

namespace AbelianSetting.SchemesCurvesNs232

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries.LogCotangent

noncomputable section

namespace SchemesCurvesNs192

variable {K : Ground} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : SchemesCurvesNs232 K}
  {T : PolynomialRingsNs1094 ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.ArtinGaloisNs1088 R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X)}
  (hψ : PolynomialRingsNs1922 T ψ) {j : Fin (r + 1)} (hj : T.IsChart j)

def constants_2 : K →+* Γ(G.X.left, IsSchemesCurvesIffPred34 hψ j) :=
  (Spec.preimage ((schemes_curves_eq_lem_162 hj hψ).fromSpec ≫ G.X.hom)).hom

theorem schemes_curves_eq_lem_1870 :
    (schemes_curves_eq_lem_162 hj hψ).fromSpec ≫ G.X.hom = specMap (constants_2 hψ hj) :=
  (Spec.map_preimage _).symm

theorem schemes_curves_eq_lem_1320 {R : Type} [CommRing R] (e : K →+* R) (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = specMap e) (h : ⊤ ≤ P ⁻¹ᵁ IsSchemesCurvesIffPred34 hψ j) : (IsMvpolyPolyMemPred6 h).comp (constants_2 hψ hj) = e := by
  rw [← schemes_curves_eq_lem_2246 (schemes_curves_eq_lem_162 hj hψ) h, Category.assoc, schemes_curves_eq_lem_1870] at hP
  simp only [specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at hP
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hP)

theorem mvpoly_poly_exists_lem_32 : ∃ x : Fin (r + 1) → Γ(G.X.left, IsSchemesCurvesIffPred34 hψ j),
    letI := (constants_2 hψ hj).toAlgebra
    T.ArtinGaloisNs1958 (wittCoeffDef_12 (ψ := ψ) (schemes_curves_eq_lem_162 hj hψ).fromSpec (schemes_curves_eq_lem_1870 hψ hj)) j x := by
  letI := (constants_2 hψ hj).toAlgebra
  refine (schemes_curves_iff_lem_248 hψ _ j).1 ?_
  rw [schemes_curves_prop_lem_790, (schemes_curves_eq_lem_162 hj hψ).fromSpec_preimage_self]

def artin_galois_eq_lem_56 : Fin (r + 1) → Γ(G.X.left, IsSchemesCurvesIffPred34 hψ j) := (mvpoly_poly_exists_lem_32 hψ hj).choose

theorem ratio_self : artin_galois_eq_lem_56 hψ hj j = 1 :=
  letI := (constants_2 hψ hj).toAlgebra
  (T.matrix_linear_iff_lem_538 (mvpoly_poly_exists_lem_32 hψ hj).choose_spec).1

theorem schemes_curves_eq_lem_870 {R : Type} [CommRing R] [Algebra K R] (P : T.ArtinGaloisNs1088 R)
    (h : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ IsSchemesCurvesIffPred34 hψ j) :
    T.ArtinGaloisNs1958 P j fun i => value_2 (ψ R P).toMul.left _ (artin_galois_eq_lem_56 hψ hj i) := by
  letI := (constants_2 hψ hj).toAlgebra
  have e₁ := schemes_curves_eq_lem_2246 (schemes_curves_eq_lem_162 hj hψ) h
  have hc := schemes_curves_eq_lem_1320 hψ hj (algebraMap K R) _ (Over.w (ψ R P).toMul) h
  let eK : Γ(G.X.left, IsSchemesCurvesIffPred34 hψ j) →ₐ[K] R := { IsMvpolyPolyMemPred6 h with commutes' := fun a => congrArg (· a) hc }
  have ht : T.map eK (wittCoeffDef_12 (ψ := ψ) _ (schemes_curves_eq_lem_1870 hψ hj)) = P :=
    schemes_curves_eq_lem_1154 (ψ := ψ) (by rw [hψ, schemes_curves_prop_lem_790]; exact e₁)
  have := T.abelian_heights_iff_lem_144 eK (mvpoly_poly_exists_lem_32 hψ hj).choose_spec
  rw [ht] at this
  convert this using 2 with i
  exact schemes_curves_le_lem_78 h _

theorem ideal_eq_of_mvpoly_poly_lem_52 {R : Type} [CommRing R] [Algebra K R] (x : Fin (r + 1) → R) (h₁ : x j = 1)
    (h : ∀ i, aeval x (ρ i) = 0) (q : MvPolynomial (Fin (r + 1)) K) :
    idealDef_230 x h₁ h (Ideal.Quotient.mk _ q) = aeval x q :=
  Ideal.Quotient.lift_mk _ _ _

theorem mvpoly_poly_eq_lem_1408 (s : Γ(G.X.left, IsSchemesCurvesIffPred34 hψ j)) :
    ∃ p : MvPolynomial (Fin (r + 1)) K, s = p.eval₂ (constants_2 hψ hj) (artin_galois_eq_lem_56 hψ hj) := by
  letI := (constants_2 hψ hj).toAlgebra
  have hU := schemes_curves_eq_lem_162 hj hψ
  have hat := (mvpoly_poly_exists_lem_32 hψ hj).choose_spec
  have e₁ := schemes_curves_eq_lem_1166 hj hψ hat
  rw [schemes_curves_prop_lem_790] at e₁
  have e₂ := schemes_curves_eq_lem_2246 hU (schemes_curves_exists_lem_170 hj hψ)
  rw [← e₂, ← Category.assoc] at e₁
  have e₃ := (cancel_mono hU.fromSpec).1 (e₁.symm.trans (Category.id_comp _).symm)
  simp only [specMap, ← Spec.map_comp] at e₃
  rw [← Spec.map_id] at e₃
  have e₄ := congrArg CommRingCat.Hom.hom (Spec.map_injective e₃)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (IsMvpolyPolyMemPred6 (schemes_curves_exists_lem_170 hj hψ) s)
  refine ⟨p, ?_⟩
  refine (RingHom.congr_fun e₄ s).symm.trans ?_
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rw [← hp, AlgHom.coe_toRingHom, ideal_eq_of_mvpoly_poly_lem_52]
  rfl

theorem schemes_curves_le_of_mvpoly_poly_lem (s : Γ(G.X.left, IsSchemesCurvesIffPred34 hψ j)) :
    ∃ p : MvPolynomial (Fin (r + 1)) K, ∀ (R : Type) [CommRing R] (e : K →+* R) (P : Spec (.of R) ⟶ G.X.left),
      P ≫ G.X.hom = specMap e → ∀ h : ⊤ ≤ P ⁻¹ᵁ IsSchemesCurvesIffPred34 hψ j,
        value_2 P _ s = p.eval₂ e fun i => value_2 P _ (artin_galois_eq_lem_56 hψ hj i) := by
  obtain ⟨p, rfl⟩ := mvpoly_poly_eq_lem_1408 hψ hj s
  refine ⟨p, fun R _ e P hP h => ?_⟩
  rw [schemes_curves_le_lem_78 h, eval₂_comp_left, schemes_curves_eq_lem_1320 hψ hj e P hP h]
  congr 1
  funext i
  exact (schemes_curves_le_lem_78 h _).symm

include hj in
theorem schemes_curves_iff_lem_18 {i : Fin (r + 1)} (hi : T.IsChart i) {R : Type} [CommRing R] [Algebra K R]
    (P : T.ArtinGaloisNs1088 R) (h : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ IsSchemesCurvesIffPred34 hψ j) :
    ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ IsSchemesCurvesIffPred34 hψ i ↔ IsUnit (value_2 (ψ R P).toMul.left _ (artin_galois_eq_lem_56 hψ hj i)) := by
  have core_arithmetic_eq_lem_15176 := schemes_curves_eq_lem_870 hψ hj P h
  rw [schemes_curves_iff_lem_248]
  constructor
  · rintro ⟨y, hy⟩
    have e := congrFun (T.prop_fld_2234 core_arithmetic_eq_lem_15176 hy) j
    rw [(T.matrix_linear_iff_lem_538 core_arithmetic_eq_lem_15176).1, Pi.smul_apply, smul_eq_mul] at e
    exact IsUnit.of_mul_eq_one _ e.symm
  · rintro ⟨u, hu⟩
    refine ⟨_, T.smul hi core_arithmetic_eq_lem_15176 (u := ↑u⁻¹) ?_⟩
    rw [← hu, Units.inv_mul]

end SchemesCurvesNs192

end

end AbelianSetting.SchemesCurvesNs232
