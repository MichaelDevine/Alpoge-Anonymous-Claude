import Proofs.SchemesCurves.SchemesCurvesNs232MvpolyPolyExists

namespace AbelianSetting.SchemesCurvesNs232

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries.LogCotangent

noncomputable section

namespace SchemesCurvesNs192

variable {K : Ground} {r : ℕ} {κ : Type} (ρ : κ → MvPolynomial (Fin (r + 1)) K) (o : Fin (r + 1))

abbrev mvpolyPolyDef_1234 : Type := MvPolynomial (Fin (r + 1)) K ⧸ Ideal.span (insert (X o - 1) (Set.range ρ))

def matrixDef_748 (i : Fin (r + 1)) : mvpolyPolyDef_1234 ρ o := Ideal.Quotient.mk _ (X i)

variable {ρ o}

theorem ideal_eq_of_mvpoly_poly_lem_66 (p : MvPolynomial (Fin (r + 1)) K) :
    aeval (matrixDef_748 ρ o) p = Ideal.Quotient.mk _ p := by
  have : aeval (matrixDef_748 ρ o) = Ideal.Quotient.mkₐ K (Ideal.span (insert (X o - 1) (Set.range ρ))) :=
    MvPolynomial.algHom_ext fun i => by simp [matrixDef_748]
  rw [this, Ideal.Quotient.mkₐ_eq_mk]

theorem ideal_eq_zero_lem_48 : matrixDef_748 ρ o o = 1 := by
  rw [matrixDef_748, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem ideal_eq_zero_lem_4 (i : κ) : aeval (matrixDef_748 ρ o) (ρ i) = 0 := by
  rw [ideal_eq_of_mvpoly_poly_lem_66, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

variable {R : Type} [CommRing R] [Algebra K R]

def idealDef_230 (x : Fin (r + 1) → R) (h₁ : x o = 1) (h : ∀ i, aeval x (ρ i) = 0) : mvpolyPolyDef_1234 ρ o →ₐ[K] R :=
  Ideal.Quotient.liftₐ _ (aeval x) fun p hp => by
    refine Submodule.span_induction (fun q hq => ?_) (map_zero _) (fun a b _ _ ha hb => by
      rw [map_add, ha, hb, add_zero]) (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
    rcases hq with rfl | ⟨i, rfl⟩
    · simp [h₁]
    · exact h i

theorem schemes_curves_eq_lem_1632 (x : Fin (r + 1) → R) (h₁ : x o = 1) (h : ∀ i, aeval x (ρ i) = 0) (i : Fin (r + 1)) :
    idealDef_230 x h₁ h (matrixDef_748 ρ o i) = x i :=
  (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X x i)

theorem schemes_curves_eq_lem_3688 {f g : mvpolyPolyDef_1234 ρ o →ₐ[K] R} (h : ∀ i, f (matrixDef_748 ρ o i) = g (matrixDef_748 ρ o i)) :
    f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

variable {G : SchemesCurvesNs232 K} (T : PolynomialRingsNs1094 ρ)
  (ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.ArtinGaloisNs1088 R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X))

def PolynomialRingsNs1922 : Prop :=
  ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T.ArtinGaloisNs1088 R),
    (ψ S (T.map f P)).toMul.left = specMap (f : R →+* S) ≫ (ψ R P).toMul.left

variable {T} (ho : T.IsChart o)

def schemesCurvesDef_90 : T.ArtinGaloisNs1088 (mvpolyPolyDef_1234 ρ o) :=
  (T.schemes_curves_exists_lem_120 ho ideal_eq_zero_lem_48 ideal_eq_zero_lem_4).choose

theorem schemes_curves_eq_lem_1224 : T.ArtinGaloisNs1958 (schemesCurvesDef_90 ho) o (matrixDef_748 ρ o) :=
  (T.schemes_curves_exists_lem_120 ho ideal_eq_zero_lem_48 ideal_eq_zero_lem_4).choose_spec

def matrixLinearDef_1256 : Spec (.of (mvpolyPolyDef_1234 ρ o)) ⟶ G.X.left :=
  (ψ _ (schemesCurvesDef_90 ho)).toMul.left

theorem schemes_curves_eq_lem_952 : matrixLinearDef_1256 ψ ho ≫ G.X.hom = specMap (algebraMap K (mvpolyPolyDef_1234 ρ o)) :=
  Over.w (ψ _ (schemesCurvesDef_90 ho)).toMul

variable {ψ}

theorem schemes_curves_eq_lem_1154 {P Q : T.ArtinGaloisNs1088 R} (h : (ψ R P).toMul.left = (ψ R Q).toMul.left) : P = Q :=
  (ψ R).injective (Additive.toMul.injective (Over.OverMorphism.ext h))

theorem schemes_curves_eq_lem_1166 (hψ : PolynomialRingsNs1922 T ψ) {P : T.ArtinGaloisNs1088 R} {x} (h : T.ArtinGaloisNs1958 P o x) :
    (ψ R P).toMul.left = specMap (idealDef_230 x (T.matrix_linear_iff_lem_538 h).1 (T.matrix_linear_iff_lem_538 h).2 : mvpolyPolyDef_1234 ρ o →+* R) ≫ matrixLinearDef_1256 ψ ho := by
  have e : T.map (idealDef_230 x (T.matrix_linear_iff_lem_538 h).1 (T.matrix_linear_iff_lem_538 h).2) (schemesCurvesDef_90 ho) = P := by
    refine T.ext (T.abelian_heights_iff_lem_144 _ (schemes_curves_eq_lem_1224 ho)) ?_
    convert h using 1
    exact funext fun i => schemes_curves_eq_lem_1632 _ _ _ i
  have := hψ _ R (idealDef_230 x (T.matrix_linear_iff_lem_538 h).1 (T.matrix_linear_iff_lem_538 h).2) (schemesCurvesDef_90 ho)
  rw [e] at this
  exact this

theorem schemes_curves_eq_lem_1904 (hψ : PolynomialRingsNs1922 T ψ) {R : CommRingCat} (g₁ g₂ : Spec R ⟶ Spec (.of (mvpolyPolyDef_1234 ρ o)))
    (h : g₁ ≫ matrixLinearDef_1256 ψ ho = g₂ ≫ matrixLinearDef_1256 ψ ho) : g₁ = g₂ := by
  rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂]
  set φ₁ := (Spec.preimage g₁).hom
  set φ₂ := (Spec.preimage g₂).hom
  letI : Algebra K R := (φ₁.comp (algebraMap K (mvpolyPolyDef_1234 ρ o))).toAlgebra
  have hc : φ₂.comp (algebraMap K (mvpolyPolyDef_1234 ρ o)) = φ₁.comp (algebraMap K (mvpolyPolyDef_1234 ρ o)) := by
    have := congrArg (· ≫ G.X.hom) h
    simp only [Category.assoc, schemes_curves_eq_lem_952] at this
    rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂, specMap, ← Spec.map_comp, ← Spec.map_comp] at this
    exact (congrArg CommRingCat.Hom.hom (Spec.map_injective this)).symm
  let f₁ : mvpolyPolyDef_1234 ρ o →ₐ[K] R := { φ₁ with commutes' := fun _ => rfl }
  let f₂ : mvpolyPolyDef_1234 ρ o →ₐ[K] R := { φ₂ with commutes' := fun a => congrArg (· a) hc }
  have e : T.map f₁ (schemesCurvesDef_90 ho) = T.map f₂ (schemesCurvesDef_90 ho) := by
    refine schemes_curves_eq_lem_1154 (ψ := ψ) ?_
    rw [hψ, hψ]
    have h' := h
    rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂] at h'
    exact h'
  have a₁ := T.abelian_heights_iff_lem_144 f₁ (schemes_curves_eq_lem_1224 ho)
  have a₂ := T.abelian_heights_iff_lem_144 f₂ (schemes_curves_eq_lem_1224 ho)
  rw [e] at a₁
  have hx := T.prop_fld_2234 a₁ a₂
  simp only [ideal_eq_zero_lem_48, map_one, one_smul] at hx
  have : f₁ = f₂ := schemes_curves_eq_lem_3688 fun i => congrFun hx i
  congr 1
  ext1
  exact congrArg AlgHom.toRingHom this

end SchemesCurvesNs192

end

end AbelianSetting.SchemesCurvesNs232
