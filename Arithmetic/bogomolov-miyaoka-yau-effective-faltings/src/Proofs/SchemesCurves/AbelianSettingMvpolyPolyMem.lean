import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs398

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MvPolynomial

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme} {U : Y.Opens} {P Q : Spec (.of R) ⟶ Y}

def IsMvpolyPolyMemPred6 (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem schemes_curves_le_lem_78 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : value_2 P U s = IsMvpolyPolyMemPred6 h s :=
  dite_eq_left h

theorem schemes_curves_le_lem_460 (h : ⊤ ≤ P ⁻¹ᵁ U) (f : R →+* S) :
    ⊤ ≤ (specMap f ≫ P) ⁻¹ᵁ U ∧ ∀ s, value_2 (specMap f ≫ P) U s = f (value_2 P U s) := by
  have h' : ⊤ ≤ (specMap f ≫ P) ⁻¹ᵁ U := fun x _ => h (Set.mem_univ (specMap f x))
  refine ⟨h', fun s => ?_⟩
  rw [value_2, value_2, dite_eq_left h, dite_eq_left h',
    ← Scheme.Hom.appLE_comp_appLE (specMap f) P U ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (P.appLE U ⊤ h s)) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f))

theorem schemes_curves_eq_lem_2246 (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) :
    specMap (IsMvpolyPolyMemPred6 h) ≫ hU.fromSpec = P := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  change Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, this, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem schemes_curves_le_lem_418 (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* R) :
    ⊤ ≤ (specMap φ ≫ hU.fromSpec) ⁻¹ᵁ U ∧ ∀ s, value_2 (specMap φ ≫ hU.fromSpec) U s = φ s := by
  have h : ⊤ ≤ (specMap φ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
    exact le_rfl
  refine ⟨h, fun s => ?_⟩
  have := Spec.map_injective ((cancel_mono hU.fromSpec).1 (schemes_curves_eq_lem_2246 hU h))
  rw [schemes_curves_le_lem_78 h]
  exact congrArg (fun f => f.hom s) this

theorem core_arithmetic_eq_lem_876 (hU : IsAffineOpen U) (hP : ⊤ ≤ P ⁻¹ᵁ U) (hQ : ⊤ ≤ Q ⁻¹ᵁ U)
    (e : ∀ s, value_2 P U s = value_2 Q U s) : P = Q := by
  rw [← schemes_curves_eq_lem_2246 hU hP, ← schemes_curves_eq_lem_2246 hU hQ,
    show IsMvpolyPolyMemPred6 hP = IsMvpolyPolyMemPred6 hQ from RingHom.ext fun s => by
    rw [← schemes_curves_le_lem_78, ← schemes_curves_le_lem_78, e]]

theorem schemes_curves_iff_lem_242 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ IsUnit (value_2 P U s) := by
  have := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq, basicOpen_eq_of_affine'] at this
  rw [← this, value_2, dite_eq_left h]
  generalize (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) = r
  refine ⟨fun k => by_contra fun n => ?_,
    fun k p _ m => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ m k)⟩
  obtain ⟨I, hI, m⟩ := exists_max_ideal_of_mem_nonunits n
  exact k (Set.mem_univ (⟨I, hI.isPrime⟩ : PrimeSpectrum R)) m

namespace AbelianVariety

variable {K : Ground} {A : AbelianVariety K} {m : ℕ} (c : A.WittSubspaceNs1084 m)

namespace WittSubspaceNs1084

def const (j : Fin m) : K →+* Γ(A.X.left, c.domain j) :=
  (Spec.preimage ((c.affine j).fromSpec ≫ A.X.hom)).hom

theorem mvpoly_poly_eq_lem_948 (j : Fin m) : specMap (c.const j) = (c.affine j).fromSpec ≫ A.X.hom :=
  Spec.map_preimage _

def mvpolyPolyDef_444 (j : Fin m) : MvPolynomial (Fin m) K →+* Γ(A.X.left, c.domain j) :=
  eval₂Hom (c.const j) (c.ratio j)

variable {c} {e : K →+* R} {j : Fin m}

theorem schemes_curves_eq_lem_296 (P : A.CoreArithmeticNs62 e) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) :
    (IsMvpolyPolyMemPred6 h).comp (c.const j) = e := by
  have w : P.left ≫ A.X.hom = specMap e := Over.w P
  rw [← schemes_curves_eq_lem_2246 (c.affine j) h, Category.assoc, ← mvpoly_poly_eq_lem_948] at w
  simp only [specMap] at w
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at w
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective w)

theorem schemes_curves_eq_of_mvpoly_poly_lem_48 (P : A.CoreArithmeticNs62 e) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) (p : MvPolynomial (Fin m) K) :
    value_2 P.left _ (c.mvpolyPolyDef_444 j p) = p.eval₂ e fun i => value_2 P.left _ (c.ratio j i) := by
  simp only [schemes_curves_le_lem_78 h, mvpolyPolyDef_444, coe_eval₂Hom, eval₂_comp_left, schemes_curves_eq_lem_296 P h]
  rfl

theorem surj_eq_lem_8 (j : Fin m) : Function.Surjective (c.mvpolyPolyDef_444 j) := by
  intro s
  obtain ⟨p, hp⟩ := c.generate j s
  let P : A.CoreArithmeticNs62 (c.const j) := Over.homMk (c.affine j).fromSpec (c.mvpoly_poly_eq_lem_948 j).symm
  have key := schemes_curves_le_lem_418 (c.affine j) (RingHom.id _)
  simp only [specMap, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] at key
  refine ⟨p, ?_⟩
  have := hp _ (c.const j) P key.1
  simp only [P, Over.homMk_left, key.2, RingHom.id_apply] at this
  rw [this]
  rfl

theorem schemes_curves_iff_lem_110 {P : Spec (.of R) ⟶ A.X.left} (h : ⊤ ≤ P ⁻¹ᵁ c.domain j) : value_2 P _ (c.ratio j j) = 1 := by
  rw [c.ratio_self, schemes_curves_le_lem_78 h, map_one]

theorem schemes_curves_iff_lem_68 {P : Spec (.of R) ⟶ A.X.left} (h : ⊤ ≤ P ⁻¹ᵁ c.domain j) (i : Fin m) :
    ⊤ ≤ P ⁻¹ᵁ c.domain i ↔ IsUnit (value_2 P _ (c.ratio j i)) := by
  rw [← schemes_curves_iff_lem_242 h, ← c.inf_eq]
  exact ⟨fun hi x hx => ⟨h hx, hi hx⟩, fun hu x hx => (hu hx).2⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_744 {P Q : A.CoreArithmeticNs62 e} (hP : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) (hQ : ⊤ ≤ Q.left ⁻¹ᵁ c.domain j)
    (core_arithmetic_eq_lem_15176 : ∀ i, value_2 P.left _ (c.ratio j i) = value_2 Q.left _ (c.ratio j i)) : P = Q := by
  refine Over.OverMorphism.ext (core_arithmetic_eq_lem_876 (c.affine j) hP hQ fun s => ?_)
  obtain ⟨p, rfl⟩ := c.surj_eq_lem_8 j s
  rw [schemes_curves_eq_of_mvpoly_poly_lem_48 P hP, schemes_curves_eq_of_mvpoly_poly_lem_48 Q hQ]
  exact congrArg (fun g => eval₂ e g p) (funext core_arithmetic_eq_lem_15176)

theorem mvpoly_poly_ne_zero_lem_8 (φ : Γ(A.X.left, c.domain j) →+* R) (hφ : φ.comp (c.const j) = e) :
    ∃ P : A.CoreArithmeticNs62 e, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ ∀ s, value_2 P.left _ s = φ s := by
  refine ⟨Over.homMk (specMap φ ≫ (c.affine j).fromSpec) ?_, schemes_curves_le_lem_418 (c.affine j) φ⟩
  change (specMap φ ≫ (c.affine j).fromSpec) ≫ A.X.hom = specMap e
  rw [Category.assoc, ← mvpoly_poly_eq_lem_948, ← hφ]
  simp [specMap, Spec.map_comp]

end WittSubspaceNs1084

end AbelianVariety

end

end AbelianSetting
