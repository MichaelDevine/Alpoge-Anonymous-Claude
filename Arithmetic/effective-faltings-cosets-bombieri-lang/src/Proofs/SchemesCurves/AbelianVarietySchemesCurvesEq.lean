import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.GroupTheory.IndexNSmul
import Proofs.ArtinGalois.PolynomialRingsNs24ArtinGaloisEq

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry NumberField
variable {K F M : artinGaloisDef_1604}

theorem schemes_curves_eq_lem_3260 {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : SchemesCurvesPointsNs K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') (P : SchemesCurvesPointsNs2 A i) :
    (SchemesCurvesPointsNs2.schemesCurvesDef_528 A ψ h P).schemesCurvesDef = schemesCurvesDef_794 ψ ≫ P.schemesCurvesDef := rfl

theorem inj_prop_lem_244 {K R R' : Type} [Field K] [Field R] [Field R'] (A : SchemesCurvesPointsNs K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    Function.Injective (SchemesCurvesPointsNs2.schemesCurvesDef_528 A ψ h) := by
  intro P Q e
  have : Flat (schemesCurvesDef_794 ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (schemesCurvesDef_794 ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (schemesCurvesDef_794 ψ)
  exact SchemesCurvesPointsNs2.ext ((cancel_epi (schemesCurvesDef_794 ψ)).mp (congrArg SchemesCurvesPointsNs2.schemesCurvesDef e))

theorem schemes_curves_eq_lem_2704 (h : IsCardNeZeroPred) {A : SchemesCurvesPointsNs K} {σ : K →+* ℂ}
    {e : artinGaloisDef_782 →+* ℂ}
    (he : e.comp (algebraMap K artinGaloisDef_782) = σ) {n : ℕ} (hn : n ≠ 0) {P : SchemesCurvesPointsNs2 A σ}
      (hP : n • P = 0) :
    ∃ Q : SchemesCurvesStruct92 A, SchemesCurvesPointsNs2.schemesCurvesDef_528 A e he Q = P := by
  let f : (nsmulAddMonoidHom (α := SchemesCurvesStruct92 A) n).ker →
    (nsmulAddMonoidHom (α := SchemesCurvesPointsNs2 A σ) n).ker :=
    fun Q => ⟨SchemesCurvesPointsNs2.schemesCurvesDef_528 A e he Q.1, by
      show n • SchemesCurvesPointsNs2.schemesCurvesDef_528 A e he Q.1 = 0
      rw [← map_nsmul, show n • Q.1 = 0 from Q.2, map_zero]⟩
  have h1 := h K A ℂ σ n hn
  have h2 := h K A artinGaloisDef_782 (algebraMap K artinGaloisDef_782) n hn
  have : Finite (nsmulAddMonoidHom (α := SchemesCurvesPointsNs2 A σ) n).ker :=
    Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab => Subtype.ext (inj_prop_lem_244 A e he (congrArg Subtype.val hab)),
      h2.trans h1.symm⟩
  obtain ⟨Q, hQ⟩ := hf.2 ⟨P, hP⟩
  exact ⟨Q.1, congrArg Subtype.val hQ⟩

theorem schemes_curves_eq_lem_3508 : Nonempty (artinGaloisDef_782 →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ artinGaloisDef_782 := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : artinGaloisDef_782 →ₐ[ℚ] ℂ)⟩

theorem schemes_curves_mem_lem_100 [NumberField K] {z : artinGaloisDef_782} (h : ∀ g : primeDef_158 K,
    g.1 z = z) : z ∈ K := by
  have := galois_eq_lem_6 K
  have h1 : z ∈ (⊥ : IntermediateField K artinGaloisDef_782) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot]
    intro g
    exact h ⟨g.1.toRingEquiv, fun z hz => g.1.commutes ⟨z, hz⟩⟩
  obtain ⟨y, rfl⟩ := h1
  exact y.2

end ExplicitBounds.AbelianVariety

end

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open CategoryTheory AlgebraicGeometry NumberField
section
section Algebra
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

theorem schemes_curves_eq_lem_2378 {S : Subalgebra k Ω} (h : S.FG) : Nonempty (S →ₐ[k] k) := by
  have := (Subalgebra.fg_iff_finiteType S).1 h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

theorem schemes_curves_ne_zero_lem_48 {S : Subalgebra k Ω} (h : S.FG) {x : S} (hx : x ≠ 0) :
    ∃ s : S →ₐ[k] k, s x ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := h
  have le : S ≤ Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω) :=
    hT ▸ Algebra.adjoin_mono (by simp)
  obtain ⟨s⟩ :=
    schemes_curves_eq_lem_2378 (S := Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω)) ⟨_, rfl⟩
  refine ⟨s.comp (Subalgebra.inclusion le), fun e => one_ne_zero (α := k) ?_⟩
  have linear_recurrence_eq_lem_486 : Subalgebra.inclusion le x * ⟨(x : Ω)⁻¹, Algebra.subset_adjoin (by simp)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ fun z => hx (Subtype.ext z))
  rw [← map_one s, ← linear_recurrence_eq_lem_486, map_mul]
  exact mul_eq_zero_of_left e _

theorem schemes_curves_exists_lem_260 {S : Subalgebra k Ω} (h : S.FG) {x : S}
    (hf : (Set.range fun s : S →ₐ[k] k => s x).Finite) : ∃ c, algebraMap k S c = x := by
  have z : ∏ c ∈ hf.toFinset, (x - algebraMap k S c) = 0 := by
    by_contra z
    obtain ⟨s, hs⟩ := schemes_curves_ne_zero_lem_48 h z
    apply hs
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 ⟨s, rfl⟩) (by simp)
  obtain ⟨c, -, e⟩ := Finset.prod_eq_zero_iff.1 z
  exact ⟨c, (sub_eq_zero.1 e).symm⟩

end Algebra

variable {K : artinGaloisDef_1604} {X : SchemesCurvesPointsNs K}

theorem schemes_curves_eq_lem_3720 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {i : K →+* R}
    {j : K →+* S}
    {l : K →+* T} (φ : R →+* S) (ψ : S →+* T) (h : φ.comp i = j) (h' : ψ.comp j = l)
    {χ : R →+* T} (e : ψ.comp φ = χ) (h'' : χ.comp i = l) (P : SchemesCurvesPointsNs2 X i) :
    SchemesCurvesPointsNs2.schemesCurvesDef_528 X ψ h' (SchemesCurvesPointsNs2.schemesCurvesDef_528 X φ h P) = SchemesCurvesPointsNs2.schemesCurvesDef_528 X χ h'' P := by
  apply SchemesCurvesPointsNs2.ext
  rw [schemes_curves_eq_lem_3260, schemes_curves_eq_lem_3260, schemes_curves_eq_lem_3260, ← Category.assoc,
    schemes_curves_eq_lem_1108, e]

theorem schemes_curves_eq_lem_348 {R : Type} [CommRing R] {i : K →+* R} (h) (P : SchemesCurvesPointsNs2 X i) :
    SchemesCurvesPointsNs2.schemesCurvesDef_528 X (RingHom.id R) h P = P := by
  apply SchemesCurvesPointsNs2.ext
  rw [schemes_curves_eq_lem_3260]
  simp [schemesCurvesDef_794]

theorem inj_prop_lem_158 {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    {i : K →+* R} {j : K →+* S}
    {φ : R →+* S} (hφ : Function.Injective φ) (h : φ.comp i = j) :
    Function.Injective (SchemesCurvesPointsNs2.schemesCurvesDef_528 X φ h) := by
  intro P Q e
  have : IsDominant (schemesCurvesDef_794 φ) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le)⟩
  exact SchemesCurvesPointsNs2.ext (ext_of_isDominant_of_isSeparated X.X.hom
    ((schemes_curves_eq_lem_78 P).trans (schemes_curves_eq_lem_78 Q).symm) (schemesCurvesDef_794 φ)
      (congrArg SchemesCurvesPointsNs2.schemesCurvesDef e))

variable {Ω : Type} [Field Ω] [Algebra artinGaloisDef_782 Ω]

noncomputable abbrev schemesCurvesDef_422 (K : artinGaloisDef_1604) (R : Type) [CommRing R]
    [Algebra artinGaloisDef_782 R] : K →+* R :=
  (algebraMap artinGaloisDef_782 R).comp (algebraMap K artinGaloisDef_782)

theorem schemes_curves_eq_lem_664 {R S : Type} [CommRing R] [CommRing S] [Algebra artinGaloisDef_782 R]
    [Algebra artinGaloisDef_782 S]
    (s : R →ₐ[artinGaloisDef_782] S) : (s : R →+* S).comp (schemesCurvesDef_422 K R) = schemesCurvesDef_422 K S :=
  RingHom.ext fun _ => s.commutes _

theorem schemes_curves_exists_lem_306 (Q : SchemesCurvesPointsNs2 X (schemesCurvesDef_422 K Ω)) :
    ∃ (S : Subalgebra artinGaloisDef_782 Ω) (_ : S.FG) (Q' : SchemesCurvesPointsNs2 X (schemesCurvesDef_422 K S)),
    SchemesCurvesPointsNs2.schemesCurvesDef_528 X (S.val : S →+* Ω) (schemes_curves_eq_lem_664 _) Q' = Q ∧
    ((Set.range fun s : S →ₐ[artinGaloisDef_782] artinGaloisDef_782 =>
      SchemesCurvesPointsNs2.schemesCurvesDef_528 X (s : S →+* artinGaloisDef_782) (schemes_curves_eq_lem_664 s) Q').Finite →
      ∃ P : SchemesCurvesStruct92 X, SchemesCurvesPointsNs2.schemesCurvesDef_528 X (algebraMap artinGaloisDef_782 Ω) rfl P = Q) := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (Q.schemesCurvesDef x))
  have hr : Set.range Q.schemesCurvesDef ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j Q.schemesCurvesDef hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ X.X.hom)
  have e : Spec.map a ≫ j = Q.schemesCurvesDef := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (schemesCurvesDef_422 K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact schemes_curves_eq_lem_78 Q
  have hab' : ∀ y : K, a (b y) = algebraMap artinGaloisDef_782 Ω y := fun y =>
    congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) hab
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  let S := Algebra.adjoin artinGaloisDef_782 (↑(T.image a) : Set Ω)
  have mem : ∀ z, a.hom z ∈ S := fun z => by
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)
    | algebraMap y => exact (hab' y).symm ▸ S.algebraMap_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have pt : ∀ {R' : Type} [CommRing R'] {i : K →+* R'} (c : R →+* R'), c.comp b.hom = i →
      ∃ P : SchemesCurvesPointsNs2 X i, P.schemesCurvesDef = schemesCurvesDef_794 c ≫ j := by
    intro R' _ i c hc
    refine ⟨Additive.ofMul (Over.homMk (schemesCurvesDef_794 c ≫ j) ?_), rfl⟩
    change (schemesCurvesDef_794 c ≫ j) ≫ X.X.hom = schemesCurvesDef_794 i
    rw [Category.assoc, ← hb, ← hc, ← schemes_curves_eq_lem_1108]
    rfl
  obtain ⟨Q', hQ'⟩ := pt (i := schemesCurvesDef_422 K S) (a.hom.codRestrict S mem)
    (RingHom.ext fun y => Subtype.ext (hab' y))
  refine ⟨S, ⟨_, rfl⟩, Q', SchemesCurvesPointsNs2.ext ?_, fun hf => ?_⟩
  · rw [schemes_curves_eq_lem_3260, hQ', ← Category.assoc, schemes_curves_eq_lem_1108, ← e]
    rfl
  · have mor : ∀ s : S →ₐ[artinGaloisDef_782] artinGaloisDef_782,
      (SchemesCurvesPointsNs2.schemesCurvesDef_528 X (s : S →+* artinGaloisDef_782) (schemes_curves_eq_lem_664 s) Q').schemesCurvesDef =
        schemesCurvesDef_794 ((s : S →+* artinGaloisDef_782).comp (a.hom.codRestrict S mem)) ≫ j := fun s => by
      rw [schemes_curves_eq_lem_3260, hQ', ← Category.assoc, schemes_curves_eq_lem_1108]
    have k : ∀ z, ∃ c, algebraMap artinGaloisDef_782 S c = ⟨a.hom z, mem z⟩ := fun z => by
      refine schemes_curves_exists_lem_260 ⟨_, rfl⟩ ?_
      obtain ⟨u, hu⟩ := (Function.factorsThrough_iff
        (f := fun s : S →ₐ[artinGaloisDef_782] artinGaloisDef_782 =>
          SchemesCurvesPointsNs2.schemesCurvesDef_528 X (s : S →+* artinGaloisDef_782) (schemes_curves_eq_lem_664 s) Q')
        fun s : S →ₐ[artinGaloisDef_782] artinGaloisDef_782 => s ⟨a.hom z, mem z⟩).1 fun s s' h => by
          have h' := congrArg SchemesCurvesPointsNs2.schemesCurvesDef h
          rw [mor, mor, cancel_mono] at h'
          exact congrArg (fun f : R ⟶ .of artinGaloisDef_782 => f z) (Spec.map_injective h')
      rw [hu, Set.range_comp]
      exact hf.image u
    obtain ⟨s⟩ := schemes_curves_eq_lem_2378 (S := S) ⟨_, rfl⟩
    refine ⟨SchemesCurvesPointsNs2.schemesCurvesDef_528 X (s : S →+* artinGaloisDef_782) (schemes_curves_eq_lem_664 s) Q',
      SchemesCurvesPointsNs2.ext ?_⟩
    rw [schemes_curves_eq_lem_3260]
    refine (congrArg _ (mor s)).trans ?_
    rw [← Category.assoc, schemes_curves_eq_lem_1108, ← e]
    congr 2
    ext z
    obtain ⟨c, hc⟩ := k z
    change algebraMap artinGaloisDef_782 Ω (s ⟨a.hom z, mem z⟩) = a.hom z
    rw [← hc, s.commutes]
    exact congrArg Subtype.val hc

theorem schemes_curves_eq_lem_1288 {n : ℕ} {P : SchemesCurvesStruct92 X}
    {Q : SchemesCurvesPointsNs2 X (schemesCurvesDef_422 K Ω)}
    (h : n • Q = SchemesCurvesPointsNs2.schemesCurvesDef_528 X (algebraMap artinGaloisDef_782 Ω) rfl P) :
      ∃ Q₀ : SchemesCurvesStruct92 X, n • Q₀ = P := by
  obtain ⟨S, hS, Q', e, -⟩ := schemes_curves_exists_lem_306 Q
  obtain ⟨s⟩ := schemes_curves_eq_lem_2378 hS
  have k : n • Q' = SchemesCurvesPointsNs2.schemesCurvesDef_528 X (algebraMap artinGaloisDef_782 S) rfl P := by
    apply inj_prop_lem_158 (φ := (S.val : S →+* Ω)) Subtype.val_injective
      (schemes_curves_eq_lem_664 _)
    rw [map_nsmul, e, h, schemes_curves_eq_lem_3720 _ _ _ _ (χ := algebraMap artinGaloisDef_782 Ω) rfl]
  refine ⟨SchemesCurvesPointsNs2.schemesCurvesDef_528 X (s : S →+* artinGaloisDef_782) (schemes_curves_eq_lem_664 s) Q', ?_⟩
  have := congrArg (SchemesCurvesPointsNs2.schemesCurvesDef_528 X (s : S →+* artinGaloisDef_782) (schemes_curves_eq_lem_664 s)) k
  rw [map_nsmul] at this
  exact this.trans ((schemes_curves_eq_lem_3720 _ (s : S →+* artinGaloisDef_782) _ _ (χ := RingHom.id artinGaloisDef_782)
    (RingHom.ext s.commutes)
    rfl P).trans (schemes_curves_eq_lem_348 _ P))

theorem schemes_curves_prop_lem_818 {n : ℕ}
    (hf : Finite (nsmulAddMonoidHom (α := SchemesCurvesStruct92 X) n).ker) :
    Nat.card (nsmulAddMonoidHom (α := SchemesCurvesStruct92 X) n).ker =
      Nat.card (nsmulAddMonoidHom (α := SchemesCurvesPointsNs2 X (schemesCurvesDef_422 K Ω)) n).ker := by
  refine Nat.card_eq_of_bijective (fun P =>
    ⟨SchemesCurvesPointsNs2.schemesCurvesDef_528 X (algebraMap artinGaloisDef_782 Ω) rfl P.1, ?_⟩)
    ⟨fun P Q e => Subtype.ext (inj_prop_lem_244 X _ rfl (congrArg Subtype.val e)),
      fun Q => ?_⟩
  · show n • SchemesCurvesPointsNs2.schemesCurvesDef_528 X (algebraMap artinGaloisDef_782 Ω) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]
  · obtain ⟨S, hS, Q', e, h⟩ := schemes_curves_exists_lem_306 Q.1
    have k : n • Q' = 0 := by
      apply inj_prop_lem_158 (φ := (S.val : S →+* Ω)) Subtype.val_injective
        (schemes_curves_eq_lem_664 _)
      rw [map_nsmul, e, map_zero]
      exact Q.2
    obtain ⟨P, hP⟩ :=
      h ((Set.toFinite ((nsmulAddMonoidHom (α := SchemesCurvesStruct92 X) n).ker : Set
      (SchemesCurvesStruct92 X))).subset
      (by
        rintro _ ⟨s, rfl⟩
        exact (map_nsmul (SchemesCurvesPointsNs2.schemesCurvesDef_528 X (s : S →+* artinGaloisDef_782) (schemes_curves_eq_lem_664 s))
          n Q').symm.trans (by rw [k, map_zero])))
    refine ⟨⟨P, inj_prop_lem_244 X (algebraMap artinGaloisDef_782 Ω) rfl ?_⟩, Subtype.ext hP⟩
    show SchemesCurvesPointsNs2.schemesCurvesDef_528 X _ rfl (n • P) = _
    rw [map_nsmul, hP, map_zero]
    exact Q.2

theorem surj_prop_of_submodule_lem_2 {I G : Type} [Fintype I] [AddCommGroup G] {u : (I →
    ℂ) →+ G}
    (hs : Function.Surjective u) (h1 : DiscreteTopology u.ker)
    (h2 : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (nsmulAddMonoidHom (α := G) n) ∧
      Nat.card (nsmulAddMonoidHom (α := G) n).ker = n ^ (2 * Fintype.card I) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have d : ∀ z : I → ℂ, n • ((n : ℂ)⁻¹ • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ n0]
  have d' : ∀ z : I → ℂ, (n : ℂ)⁻¹ • (n • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ n0]
  refine ⟨fun P => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hs P
    exact ⟨u ((n : ℂ)⁻¹ • z), (map_nsmul u n _).symm.trans (congrArg u (d z))⟩
  have : DiscreteTopology u.ker.toIntSubmodule := h1
  have : IsZLattice ℝ u.ker.toIntSubmodule := ⟨h2⟩
  have := ZLattice.module_finite ℝ u.ker.toIntSubmodule
  have := ZLattice.module_free ℝ u.ker.toIntSubmodule
  let f : u.ker.toIntSubmodule →+ G :=
    AddMonoidHom.mk' (fun z => u ((n : ℂ)⁻¹ • z.1)) fun z z' => by
      rw [← map_add, ← smul_add]; rfl
  have e1 : f.range = (nsmulAddMonoidHom (α := G) n).ker := by
    ext P
    constructor
    · rintro ⟨z, rfl⟩
      exact ((map_nsmul u n _).symm.trans (congrArg u (d z.1))).trans z.2
    · intro hP
      obtain ⟨z, rfl⟩ := hs P
      exact ⟨⟨n • z, (map_nsmul u n z).trans hP⟩, congrArg u (d' z)⟩
  have e2 : f.ker = (nsmulAddMonoidHom (α := u.ker.toIntSubmodule) n).range := by
    ext z
    constructor
    · exact fun hz => ⟨⟨_, hz⟩, Subtype.ext (d z.1)⟩
    · rintro ⟨y, rfl⟩
      exact (congrArg u (d' y.1)).trans y.2
  rw [← e1, ← AddSubgroup.index_ker, e2, AddSubgroup.index_range_nsmul, ZLattice.rank ℝ]
  simp [Module.finrank_pi_fintype, mul_comm]

end

theorem schemes_curves_prop_lem_1594 (h₁ : IsSchemesCurvesEqPred288) (h₂ : IsSubmoduleEqPred30) :
    IsSurjNeZeroPred2 := by
  intro K X n hn
  obtain ⟨e⟩ := schemes_curves_eq_lem_3508
  let _ := e.toAlgebra
  obtain ⟨c⟩ := h₁ K X
  obtain ⟨u, hu⟩ := c.exp (schemesCurvesDef_422 K ℂ)
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := h₂ K X c.U c.t _ u hu
  obtain ⟨s, k⟩ := surj_prop_of_submodule_lem_2 hu.surj linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 hn
  rw [Fintype.card_fin] at k
  have : Finite (nsmulAddMonoidHom (α := SchemesCurvesPointsNs2 X (schemesCurvesDef_422 K ℂ)) n).ker :=
    Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn)
  refine ⟨fun P => ?_, (schemes_curves_prop_lem_818 ?_).trans k⟩
  · obtain ⟨Q, hQ⟩ := s (SchemesCurvesPointsNs2.schemesCurvesDef_528 X (algebraMap artinGaloisDef_782 ℂ) rfl P)
    exact schemes_curves_eq_lem_1288 hQ
  · refine Finite.of_injective
      (β := (nsmulAddMonoidHom (α := SchemesCurvesPointsNs2 X (schemesCurvesDef_422 K ℂ)) n).ker)
      (fun P => ⟨SchemesCurvesPointsNs2.schemesCurvesDef_528 X (algebraMap artinGaloisDef_782 ℂ) rfl P.1, ?_⟩)
      fun P Q e => Subtype.ext (inj_prop_lem_244 X _ rfl (congrArg Subtype.val e))
    show n • SchemesCurvesPointsNs2.schemesCurvesDef_528 X (algebraMap artinGaloisDef_782 ℂ) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]

theorem schemes_curves_eq_lem_1518 (h : IsSurjNeZeroPred2) : IsCardNeZeroPred := by
  intro K X Ω _ _ i n hn
  have : Algebra.IsAlgebraic ℚ artinGaloisDef_782 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K artinGaloisDef_782 := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨e, rfl⟩ : ∃ e : artinGaloisDef_782 →+* Ω, e.comp (algebraMap K artinGaloisDef_782) = i := by
    let _ := i.toAlgebra
    let e : artinGaloisDef_782 →ₐ[K] Ω := IsAlgClosed.lift
    exact ⟨e, RingHom.ext e.commutes⟩
  let _ := e.toAlgebra
  have k := (h K X n hn).2
  exact (schemes_curves_prop_lem_818 (Ω := Ω) (Nat.finite_of_card_ne_zero
    (k ▸ pow_ne_zero _ hn))).symm.trans k

end ExplicitBounds.AbelianVariety

end
