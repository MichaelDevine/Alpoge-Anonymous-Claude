import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.GroupTheory.IndexNSmul
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq11

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry NumberField
variable {K F M : intermediateFieldDef_80}

theorem eq_of_ring_hom_lem_361 {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : AuxNs4790 K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') (P : AuxNs5425 A i) :
    (AuxNs5425.ringHomDef_94 A ψ h P).schemeRingHomDef = schemeRingHomDef_28 ψ ≫ P.schemeRingHomDef := rfl

theorem injective_of_ring_hom_lem_10 {K R R' : Type} [Field K] [Field R] [Field R'] (A : AuxNs4790 K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    Function.Injective (AuxNs5425.ringHomDef_94 A ψ h) := by
  intro P Q e
  have : Flat (schemeRingHomDef_28 ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (schemeRingHomDef_28 ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (schemeRingHomDef_28 ψ)
  exact AuxNs5425.ext ((cancel_epi (schemeRingHomDef_28 ψ)).mp (congrArg AuxNs5425.schemeRingHomDef e))

theorem eq_of_ring_hom_alg_hom_lem_34 (h : ringHomCardDef) {A : AuxNs4790 K} {σ : K →+* ℂ}
    {e : auxDef_6726 →+* ℂ}
    (he : e.comp (algebraMap K auxDef_6726) = σ) {n : ℕ} (hn : n ≠ 0) {P : AuxNs5425 A σ}
      (hP : n • P = 0) :
    ∃ Q : auxDef_4766 A, AuxNs5425.ringHomDef_94 A e he Q = P := by
  let f : (nsmulAddMonoidHom (α := auxDef_4766 A) n).ker →
    (nsmulAddMonoidHom (α := AuxNs5425 A σ) n).ker :=
    fun Q => ⟨AuxNs5425.ringHomDef_94 A e he Q.1, by
      show n • AuxNs5425.ringHomDef_94 A e he Q.1 = 0
      rw [← map_nsmul, show n • Q.1 = 0 from Q.2, map_zero]⟩
  have h1 := h K A ℂ σ n hn
  have h2 := h K A auxDef_6726 (algebraMap K auxDef_6726) n hn
  have : Finite (nsmulAddMonoidHom (α := AuxNs5425 A σ) n).ker :=
    Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab => Subtype.ext (injective_of_ring_hom_lem_10 A e he (congrArg Subtype.val hab)),
      h2.trans h1.symm⟩
  obtain ⟨Q, hQ⟩ := hf.2 ⟨P, hP⟩
  exact ⟨Q.1, congrArg Subtype.val hQ⟩

theorem ring_hom_complex_nonempty_lem_7 : Nonempty (auxDef_6726 →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ auxDef_6726 := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : auxDef_6726 →ₐ[ℚ] ℂ)⟩

theorem mem_of_number_field_lem_2 [NumberField K] {z : auxDef_6726} (h : ∀ g : auxDef_8156 K,
    g.1 z = z) : z ∈ K := by
  have := galois_lem_4 K
  have h1 : z ∈ (⊥ : IntermediateField K auxDef_6726) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot]
    intro g
    exact h ⟨g.1.toRingEquiv, fun z hz => g.1.commutes ⟨z, hz⟩⟩
  obtain ⟨y, rfl⟩ := h1
  exact y.2

end aux_sym_4781.AuxNs6036

end

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open CategoryTheory AlgebraicGeometry NumberField
section
section Algebra
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

theorem alg_hom_nonempty_of_subalgebra_lem_2 {S : Subalgebra k Ω} (h : S.FG) : Nonempty (S →ₐ[k] k) := by
  have := (Subalgebra.fg_iff_finiteType S).1 h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

theorem alg_hom_ne_zero_of_subalgebra_lem_2 {S : Subalgebra k Ω} (h : S.FG) {x : S} (hx : x ≠ 0) :
    ∃ s : S →ₐ[k] k, s x ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := h
  have le : S ≤ Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω) :=
    hT ▸ Algebra.adjoin_mono (by simp)
  obtain ⟨s⟩ :=
    alg_hom_nonempty_of_subalgebra_lem_2 (S := Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω)) ⟨_, rfl⟩
  refine ⟨s.comp (Subalgebra.inclusion le), fun e => one_ne_zero (α := k) ?_⟩
  have aux_sym_5336 : Subalgebra.inclusion le x * ⟨(x : Ω)⁻¹, Algebra.subset_adjoin (by simp)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ fun z => hx (Subtype.ext z))
  rw [← map_one s, ← aux_sym_5336, map_mul]
  exact mul_eq_zero_of_left e _

theorem alg_hom_eq_of_subalgebra_lem_4 {S : Subalgebra k Ω} (h : S.FG) {x : S}
    (hf : (Set.range fun s : S →ₐ[k] k => s x).Finite) : ∃ c, algebraMap k S c = x := by
  have z : ∏ c ∈ hf.toFinset, (x - algebraMap k S c) = 0 := by
    by_contra z
    obtain ⟨s, hs⟩ := alg_hom_ne_zero_of_subalgebra_lem_2 h z
    apply hs
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 ⟨s, rfl⟩) (by simp)
  obtain ⟨c, -, e⟩ := Finset.prod_eq_zero_iff.1 z
  exact ⟨c, (sub_eq_zero.1 e).symm⟩

end Algebra

variable {K : intermediateFieldDef_80} {X : AuxNs4790 K}

theorem eq_of_ring_hom_lem_415 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {i : K →+* R}
    {j : K →+* S}
    {l : K →+* T} (φ : R →+* S) (ψ : S →+* T) (h : φ.comp i = j) (h' : ψ.comp j = l)
    {χ : R →+* T} (e : ψ.comp φ = χ) (h'' : χ.comp i = l) (P : AuxNs5425 X i) :
    AuxNs5425.ringHomDef_94 X ψ h' (AuxNs5425.ringHomDef_94 X φ h P) = AuxNs5425.ringHomDef_94 X χ h'' P := by
  apply AuxNs5425.ext
  rw [eq_of_ring_hom_lem_361, eq_of_ring_hom_lem_361, eq_of_ring_hom_lem_361, ← Category.assoc,
    eq_of_ring_hom_lem_136, e]

theorem ring_hom_eq_lem_16 {R : Type} [CommRing R] {i : K →+* R} (h) (P : AuxNs5425 X i) :
    AuxNs5425.ringHomDef_94 X (RingHom.id R) h P = P := by
  apply AuxNs5425.ext
  rw [eq_of_ring_hom_lem_361]
  simp [schemeRingHomDef_28]

theorem injective_of_ring_hom_lem_5 {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    {i : K →+* R} {j : K →+* S}
    {φ : R →+* S} (hφ : Function.Injective φ) (h : φ.comp i = j) :
    Function.Injective (AuxNs5425.ringHomDef_94 X φ h) := by
  intro P Q e
  have : IsDominant (schemeRingHomDef_28 φ) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le)⟩
  exact AuxNs5425.ext (ext_of_isDominant_of_isSeparated X.X.hom
    ((eq_of_ring_hom_lem_15 P).trans (eq_of_ring_hom_lem_15 Q).symm) (schemeRingHomDef_28 φ)
      (congrArg AuxNs5425.schemeRingHomDef e))

variable {Ω : Type} [Field Ω] [Algebra auxDef_6726 Ω]

noncomputable abbrev algHomDef_131 (K : intermediateFieldDef_80) (R : Type) [CommRing R]
    [Algebra auxDef_6726 R] : K →+* R :=
  (algebraMap auxDef_6726 R).comp (algebraMap K auxDef_6726)

theorem ring_hom_eq_of_alg_hom_lem_2 {R S : Type} [CommRing R] [CommRing S] [Algebra auxDef_6726 R]
    [Algebra auxDef_6726 S]
    (s : R →ₐ[auxDef_6726] S) : (s : R →+* S).comp (algHomDef_131 K R) = algHomDef_131 K S :=
  RingHom.ext fun _ => s.commutes _

theorem ring_hom_alg_hom_eq_lem_50 (Q : AuxNs5425 X (algHomDef_131 K Ω)) :
    ∃ (S : Subalgebra auxDef_6726 Ω) (_ : S.FG) (Q' : AuxNs5425 X (algHomDef_131 K S)),
    AuxNs5425.ringHomDef_94 X (S.val : S →+* Ω) (ring_hom_eq_of_alg_hom_lem_2 _) Q' = Q ∧
    ((Set.range fun s : S →ₐ[auxDef_6726] auxDef_6726 =>
      AuxNs5425.ringHomDef_94 X (s : S →+* auxDef_6726) (ring_hom_eq_of_alg_hom_lem_2 s) Q').Finite →
      ∃ P : auxDef_4766 X, AuxNs5425.ringHomDef_94 X (algebraMap auxDef_6726 Ω) rfl P = Q) := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (Q.schemeRingHomDef x))
  have hr : Set.range Q.schemeRingHomDef ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j Q.schemeRingHomDef hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ X.X.hom)
  have e : Spec.map a ≫ j = Q.schemeRingHomDef := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (algHomDef_131 K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact eq_of_ring_hom_lem_15 Q
  have hab' : ∀ y : K, a (b y) = algebraMap auxDef_6726 Ω y := fun y =>
    congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) hab
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  let S := Algebra.adjoin auxDef_6726 (↑(T.image a) : Set Ω)
  have mem : ∀ z, a.hom z ∈ S := fun z => by
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)
    | algebraMap y => exact (hab' y).symm ▸ S.algebraMap_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have pt : ∀ {R' : Type} [CommRing R'] {i : K →+* R'} (c : R →+* R'), c.comp b.hom = i →
      ∃ P : AuxNs5425 X i, P.schemeRingHomDef = schemeRingHomDef_28 c ≫ j := by
    intro R' _ i c hc
    refine ⟨Additive.ofMul (Over.homMk (schemeRingHomDef_28 c ≫ j) ?_), rfl⟩
    change (schemeRingHomDef_28 c ≫ j) ≫ X.X.hom = schemeRingHomDef_28 i
    rw [Category.assoc, ← hb, ← hc, ← eq_of_ring_hom_lem_136]
    rfl
  obtain ⟨Q', hQ'⟩ := pt (i := algHomDef_131 K S) (a.hom.codRestrict S mem)
    (RingHom.ext fun y => Subtype.ext (hab' y))
  refine ⟨S, ⟨_, rfl⟩, Q', AuxNs5425.ext ?_, fun hf => ?_⟩
  · rw [eq_of_ring_hom_lem_361, hQ', ← Category.assoc, eq_of_ring_hom_lem_136, ← e]
    rfl
  · have mor : ∀ s : S →ₐ[auxDef_6726] auxDef_6726,
      (AuxNs5425.ringHomDef_94 X (s : S →+* auxDef_6726) (ring_hom_eq_of_alg_hom_lem_2 s) Q').schemeRingHomDef =
        schemeRingHomDef_28 ((s : S →+* auxDef_6726).comp (a.hom.codRestrict S mem)) ≫ j := fun s => by
      rw [eq_of_ring_hom_lem_361, hQ', ← Category.assoc, eq_of_ring_hom_lem_136]
    have k : ∀ z, ∃ c, algebraMap auxDef_6726 S c = ⟨a.hom z, mem z⟩ := fun z => by
      refine alg_hom_eq_of_subalgebra_lem_4 ⟨_, rfl⟩ ?_
      obtain ⟨u, hu⟩ := (Function.factorsThrough_iff
        (f := fun s : S →ₐ[auxDef_6726] auxDef_6726 =>
          AuxNs5425.ringHomDef_94 X (s : S →+* auxDef_6726) (ring_hom_eq_of_alg_hom_lem_2 s) Q')
        fun s : S →ₐ[auxDef_6726] auxDef_6726 => s ⟨a.hom z, mem z⟩).1 fun s s' h => by
          have h' := congrArg AuxNs5425.schemeRingHomDef h
          rw [mor, mor, cancel_mono] at h'
          exact congrArg (fun f : R ⟶ .of auxDef_6726 => f z) (Spec.map_injective h')
      rw [hu, Set.range_comp]
      exact hf.image u
    obtain ⟨s⟩ := alg_hom_nonempty_of_subalgebra_lem_2 (S := S) ⟨_, rfl⟩
    refine ⟨AuxNs5425.ringHomDef_94 X (s : S →+* auxDef_6726) (ring_hom_eq_of_alg_hom_lem_2 s) Q',
      AuxNs5425.ext ?_⟩
    rw [eq_of_ring_hom_lem_361]
    refine (congrArg _ (mor s)).trans ?_
    rw [← Category.assoc, eq_of_ring_hom_lem_136, ← e]
    congr 2
    ext z
    obtain ⟨c, hc⟩ := k z
    change algebraMap auxDef_6726 Ω (s ⟨a.hom z, mem z⟩) = a.hom z
    rw [← hc, s.commutes]
    exact congrArg Subtype.val hc

theorem eq_of_alg_hom_lem_88 {n : ℕ} {P : auxDef_4766 X}
    {Q : AuxNs5425 X (algHomDef_131 K Ω)}
    (h : n • Q = AuxNs5425.ringHomDef_94 X (algebraMap auxDef_6726 Ω) rfl P) :
      ∃ Q₀ : auxDef_4766 X, n • Q₀ = P := by
  obtain ⟨S, hS, Q', e, -⟩ := ring_hom_alg_hom_eq_lem_50 Q
  obtain ⟨s⟩ := alg_hom_nonempty_of_subalgebra_lem_2 hS
  have k : n • Q' = AuxNs5425.ringHomDef_94 X (algebraMap auxDef_6726 S) rfl P := by
    apply injective_of_ring_hom_lem_5 (φ := (S.val : S →+* Ω)) Subtype.val_injective
      (ring_hom_eq_of_alg_hom_lem_2 _)
    rw [map_nsmul, e, h, eq_of_ring_hom_lem_415 _ _ _ _ (χ := algebraMap auxDef_6726 Ω) rfl]
  refine ⟨AuxNs5425.ringHomDef_94 X (s : S →+* auxDef_6726) (ring_hom_eq_of_alg_hom_lem_2 s) Q', ?_⟩
  have := congrArg (AuxNs5425.ringHomDef_94 X (s : S →+* auxDef_6726) (ring_hom_eq_of_alg_hom_lem_2 s)) k
  rw [map_nsmul] at this
  exact this.trans ((eq_of_ring_hom_lem_415 _ (s : S →+* auxDef_6726) _ _ (χ := RingHom.id auxDef_6726)
    (RingHom.ext s.commutes)
    rfl P).trans (ring_hom_eq_lem_16 _ P))

theorem card_lem_78 {n : ℕ}
    (hf : Finite (nsmulAddMonoidHom (α := auxDef_4766 X) n).ker) :
    Nat.card (nsmulAddMonoidHom (α := auxDef_4766 X) n).ker =
      Nat.card (nsmulAddMonoidHom (α := AuxNs5425 X (algHomDef_131 K Ω)) n).ker := by
  refine Nat.card_eq_of_bijective (fun P =>
    ⟨AuxNs5425.ringHomDef_94 X (algebraMap auxDef_6726 Ω) rfl P.1, ?_⟩)
    ⟨fun P Q e => Subtype.ext (injective_of_ring_hom_lem_10 X _ rfl (congrArg Subtype.val e)),
      fun Q => ?_⟩
  · show n • AuxNs5425.ringHomDef_94 X (algebraMap auxDef_6726 Ω) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]
  · obtain ⟨S, hS, Q', e, h⟩ := ring_hom_alg_hom_eq_lem_50 Q.1
    have k : n • Q' = 0 := by
      apply injective_of_ring_hom_lem_5 (φ := (S.val : S →+* Ω)) Subtype.val_injective
        (ring_hom_eq_of_alg_hom_lem_2 _)
      rw [map_nsmul, e, map_zero]
      exact Q.2
    obtain ⟨P, hP⟩ :=
      h ((Set.toFinite ((nsmulAddMonoidHom (α := auxDef_4766 X) n).ker : Set
      (auxDef_4766 X))).subset
      (by
        rintro _ ⟨s, rfl⟩
        exact (map_nsmul (AuxNs5425.ringHomDef_94 X (s : S →+* auxDef_6726) (ring_hom_eq_of_alg_hom_lem_2 s))
          n Q').symm.trans (by rw [k, map_zero])))
    refine ⟨⟨P, injective_of_ring_hom_lem_10 X (algebraMap auxDef_6726 Ω) rfl ?_⟩, Subtype.ext hP⟩
    show AuxNs5425.ringHomDef_94 X _ rfl (n • P) = _
    rw [map_nsmul, hP, map_zero]
    exact Q.2

theorem card_eq_of_submodule_complex_lem_3 {I G : Type} [Fintype I] [AddCommGroup G] {u : (I →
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

theorem aux_lem_31709 (h₁ : auxDef_9572) (h₂ : submoduleRingHomComplexDef_5) :
    cardDef_104 := by
  intro K X n hn
  obtain ⟨e⟩ := ring_hom_complex_nonempty_lem_7
  let _ := e.toAlgebra
  obtain ⟨c⟩ := h₁ K X
  obtain ⟨u, hu⟩ := c.exp (algHomDef_131 K ℂ)
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := h₂ K X c.U c.t _ u hu
  obtain ⟨s, k⟩ := card_eq_of_submodule_complex_lem_3 hu.surj aux_sym_5336 aux_sym_5555 hn
  rw [Fintype.card_fin] at k
  have : Finite (nsmulAddMonoidHom (α := AuxNs5425 X (algHomDef_131 K ℂ)) n).ker :=
    Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn)
  refine ⟨fun P => ?_, (card_lem_78 ?_).trans k⟩
  · obtain ⟨Q, hQ⟩ := s (AuxNs5425.ringHomDef_94 X (algebraMap auxDef_6726 ℂ) rfl P)
    exact eq_of_alg_hom_lem_88 hQ
  · refine Finite.of_injective
      (β := (nsmulAddMonoidHom (α := AuxNs5425 X (algHomDef_131 K ℂ)) n).ker)
      (fun P => ⟨AuxNs5425.ringHomDef_94 X (algebraMap auxDef_6726 ℂ) rfl P.1, ?_⟩)
      fun P Q e => Subtype.ext (injective_of_ring_hom_lem_10 X _ rfl (congrArg Subtype.val e))
    show n • AuxNs5425.ringHomDef_94 X (algebraMap auxDef_6726 ℂ) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]

theorem aux_lem_12413 (h : cardDef_104) : ringHomCardDef := by
  intro K X Ω _ _ i n hn
  have : Algebra.IsAlgebraic ℚ auxDef_6726 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K auxDef_6726 := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨e, rfl⟩ : ∃ e : auxDef_6726 →+* Ω, e.comp (algebraMap K auxDef_6726) = i := by
    let _ := i.toAlgebra
    let e : auxDef_6726 →ₐ[K] Ω := IsAlgClosed.lift
    exact ⟨e, RingHom.ext e.commutes⟩
  let _ := e.toAlgebra
  have k := (h K X n hn).2
  exact (card_lem_78 (Ω := Ω) (Nat.finite_of_card_ne_zero
    (k ▸ pow_ne_zero _ hn))).symm.trans k

end aux_sym_4781.AuxNs6036

end
