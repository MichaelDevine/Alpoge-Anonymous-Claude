import Mathlib.AlgebraicGeometry.SpreadingOut
import Proofs.Scheme.SchemeMvpolyMatrixEq3
import Proofs.NumberField.NumberFieldMatrixFinrankIff2

section

section
open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K M : intermediateFieldDef_80} {e : auxDef_6726 →+* ℂ} {ε : ℚ → auxDef_6726} {g : ℕ}

abbrev ringHomAlgHomComplexDef_26 (A : AuxNs4790 K) (e : auxDef_6726 →+* ℂ) :=
  AuxNs5425 A (e.comp (algebraMap K auxDef_6726))

abbrev ringHomComplexDef_41 (A : AuxNs4790 K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) :
    ringHomAlgHomComplexDef_26 A e →+ ringHomAlgHomComplexDef_26 A e :=
  AuxNs5425.ringHomDef_94 A (σ : ℂ →+* ℂ) (ring_hom_alg_hom_eq_lem_42 h)

structure AuxNs4145 (A : AuxNs4790 K) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (j : auxDef_5114 (Fin g) →+ ringHomAlgHomComplexDef_26 A e) : Prop where
  dim : auxDef_14242 A = g
  sg : AuxNs628 Ω
  ker : j.ker ≤ auxDef_12532 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ auxDef_12532 g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    complex_deriv_aux t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ matrixComplexDef_131 Ω a)

structure AuxNs872 (A : AuxNs4790 K) (X : MatrixRingHomComplexStruct2 M e ε (Fin g))
    (π : auxDef_12653 (Fin g) →+ auxDef_4766 A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ auxDef_6338 _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ auxDef_6338 _, π (m • l) = 0
  aux_sym_1139 : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  aux_sym_7594 : ∀ (γ : auxDef_8156 M) (σ : auxDef_8156 K), σ.1 = γ.1 → ∀ a a' : auxDef_12653 (Fin g),
    σ • π a = π a' → X.Φ γ a = a'
  aux_sym_5420 : ∃ j, AuxNs4145 A X.Ω j ∧ ∀ a, AuxNs5425.ringHomDef_94 A e rfl (π a) = j (aux_sym_10426 a)

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

section
open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K F M M' : intermediateFieldDef_80} {A : AuxNs4790 K} {B : AuxNs4790 F} {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}

abbrev auxDef_3296 (A : SchemeStruct7 K) : AuxNs4790 K := ⟨A.X, A.grp, A.proper, A.integral⟩

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

section
open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K F M M' : intermediateFieldDef_80} {A : AuxNs4790 K} {B : AuxNs4790 F} {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : auxDef_5114 (Fin g) →+ ringHomAlgHomComplexDef_26 A e}
  {j' : auxDef_5114 (Fin g') →+ ringHomAlgHomComplexDef_26 B e} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
    {Y : MatrixRingHomComplexStruct2 M' e ε (Fin g')}
  {π : auxDef_12653 (Fin g) →+ auxDef_4766 A} {π' : auxDef_12653 (Fin g') →+ auxDef_4766 B}

theorem aux_ne_zero_lem_568 (h : AuxNs872 A X π) (a) :
    ∃ n : ℕ, n ≠ 0 ∧ n • π a = 0 := by
  obtain ⟨m, m0, k⟩ := h.ker.2
  obtain ⟨n, n0, l⟩ := aux_ne_zero_lem_182 a
  exact ⟨m * n, mul_ne_zero m0 n0, by rw [← map_nsmul, mul_smul, k _ l]⟩

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

end

section

section
open aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K F M M' : intermediateFieldDef_80} {A : AuxNs4790 K} {B : AuxNs4790 F} {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : auxDef_5114 (Fin g) →+ ringHomAlgHomComplexDef_26 A e}
  {j' : auxDef_5114 (Fin g') →+ ringHomAlgHomComplexDef_26 B e} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
    {Y : MatrixRingHomComplexStruct2 M' e ε (Fin g')}
  {π : auxDef_12653 (Fin g) →+ auxDef_4766 A} {π' : auxDef_12653 (Fin g') →+ auxDef_4766 B}
section
open Limits MonObj

private theorem ring_hom_complex_eq_of_scheme_lem_3 {Z : Scheme.{0}} (y : Spec (.of ℂ) ⟶ Z)
    {R : CommRingCat.{0}} (θ : Spec R ⟶ Z)
    [IsOpenImmersion θ] (h : y (IsLocalRing.closedPoint ℂ) ∈ Set.range θ) :
    ∃ w : R →+* ℂ, y = schemeRingHomDef_28 w ≫ θ := by
  obtain ⟨w, hw⟩ := Spec.map_surjective (IsOpenImmersion.lift θ y (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]))
  exact ⟨w.hom, by
    rw [schemeRingHomDef_28, CommRingCat.ofHom_hom, hw]; exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

private theorem eq_of_ring_hom_lem_240 {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : schemeRingHomDef_28 a = schemeRingHomDef_28 b) :
    a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem of_ring_hom_complex_lem_34 {L : Type} [Field L] (i : L →+* ℂ) : Epi (schemeRingHomDef_28 i) := by
  have : Flat (schemeRingHomDef_28 i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := i.toAlgebra
    exact (inferInstance : Module.Flat L ℂ)
  have : Surjective (schemeRingHomDef_28 i) :=
    ⟨fun x => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

private theorem scheme_eq_of_ring_hom_complex_lem_2 {Z : Scheme.{0}} {L : Type} [Field L]
    (i : L →+* ℂ)
    (y : Spec (.of ℂ) ⟶ Z)
    (h : ∀ σ : RingAut ℂ, (∀ z, σ (i z) = i z) → schemeRingHomDef_28 (σ : ℂ →+* ℂ) ≫ y = y) :
    ∃ y₀ : Spec (.of L) ⟶ Z, schemeRingHomDef_28 i ≫ y₀ = y := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨w, rfl⟩ := ring_hom_complex_eq_of_scheme_lem_3 y θ hy
  have m : ∀ r, w r ∈ i.fieldRange := fun r => by
    simpa using mem_of_ring_hom_subfield_lem 1 i.fieldRange (x := w r) fun σ hσ => by
      have := h σ fun z => hσ _ ⟨z, rfl⟩
      rw [← Category.assoc, cancel_mono, eq_of_ring_hom_lem_136] at this
      exact RingHom.congr_fun (eq_of_ring_hom_lem_240 this) r
  refine ⟨schemeRingHomDef_28 ((i.rangeRestrictFieldEquiv.symm : _ →+* L).comp (w.codRestrict _ m)) ≫ θ,
    ?_⟩
  rw [← Category.assoc, eq_of_ring_hom_lem_136]
  exact congrArg (schemeRingHomDef_28 · ≫ θ) (RingHom.ext fun r =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m r⟩))

private theorem scheme_ring_hom_eq_lem_4 {W : Scheme.{0}} [IsIntegral W]
    (t : W ⟶ Spec (.of auxDef_6726))
    [LocallyOfFiniteType t]
    (e : auxDef_6726 →+* ℂ) : ∃ i : W.functionField →+* ℂ,
      (schemeRingHomDef_28 i ≫ W.fromSpecStalk _) ≫ t = schemeRingHomDef_28 e ∧
        IsDominant (schemeRingHomDef_28 i ≫ W.fromSpecStalk _) ∧
      ∀ ξ : Spec (.of ℂ) ⟶ W, IsDominant ξ →
        ∃ σ : RingAut ℂ, schemeRingHomDef_28 (σ : ℂ →+* ℂ) ≫ schemeRingHomDef_28 i ≫ W.fromSpecStalk _ = ξ := by
  have := aux_lem_8517
  have : Countable W.functionField := by
    obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    have : Nonempty U := ⟨⟨_, x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen W U hU
    have k := t.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top
    have : Countable Γ(Spec (.of auxDef_6726), ⊤) :=
      (Scheme.ΓSpecIso (.of auxDef_6726)).commRingCatIsoToRingEquiv.injective.countable
    let _ := (t.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
    have : Countable (MvPolynomial (Fin n) Γ(Spec (.of auxDef_6726), ⊤)) :=
      Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
    have := hp.countable
    exact Function.Surjective.countable (f := fun q : Γ(W, U) × Γ(W, U) =>
      algebraMap _ W.functionField q.1 / algebraMap _ _ q.2) fun z =>
        let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := Γ(W, U)) z; ⟨(a, b), c⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (W.fromSpecStalk (genericPoint W) ≫ t)
  obtain ⟨L, _, _, e', f, r, h1, h2, h3⟩ := ring_hom_complex_eq_lem e
    ((algebraMap W.functionField (AlgebraicClosure W.functionField)).comp a.hom)
    (Set.countable_range (algebraMap W.functionField (AlgebraicClosure W.functionField)))
  let i₀ : W.functionField →+* L := (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* L).comp
    ((algebraMap _ _).codRestrict _ fun z => h3 ⟨z, rfl⟩)
  have aux_sym_7635 : ∀ z, f (i₀ z) = algebraMap _ _ z := fun z =>
    congrArg Subtype.val (f.rangeRestrictFieldEquiv.apply_symm_apply _)
  clear_value i₀
  refine ⟨r.comp i₀, ?_, ⟨?_⟩, fun ξ hξ => ?_⟩
  · have : (r.comp i₀).comp a.hom = e := h2 ▸ RingHom.ext fun z =>
      congrArg r (f.injective ((aux_sym_7635 _).trans (RingHom.congr_fun h1 z).symm))
    rw [Category.assoc, ← ha, ← this]
    exact eq_of_ring_hom_lem_136 (r.comp i₀) a.hom
  · refine Dense.mono (s₁ := {genericPoint W}) ?_ (dense_iff_closure_eq.2 (genericPoint_closure W))
    rintro _ rfl
    refine ⟨IsLocalRing.closedPoint ℂ, ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ (Subsingleton.elim
      (α := PrimeSpectrum W.functionField) _ _)).trans Scheme.fromSpecStalk_closedPoint)
  · have q : ξ (IsLocalRing.closedPoint ℂ) = genericPoint W := IsGenericPoint.eq
      ((hξ.denseRange.mono (by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
        rfl)).closure_eq) (genericPoint_spec W)
    obtain ⟨b, hb⟩ : ∃ b : W.presheaf.stalk (genericPoint W) ⟶ .of ℂ,
        Spec.map b ≫ W.fromSpecStalk _ = ξ :=
      q ▸ ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ⟩
    obtain ⟨σ, hσ⟩ := ring_hom_complex_eq_lem_10 (L := W.functionField) (r.comp i₀) b.hom
    refine ⟨σ, ?_⟩
    rw [← Category.assoc, eq_of_ring_hom_lem_136, ← hb]
    exact congrArg (schemeRingHomDef_28 · ≫ _) (RingHom.ext (g := b.hom) hσ)

private theorem eq_of_scheme_lem_34 {W Z S T : Scheme.{0}} [AlgebraicGeometry.IsReduced W]
    (C : W.OpenCover)
    (ρ : ∀ i, C.X i ⟶ Z) {p : Z ⟶ S} [AlgebraicGeometry.IsSeparated p] {q : W ⟶ S}
    (w : ∀ i, ρ i ≫ p = C.f i ≫ q) {ξ : T ⟶ W} [IsDominant ξ] {y : T ⟶ Z} (ζ : ∀ i, T ⟶ C.X i)
    (aux_sym_7014 : ∀ i, ζ i ≫ C.f i = ξ) (aux_sym_619 : ∀ i, ζ i ≫ ρ i = y) :
    ∃ G : W ⟶ Z, G ≫ p = q ∧ ∀ i, C.f i ≫ G = ρ i := by
  have aux_sym_8265 := C.ι_glueMorphisms ρ fun P P' => by
    have := isReduced_of_isOpenImmersion (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    have e := (aux_sym_7014 P).trans (aux_sym_7014 P').symm
    have : IsDominant (pullback.lift _ _ e ≫ pullback.fst (C.f P) (C.f P') ≫ C.f P) := by
      rwa [pullback.lift_fst_assoc, aux_sym_7014]
    have := IsDominant.of_comp_of_isOpenImmersion (pullback.lift _ _ e)
      (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    refine ext_of_isDominant_of_isSeparated p ?_ (pullback.lift _ _ e) ?_
    · rw [Category.assoc, Category.assoc, w, w, pullback.condition_assoc]
    · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, aux_sym_619, aux_sym_619]
  exact ⟨_, C.hom_ext _ _ fun P => by rw [reassoc_of% aux_sym_8265 P, w], aux_sym_8265⟩

def schemeAlgHomDef_2 {T : Scheme.{0}} (t : T ⟶ Spec (.of auxDef_6726)) (P : auxDef_4766 A) :
    Over.mk (t ≫ schemeRingHomDef_28 (algebraMap K auxDef_6726)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ schemeRingHomDef_17 (algebraMap K auxDef_6726)) ≫ P.aux_sym_4280

private theorem eq_of_scheme_ring_hom_lem_5 {T : Scheme.{0}} {t : T ⟶ Spec (.of auxDef_6726)} {R : Type}
    [CommRing R] {c : auxDef_6726 →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = schemeRingHomDef_28 c) {a}
      (ha : c.comp (algebraMap K auxDef_6726) = a)
    (x : Over.mk (t ≫ schemeRingHomDef_28 (algebraMap K auxDef_6726)) ⟶ A.X) {Q : AuxNs5425 A a}
      (h : s ≫ x.left = Q.schemeRingHomDef)
    (P : auxDef_4766 A) :
      s ≫ (x * schemeAlgHomDef_2 t P).left = (Q + AuxNs5425.ringHomDef_94 A c ha P).schemeRingHomDef := by
  have := MonObj.comp_mul (schemeRingHomAlgHomDef_3 t ha s hs) x (schemeAlgHomDef_2 t P)
  rw [show schemeRingHomAlgHomDef_3 t ha s hs ≫ x = Q.aux_sym_4280 from Over.OverMorphism.ext h,
    show schemeRingHomAlgHomDef_3 t ha s hs ≫ schemeAlgHomDef_2 t P = (AuxNs5425.ringHomDef_94 A c ha P).aux_sym_4280
      from Over.OverMorphism.ext
      ((Category.assoc s t P.schemeRingHomDef).symm.trans (congrArg (· ≫ P.schemeRingHomDef) hs))] at this
  exact congrArg CommaMorphism.left this

private theorem ring_hom_eq_lem_27 (P : auxDef_4766 A) :
    AuxNs5425.ringHomDef_94 A (RingHom.id auxDef_6726) (ring_hom_alg_hom_eq_lem_5 K) P = P :=
  AuxNs5425.ext ((congrArg (· ≫ P.schemeRingHomDef) (ring_hom_eq_lem_86 auxDef_6726)).trans
    (Category.id_comp _))

def auxDef_12 (P : auxDef_4766 A) : schemeAlgHomDef_10 A ⟶ schemeAlgHomDef_10 A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * schemeAlgHomDef_2
    (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem aux_eq_lem_4602 (P : auxDef_4766 A) :
    auxDef_12 P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem eq_of_ring_hom_alg_hom_lem_22 {R : Type} [CommRing R] {c : auxDef_6726 →+* R} {a}
    (ha : c.comp (algebraMap K auxDef_6726) = a) (Q : AuxNs5425 A a) (P : auxDef_4766 A) :
    aux_sym_8918 c ha Q ≫ auxDef_12 P = aux_sym_8918 c ha (Q + AuxNs5425.ringHomDef_94 A c ha P) :=
      pullback.hom_ext
  (by rw [Category.assoc, auxDef_12, pullback.lift_fst, eq_of_ring_hom_alg_hom_lem_10]
      exact eq_of_scheme_ring_hom_lem_5 (eq_of_ring_hom_alg_hom_lem_18 _ _ _) ha _ (eq_of_ring_hom_alg_hom_lem_10 _ _ _) P)
  (by rw [Category.assoc, aux_eq_lem_4602, eq_of_ring_hom_alg_hom_lem_18, eq_of_ring_hom_alg_hom_lem_18])

private theorem aux_eq_lem_3132 {P Q : auxDef_4766 A} (h : P + Q = 0) :
    auxDef_12 P ≫ auxDef_12 Q = 𝟙 _ := pullback.hom_ext
  (eq_of_ring_hom_lem_159 (by
    simp only [Category.assoc, pullback.condition, aux_eq_lem_4602_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, eq_of_ring_hom_alg_hom_lem_22_assoc, eq_of_ring_hom_alg_hom_lem_22_assoc, add_assoc,
        ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, aux_eq_lem_4602, aux_eq_lem_4602, Category.id_comp])

instance (P : auxDef_4766 A) : IsIso (auxDef_12 P) :=
  ⟨auxDef_12 (-P), aux_eq_lem_3132 (add_neg_cancel P),
    aux_eq_lem_3132 (neg_add_cancel P)⟩

private theorem eq_of_scheme_ring_hom_lem_8 {R : Type} [CommRing R] {c : auxDef_6726 →+* R} {a}
    (ha : c.comp (algebraMap K auxDef_6726) = a)
    {s : Spec (.of R) ⟶ schemeAlgHomDef_10 A} (hs : s ≫ pullback.snd _ _ = schemeRingHomDef_28 c) :
      ∃ Q, s = aux_sym_8918 c ha Q :=
  ⟨schemeDef_201 (s ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hs, eq_of_ring_hom_lem_136, ha]),
    pullback.hom_ext (by rw [eq_of_ring_hom_alg_hom_lem_10]; rfl) (by rw [eq_of_ring_hom_alg_hom_lem_18, hs])⟩

theorem eq_of_complex_lem_209 (f : ringHomAlgHomComplexDef_26 A e →+ ringHomAlgHomComplexDef_26 B e)
    (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z) Q,
    f (ringHomComplexDef_41 A (fun z _ => k z) Q) = ringHomComplexDef_41 B (fun z _ => k z) (f Q)) :
    ∃ φ : auxDef_4766 A →+ auxDef_4766 B, AuxNs3622 φ ∧ ∀ P,
      AuxNs5425.ringHomDef_94 B e rfl (φ P) = f (AuxNs5425.ringHomDef_94 A e rfl P) := by
  have := of_ring_hom_complex_lem_34 e
  choose φ hφ using fun P : auxDef_4766 A => show ∃ R,
    AuxNs5425.ringHomDef_94 B e rfl R = f (AuxNs5425.ringHomDef_94 A e rfl P) by
    obtain ⟨y, hy⟩ :=
      scheme_eq_of_ring_hom_complex_lem_2 e (f (AuxNs5425.ringHomDef_94 A e rfl P)).schemeRingHomDef fun σ
      k => congrArg AuxNs5425.schemeRingHomDef
      ((h σ k _).symm.trans (congrArg f (eq_of_ring_hom_lem_211 (RingHom.ext k) _ _ rfl P)))
    exact ⟨schemeDef_201 y (by
      rw [← cancel_epi (schemeRingHomDef_28 e), reassoc_of% hy, eq_of_ring_hom_lem_15,
        eq_of_ring_hom_lem_136]),
      AuxNs5425.ext hy⟩
  let φ' := AddMonoidHom.mk' φ fun P Q => injective_of_ring_hom_lem_10 B e rfl (by
    simp only [hφ, map_add])
  refine ⟨φ', ?_, hφ⟩
  obtain ⟨i, aux_sym_7635, aux_sym_4725, aux_sym_5959⟩ := scheme_ring_hom_eq_lem_4 (pullback.snd _ _ : schemeAlgHomDef_10 A ⟶ _) e
  obtain ⟨Q, hQ⟩ := eq_of_scheme_ring_hom_lem_8 rfl aux_sym_7635
  have mv : ∀ (σ : RingAut ℂ) R,
    schemeRingHomDef_28 (σ : ℂ →+* ℂ) ≫ aux_sym_8918 e rfl Q = aux_sym_8918 e rfl R →
      schemeRingHomDef_28 (σ : ℂ →+* ℂ) ≫ (f Q).schemeRingHomDef = (f R).schemeRingHomDef := fun σ R c => by
    have k := congrArg (· ≫ pullback.snd _ _) c
    have k' := congrArg (· ≫ pullback.fst _ _) c
    simp only [Category.assoc, eq_of_ring_hom_alg_hom_lem_18, eq_of_ring_hom_alg_hom_lem_10, eq_of_ring_hom_lem_136] at k k'
    exact congrArg AuxNs5425.schemeRingHomDef
      ((h σ (RingHom.congr_fun (eq_of_ring_hom_lem_240 k)) Q).symm.trans
      (congrArg f (AuxNs5425.ext k')))
  obtain ⟨y, hy⟩ := scheme_eq_of_ring_hom_complex_lem_2 i (f Q).schemeRingHomDef fun σ k => mv σ Q (by
    rw [← hQ, ← Category.assoc, eq_of_ring_hom_lem_136, RingHom.ext (f := RingHom.comp _ i) k])
  have := of_ring_hom_complex_lem_34 i
  obtain ⟨U, hU, ρ, r1, r2⟩ := spread_out_of_isGermInjective'
    ((pullback.snd _ _ : schemeAlgHomDef_10 A ⟶ _) ≫ schemeRingHomDef_28 (algebraMap F auxDef_6726)) B.X.hom
      (x := genericPoint _) y
    ((cancel_epi (schemeRingHomDef_28 i)).1 ((Category.assoc _ _ _).symm.trans (by
      rw [hy, eq_of_ring_hom_lem_15, ← eq_of_ring_hom_lem_136, ← aux_sym_7635, Category.assoc,
        Category.assoc])))
  obtain ⟨ξ, n1, aux_sym_6544⟩ : ∃ ξ : Spec (.of ℂ) ⟶ U, ξ ≫ U.ι = aux_sym_8918 e rfl Q ∧
    ξ ≫ ρ = (f Q).schemeRingHomDef :=
    ⟨schemeRingHomDef_28 i ≫ U.fromSpecStalkOfMem _ hU, by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hQ, by
      rw [Category.assoc, ← r1]; exact hy⟩
  rw [hQ] at aux_sym_4725 aux_sym_5959
  let t := U.ι ≫ (pullback.snd _ _ : schemeAlgHomDef_10 A ⟶ _)
  let r : Over.mk (t ≫ schemeRingHomDef_28 (algebraMap F auxDef_6726)) ⟶ B.X :=
    Over.homMk ρ (r2.trans (Category.assoc _ _ _).symm)
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace t
  have : JacobsonSpace (schemeAlgHomDef_10 A) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd _ _ : schemeAlgHomDef_10 A ⟶ _)
  obtain ⟨x₀, -, c₀⟩ := nonempty_inter_closedPoints (X := U) (Z := Set.univ) ⟨⟨_, hU⟩, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨s, hs⟩ : ∃ s, s ≫ t = schemeRingHomDef_28 (RingHom.id auxDef_6726) :=
    ⟨_, (pointOfClosedPoint_comp t x₀ c₀).trans (ring_hom_eq_lem_86 auxDef_6726).symm⟩
  obtain ⟨P₀, h₀⟩ :=
    eq_of_scheme_ring_hom_lem_8 (ring_hom_alg_hom_eq_lem_5 K) ((Category.assoc _ _ _).trans hs)
  have st : ∀ P, s ≫ U.ι ≫ auxDef_12 (P - P₀) = aux_sym_8918 _ (ring_hom_alg_hom_eq_lem_5 K) P :=
    fun P => by
    rw [reassoc_of% h₀, eq_of_ring_hom_alg_hom_lem_22, ring_hom_eq_lem_27, add_sub_cancel]
  let R₀ : auxDef_4766 B := auxDef_2455 (schemeRingHomAlgHomDef_3 t (ring_hom_alg_hom_eq_lem_5 F) s hs ≫ r)
  let C : (schemeAlgHomDef_10 A).OpenCover := Scheme.Cover.mkOfCovers (auxDef_4766 A) (fun _ => U)
    (fun P => U.ι ≫ auxDef_12 (P - P₀)) (fun x => by
      by_contra c
      obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := nonempty_inter_closedPoints
        (Z := (⋃ P, Set.range (U.ι ≫ auxDef_12 (P - P₀)))ᶜ) ⟨x, by simpa using c⟩
        (isOpen_iUnion fun P => IsOpenImmersion.isOpen_range _).isClosed_compl.isLocallyClosed
      obtain ⟨P, hP⟩ := eq_of_scheme_ring_hom_lem_8 (ring_hom_alg_hom_eq_lem_5 K)
        ((pointOfClosedPoint_comp (pullback.snd _ _ : schemeAlgHomDef_10 A ⟶ _) z aux_sym_619).trans
          (ring_hom_eq_lem_86 auxDef_6726).symm)
      refine aux_sym_7014 (Set.mem_iUnion.2 ⟨P, s (IsLocalRing.closedPoint auxDef_6726), ?_⟩)
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [st, ← hP]
      exact pointOfClosedPoint_apply ..) fun _ => inferInstance
  choose ζ aux_sym_7014 aux_sym_619 using fun P : auxDef_4766 A => show ∃ ζ : Spec (.of ℂ) ⟶ U,
      ζ ≫ U.ι ≫ auxDef_12 (P - P₀) = aux_sym_8918 e rfl Q ∧ ζ ≫ (r * schemeAlgHomDef_2 t (φ P - R₀)).left =
        (f Q + f (AuxNs5425.ringHomDef_94 A e rfl P₀) - AuxNs5425.ringHomDef_94 B e rfl R₀).schemeRingHomDef by
    obtain ⟨σ, hσ⟩ := aux_sym_5959 (aux_sym_8918 e rfl Q ≫ auxDef_12 (P₀ - P)) inferInstance
    refine ⟨schemeRingHomDef_28 (σ : ℂ →+* ℂ) ≫ ξ, by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, aux_eq_lem_3132 (by
        abel), Category.comp_id], ?_⟩
    rw [eq_of_ring_hom_alg_hom_lem_22] at hσ
    refine (eq_of_scheme_ring_hom_lem_5 (c := e) (by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, eq_of_ring_hom_alg_hom_lem_18]) rfl r
      ((Category.assoc _ _ _).trans ((congrArg _ aux_sym_6544).trans (mv σ _ hσ))) _).trans (congrArg _ ?_)
    simp only [map_add, map_sub, hφ]
    abel
  obtain ⟨G, g1, g2⟩ :=
    eq_of_scheme_lem_34 C (fun P => (r * schemeAlgHomDef_2 t (φ P - R₀)).left) (p := B.X.hom)
    (q := pullback.snd _ _ ≫ schemeRingHomDef_28 (algebraMap F auxDef_6726)) (fun P => (Over.w _).trans (by
      change (U.ι ≫ _) ≫ _ = (U.ι ≫ auxDef_12 _) ≫ _
      rw [Category.assoc, Category.assoc, aux_eq_lem_4602_assoc])) ζ aux_sym_7014 aux_sym_619
  refine ⟨G, g1, fun P q aux_sym_1323 aux_sym_1492 => ?_⟩
  obtain rfl : q = s ≫ U.ι ≫ auxDef_12 (P - P₀) := (pullback.hom_ext (by rw [aux_sym_1323, eq_of_ring_hom_alg_hom_lem_10])
    (by rw [aux_sym_1492, eq_of_ring_hom_alg_hom_lem_18, ring_hom_eq_lem_86])).trans (st P).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (g2 P))).symm
  refine Eq.trans ?_ (eq_of_scheme_ring_hom_lem_5 hs (ring_hom_alg_hom_eq_lem_5 F) r
    (Q := R₀) rfl _).symm
  rw [ring_hom_eq_lem_27, add_sub_cancel]
  rfl

end

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

section
open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K F M M' : intermediateFieldDef_80} {A : AuxNs4790 K} {B : AuxNs4790 F} {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : auxDef_5114 (Fin g) →+ ringHomAlgHomComplexDef_26 A e}
  {j' : auxDef_5114 (Fin g') →+ ringHomAlgHomComplexDef_26 B e} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
    {Y : MatrixRingHomComplexStruct2 M' e ε (Fin g')}
  {π : auxDef_12653 (Fin g) →+ auxDef_4766 A} {π' : auxDef_12653 (Fin g') →+ auxDef_4766 B}

theorem aux_eq_zero_lem_82 {φ : auxDef_4766 A →+ auxDef_4766 B}
    (k : AuxNs3622 φ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = 0) : φ = 0 := by
  have : Algebra.IsAlgebraic ℚ auxDef_6726 := AlgebraicClosure.isAlgebraic ℚ
  let e : auxDef_6726 →+* ℂ := (IsAlgClosed.lift : auxDef_6726 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a⟩ := aux_lem_20305 K A
  obtain ⟨b⟩ := aux_lem_20305 F B
  obtain ⟨u, hu⟩ := a.exp (e.comp (algebraMap K auxDef_6726))
  obtain ⟨v, aux_sym_6589⟩ := b.exp (e.comp (algebraMap F auxDef_6726))
  obtain ⟨J, aux_sym_5952⟩ := matrix_ring_hom_eq_lem k a b
  replace aux_sym_5952 := aux_sym_5952 e _ _ rfl rfl u v hu aux_sym_6589
  have d := (aux_lem_32552 _ _ _ _ _ _ aux_sym_6589).1
  have l := eq_zero_of_submodule_linear_map_lem (aux_lem_32552 _ _ _ _ _ _ hu).2 (u' := v)
    (inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 d 0 v.ker.zero_mem))
    (L := (J.map e).mulVecLin) fun x q => by
      obtain ⟨m, m₀, q⟩ := q.exists_nsmul_eq_zero
      obtain ⟨P, hP⟩ :=
        eq_of_ring_hom_alg_hom_lem_34
        (aux_lem_12413 aux_lem_20477) rfl m₀.ne' q
      rw [mulVecLin_apply, ← aux_sym_5952, ← hP, eq_of_ring_hom_alg_hom_lem_40, z P, map_zero]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀, injective_of_ring_hom_lem_10 A e rfl ?_⟩
      rw [map_nsmul, hP, q, map_zero]
  refine AddMonoidHom.ext fun P => injective_of_ring_hom_lem_10 B e rfl ?_
  obtain ⟨x, hx⟩ := hu.surj (AuxNs5425.ringHomDef_94 A e rfl P)
  rw [← eq_of_ring_hom_alg_hom_lem_40 k rfl rfl, ← hx, aux_sym_5952, ← mulVecLin_apply, l]
  simp

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

end
