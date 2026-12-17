import Proofs.Scheme.SchemeRingHomEq
import Proofs.NumberField.NumberFieldCard
import Proofs.IntermediateField.IntermediateFieldNumberFieldRingHomEq

namespace AuxNs372

open CategoryTheory AlgebraicGeometry NumberField AuxNs1944
namespace aux_sym_856

section Algebra
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

theorem alg_hom_lem_28 {S : Subalgebra k Ω} (h : S.FG) : Nonempty (S →ₐ[k] k) := by
  have := (Subalgebra.fg_iff_finiteType S).1 h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

theorem alg_hom_ne_zero_of_subalgebra_lem_3 {S : Subalgebra k Ω} (h : S.FG) {x : S} (hx : x ≠ 0) :
    ∃ s : S →ₐ[k] k, s x ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := h
  have le : S ≤ Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω) :=
    hT ▸ Algebra.adjoin_mono (by simp)
  obtain ⟨s⟩ := alg_hom_lem_28 (S := Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω)) ⟨_, rfl⟩
  refine ⟨s.comp (Subalgebra.inclusion le), fun e => one_ne_zero (α := k) ?_⟩
  have aux_sym_5336 : Subalgebra.inclusion le x * ⟨(x : Ω)⁻¹, Algebra.subset_adjoin (by simp)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ fun z => hx (Subtype.ext z))
  rw [← map_one s, ← aux_sym_5336, map_mul]
  exact mul_eq_zero_of_left e _

theorem aux_lem_25495 {S : Subalgebra k Ω} (h : S.FG) {x : S}
    (hf : (Set.range fun s : S →ₐ[k] k => s x).Finite) : ∃ c, algebraMap k S c = x := by
  have z : ∏ c ∈ hf.toFinset, (x - algebraMap k S c) = 0 := by
    by_contra z
    obtain ⟨s, hs⟩ := alg_hom_ne_zero_of_subalgebra_lem_3 h z
    apply hs
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 ⟨s, rfl⟩) (by simp)
  obtain ⟨c, -, e⟩ := Finset.prod_eq_zero_iff.1 z
  exact ⟨c, (sub_eq_zero.1 e).symm⟩

end Algebra

variable {K : AuxStruct297} {X : AuxNs4256 K}

theorem aux_eq_lem_195 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {i : K →+* R} {j : K →+* S}
    {l : K →+* T} (φ : R →+* S) (ψ : S →+* T) (h : φ.comp i = j) (h' : ψ.comp j = l)
    {χ : R →+* T} (e : ψ.comp φ = χ) (h'' : χ.comp i = l) (P : aux_sym_3628 X i) :
    aux_sym_3628.map X ψ h' (aux_sym_3628.map X φ h P) = aux_sym_3628.map X χ h'' P := by
  apply aux_sym_3628.ext
  rw [eq_of_ring_hom_lem_208, eq_of_ring_hom_lem_208, eq_of_ring_hom_lem_208, ← Category.assoc, AuxNs335.aux_eq_lem_7905, e]

theorem aux_eq_lem_220 {R : Type} [CommRing R] {i : K →+* R} (h) (P : aux_sym_3628 X i) :
    aux_sym_3628.map X (RingHom.id R) h P = P := by
  apply aux_sym_3628.ext
  rw [eq_of_ring_hom_lem_208]
  simp [schemeRingHomDef_27]

theorem aux_lem_462 {R S : Type} [CommRing R] [IsDomain R] [CommRing S] {i : K →+* R} {j : K →+* S}
    {φ : R →+* S} (hφ : Function.Injective φ) (h : φ.comp i = j) :
    Function.Injective (aux_sym_3628.map X φ h) := by
  intro P Q e
  have : IsDominant (schemeRingHomDef_27 φ) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le)⟩
  exact aux_sym_3628.ext (ext_of_isDominant_of_isSeparated X.X.hom
    ((AuxNs335.eq_of_ring_hom_lem_393 P).trans (AuxNs335.eq_of_ring_hom_lem_393 Q).symm) (schemeRingHomDef_27 φ) (congrArg aux_sym_3628.aux_decl_92 e))

variable {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω]

noncomputable abbrev aux_decl_166 (K : AuxStruct297) (R : Type) [CommRing R] [Algebra aux_sym_4014 R] : K →+* R :=
  (algebraMap aux_sym_4014 R).comp (algebraMap K aux_sym_4014)

theorem ring_hom_eq_of_alg_hom_lem_7 {R S : Type} [CommRing R] [CommRing S] [Algebra aux_sym_4014 R] [Algebra aux_sym_4014 S]
    (s : R →ₐ[aux_sym_4014] S) : (s : R →+* S).comp (aux_decl_166 K R) = aux_decl_166 K S :=
  RingHom.ext fun _ => s.commutes _

theorem aux_sym_10485 (Q : aux_sym_3628 X (aux_decl_166 K Ω)) : ∃ (S : Subalgebra aux_sym_4014 Ω) (_ : S.FG) (Q' : aux_sym_3628 X (aux_decl_166 K S)),
    aux_sym_3628.map X (S.val : S →+* Ω) (ring_hom_eq_of_alg_hom_lem_7 _) Q' = Q ∧
    ((Set.range fun s : S →ₐ[aux_sym_4014] aux_sym_4014 => aux_sym_3628.map X (s : S →+* aux_sym_4014) (ring_hom_eq_of_alg_hom_lem_7 s) Q').Finite →
      ∃ P : AuxStruct92 X, aux_sym_3628.map X (algebraMap aux_sym_4014 Ω) rfl P = Q) := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (Q.aux_decl_92 x))
  have hr : Set.range Q.aux_decl_92 ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j Q.aux_decl_92 hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ X.X.hom)
  have e : Spec.map a ≫ j = Q.aux_decl_92 := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (aux_decl_166 K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact AuxNs335.eq_of_ring_hom_lem_393 Q
  have hab' : ∀ y : K, a (b y) = algebraMap aux_sym_4014 Ω y := fun y =>
    congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) hab
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  let S := Algebra.adjoin aux_sym_4014 (↑(T.image a) : Set Ω)
  have mem : ∀ z, a.hom z ∈ S := fun z => by
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)
    | algebraMap y => exact (hab' y).symm ▸ S.algebraMap_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have pt : ∀ {R' : Type} [CommRing R'] {i : K →+* R'} (c : R →+* R'), c.comp b.hom = i →
      ∃ P : aux_sym_3628 X i, P.aux_decl_92 = schemeRingHomDef_27 c ≫ j := by
    intro R' _ i c hc
    refine ⟨Additive.ofMul (Over.homMk (schemeRingHomDef_27 c ≫ j) ?_), rfl⟩
    change (schemeRingHomDef_27 c ≫ j) ≫ X.X.hom = schemeRingHomDef_27 i
    rw [Category.assoc, ← hb, ← hc, ← AuxNs335.aux_eq_lem_7905]
    rfl
  obtain ⟨Q', hQ'⟩ := pt (i := aux_decl_166 K S) (a.hom.codRestrict S mem)
    (RingHom.ext fun y => Subtype.ext (hab' y))
  refine ⟨S, ⟨_, rfl⟩, Q', aux_sym_3628.ext ?_, fun hf => ?_⟩
  · rw [eq_of_ring_hom_lem_208, hQ', ← Category.assoc, AuxNs335.aux_eq_lem_7905, ← e]
    rfl
  · have mor : ∀ s : S →ₐ[aux_sym_4014] aux_sym_4014, (aux_sym_3628.map X (s : S →+* aux_sym_4014) (ring_hom_eq_of_alg_hom_lem_7 s) Q').aux_decl_92 =
        schemeRingHomDef_27 ((s : S →+* aux_sym_4014).comp (a.hom.codRestrict S mem)) ≫ j := fun s => by
      rw [eq_of_ring_hom_lem_208, hQ', ← Category.assoc, AuxNs335.aux_eq_lem_7905]
    have k : ∀ z, ∃ c, algebraMap aux_sym_4014 S c = ⟨a.hom z, mem z⟩ := fun z => by
      refine aux_lem_25495 ⟨_, rfl⟩ ?_
      obtain ⟨u, hu⟩ := (Function.factorsThrough_iff
        (f := fun s : S →ₐ[aux_sym_4014] aux_sym_4014 => aux_sym_3628.map X (s : S →+* aux_sym_4014) (ring_hom_eq_of_alg_hom_lem_7 s) Q')
        fun s : S →ₐ[aux_sym_4014] aux_sym_4014 => s ⟨a.hom z, mem z⟩).1 fun s s' h => by
          have h' := congrArg aux_sym_3628.aux_decl_92 h
          rw [mor, mor, cancel_mono] at h'
          exact congrArg (fun f : R ⟶ .of aux_sym_4014 => f z) (Spec.map_injective h')
      rw [hu, Set.range_comp]
      exact hf.image u
    obtain ⟨s⟩ := alg_hom_lem_28 (S := S) ⟨_, rfl⟩
    refine ⟨aux_sym_3628.map X (s : S →+* aux_sym_4014) (ring_hom_eq_of_alg_hom_lem_7 s) Q', aux_sym_3628.ext ?_⟩
    rw [eq_of_ring_hom_lem_208]
    refine (congrArg _ (mor s)).trans ?_
    rw [← Category.assoc, AuxNs335.aux_eq_lem_7905, ← e]
    congr 2
    ext z
    obtain ⟨c, hc⟩ := k z
    change algebraMap aux_sym_4014 Ω (s ⟨a.hom z, mem z⟩) = a.hom z
    rw [← hc, s.commutes]
    exact congrArg Subtype.val hc

theorem aux_sym_188 {n : ℕ} {P : AuxStruct92 X} {Q : aux_sym_3628 X (aux_decl_166 K Ω)}
    (h : n • Q = aux_sym_3628.map X (algebraMap aux_sym_4014 Ω) rfl P) : ∃ Q₀ : AuxStruct92 X, n • Q₀ = P := by
  obtain ⟨S, hS, Q', e, -⟩ := aux_sym_10485 Q
  obtain ⟨s⟩ := alg_hom_lem_28 hS
  have k : n • Q' = aux_sym_3628.map X (algebraMap aux_sym_4014 S) rfl P := by
    apply aux_lem_462 (φ := (S.val : S →+* Ω)) Subtype.val_injective (ring_hom_eq_of_alg_hom_lem_7 _)
    rw [map_nsmul, e, h, aux_eq_lem_195 _ _ _ _ (χ := algebraMap aux_sym_4014 Ω) rfl]
  refine ⟨aux_sym_3628.map X (s : S →+* aux_sym_4014) (ring_hom_eq_of_alg_hom_lem_7 s) Q', ?_⟩
  have := congrArg (aux_sym_3628.map X (s : S →+* aux_sym_4014) (ring_hom_eq_of_alg_hom_lem_7 s)) k
  rw [map_nsmul] at this
  exact this.trans ((aux_eq_lem_195 _ (s : S →+* aux_sym_4014) _ _ (χ := RingHom.id aux_sym_4014) (RingHom.ext s.commutes)
    rfl P).trans (aux_eq_lem_220 _ P))

theorem aux_sym_2534 {n : ℕ} (hf : Finite (nsmulAddMonoidHom (α := AuxStruct92 X) n).ker) :
    Nat.card (nsmulAddMonoidHom (α := AuxStruct92 X) n).ker =
      Nat.card (nsmulAddMonoidHom (α := aux_sym_3628 X (aux_decl_166 K Ω)) n).ker := by
  refine Nat.card_eq_of_bijective (fun P => ⟨aux_sym_3628.map X (algebraMap aux_sym_4014 Ω) rfl P.1, ?_⟩)
    ⟨fun P Q e => Subtype.ext (injective_of_ring_hom_lem_3 X _ rfl (congrArg Subtype.val e)), fun Q => ?_⟩
  · show n • aux_sym_3628.map X (algebraMap aux_sym_4014 Ω) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]
  · obtain ⟨S, hS, Q', e, h⟩ := aux_sym_10485 Q.1
    have k : n • Q' = 0 := by
      apply aux_lem_462 (φ := (S.val : S →+* Ω)) Subtype.val_injective (ring_hom_eq_of_alg_hom_lem_7 _)
      rw [map_nsmul, e, map_zero]
      exact Q.2
    obtain ⟨P, hP⟩ := h ((Set.toFinite ((nsmulAddMonoidHom (α := AuxStruct92 X) n).ker : Set (AuxStruct92 X))).subset
      (by
        rintro _ ⟨s, rfl⟩
        exact (map_nsmul (aux_sym_3628.map X (s : S →+* aux_sym_4014) (ring_hom_eq_of_alg_hom_lem_7 s)) n Q').symm.trans (by rw [k, map_zero])))
    refine ⟨⟨P, injective_of_ring_hom_lem_3 X (algebraMap aux_sym_4014 Ω) rfl ?_⟩, Subtype.ext hP⟩
    show aux_sym_3628.map X _ rfl (n • P) = _
    rw [map_nsmul, hP, map_zero]
    exact Q.2

theorem card_eq_of_submodule_complex_lem_2 {I G : Type} [Fintype I] [AddCommGroup G] {u : (I → ℂ) →+ G}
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

end aux_sym_856

theorem aux_lem_15503 (h₁ : auxDef_11832) (h₂ : submoduleRingHomComplexDef_6) : auxDef_264 := by
  intro K X n hn
  obtain ⟨e⟩ := aux_lem_17536
  let _ := e.toAlgebra
  obtain ⟨c⟩ := h₁ K X
  obtain ⟨u, hu⟩ := c.exp (aux_sym_856.aux_decl_166 K ℂ)
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := h₂ K X c.U c.t _ u hu
  obtain ⟨s, k⟩ := aux_sym_856.card_eq_of_submodule_complex_lem_2 hu.surj aux_sym_5336 aux_sym_5555 hn
  rw [Fintype.card_fin] at k
  have : Finite (nsmulAddMonoidHom (α := aux_sym_3628 X (aux_sym_856.aux_decl_166 K ℂ)) n).ker :=
    Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn)
  refine ⟨fun P => ?_, (aux_sym_856.aux_sym_2534 ?_).trans k⟩
  · obtain ⟨Q, hQ⟩ := s (aux_sym_3628.map X (algebraMap aux_sym_4014 ℂ) rfl P)
    exact aux_sym_856.aux_sym_188 hQ
  · refine Finite.of_injective (β := (nsmulAddMonoidHom (α := aux_sym_3628 X (aux_sym_856.aux_decl_166 K ℂ)) n).ker)
      (fun P => ⟨aux_sym_3628.map X (algebraMap aux_sym_4014 ℂ) rfl P.1, ?_⟩)
      fun P Q e => Subtype.ext (injective_of_ring_hom_lem_3 X _ rfl (congrArg Subtype.val e))
    show n • aux_sym_3628.map X (algebraMap aux_sym_4014 ℂ) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]

theorem aux_lem_16877 (h : auxDef_264) : ringHomCardDef := by
  intro K X Ω _ _ i n hn
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K aux_sym_4014 := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨e, rfl⟩ : ∃ e : aux_sym_4014 →+* Ω, e.comp (algebraMap K aux_sym_4014) = i := by
    let _ := i.toAlgebra
    let e : aux_sym_4014 →ₐ[K] Ω := IsAlgClosed.lift
    exact ⟨e, RingHom.ext e.commutes⟩
  let _ := e.toAlgebra
  have k := (h K X n hn).2
  exact (aux_sym_856.aux_sym_2534 (Ω := Ω) (Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn))).symm.trans k

end AuxNs372
