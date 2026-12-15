import Proofs.SchemesCurves.SchemesCurvesNs34SchemesCurvesEq
import Proofs.CoreArithmetic.SchemesCurvesNs36SurjNeZero
import Proofs.ArtinGalois.SchemesCurvesNs36ArtinGaloisEq

namespace SchemesCurvesNs36

open CategoryTheory AlgebraicGeometry NumberField ArtinGaloisNs790
namespace SchemesCurvesAlgebraNs

section Algebra
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

theorem schemes_curves_eq_lem_494 {S : Subalgebra k Ω} (h : S.FG) : Nonempty (S →ₐ[k] k) := by
  have := (Subalgebra.fg_iff_finiteType S).1 h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

theorem schemes_curves_ne_zero_lem_52 {S : Subalgebra k Ω} (h : S.FG) {x : S} (hx : x ≠ 0) :
    ∃ s : S →ₐ[k] k, s x ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := h
  have le : S ≤ Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω) :=
    hT ▸ Algebra.adjoin_mono (by simp)
  obtain ⟨s⟩ := schemes_curves_eq_lem_494 (S := Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω)) ⟨_, rfl⟩
  refine ⟨s.comp (Subalgebra.inclusion le), fun e => one_ne_zero (α := k) ?_⟩
  have linear_recurrence_eq_lem_486 : Subalgebra.inclusion le x * ⟨(x : Ω)⁻¹, Algebra.subset_adjoin (by simp)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ fun z => hx (Subtype.ext z))
  rw [← map_one s, ← linear_recurrence_eq_lem_486, map_mul]
  exact mul_eq_zero_of_left e _

theorem schemes_curves_exists_lem_242 {S : Subalgebra k Ω} (h : S.FG) {x : S}
    (hf : (Set.range fun s : S →ₐ[k] k => s x).Finite) : ∃ c, algebraMap k S c = x := by
  have z : ∏ c ∈ hf.toFinset, (x - algebraMap k S c) = 0 := by
    by_contra z
    obtain ⟨s, hs⟩ := schemes_curves_ne_zero_lem_52 h z
    apply hs
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 ⟨s, rfl⟩) (by simp)
  obtain ⟨c, -, e⟩ := Finset.prod_eq_zero_iff.1 z
  exact ⟨c, (sub_eq_zero.1 e).symm⟩

end Algebra

variable {K : AlgClosureLoc10} {X : SchemesCurvesNs602 K}

theorem matrix_eq_lem_46 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {i : K →+* R} {j : K →+* S}
    {l : K →+* T} (φ : R →+* S) (ψ : S →+* T) (h : φ.comp i = j) (h' : ψ.comp j = l)
    {χ : R →+* T} (e : ψ.comp φ = χ) (h'' : χ.comp i = l) (P : ArtinGaloisNs1088 X i) :
    ArtinGaloisNs1088.map X ψ h' (ArtinGaloisNs1088.map X φ h P) = ArtinGaloisNs1088.map X χ h'' P := by
  apply ArtinGaloisNs1088.ext
  rw [artin_galois_eq_lem_4408, artin_galois_eq_lem_4408, artin_galois_eq_lem_4408, ← Category.assoc, SchemesCurvesNs34.schemes_curves_eq_lem_1962, e]

theorem mvpoly_poly_iff_lem_8 {R : Type} [CommRing R] {i : K →+* R} (h) (P : ArtinGaloisNs1088 X i) :
    ArtinGaloisNs1088.map X (RingHom.id R) h P = P := by
  apply ArtinGaloisNs1088.ext
  rw [artin_galois_eq_lem_4408]
  simp [specMap]

theorem inj_prop_lem_2 {R S : Type} [CommRing R] [IsDomain R] [CommRing S] {i : K →+* R} {j : K →+* S}
    {φ : R →+* S} (hφ : Function.Injective φ) (h : φ.comp i = j) :
    Function.Injective (ArtinGaloisNs1088.map X φ h) := by
  intro P Q e
  have : IsDominant (specMap φ) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le)⟩
  exact ArtinGaloisNs1088.ext (ext_of_isDominant_of_isSeparated X.X.hom
    ((SchemesCurvesNs34.schemes_curves_eq_lem_3556 P).trans (SchemesCurvesNs34.schemes_curves_eq_lem_3556 Q).symm) (specMap φ) (congrArg ArtinGaloisNs1088.artinGaloisDef_16 e))

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

noncomputable abbrev sum_eq_of_mvpoly_poly_lem (K : AlgClosureLoc10) (R : Type) [CommRing R] [Algebra AlgebraicNumbers R] : K →+* R :=
  (algebraMap AlgebraicNumbers R).comp (algebraMap K AlgebraicNumbers)

theorem schemes_curves_eq_lem_4042 {R S : Type} [CommRing R] [CommRing S] [Algebra AlgebraicNumbers R] [Algebra AlgebraicNumbers S]
    (s : R →ₐ[AlgebraicNumbers] S) : (s : R →+* S).comp (sum_eq_of_mvpoly_poly_lem K R) = sum_eq_of_mvpoly_poly_lem K S :=
  RingHom.ext fun _ => s.commutes _

theorem MatrixLinearNs2798 (Q : ArtinGaloisNs1088 X (sum_eq_of_mvpoly_poly_lem K Ω)) : ∃ (S : Subalgebra AlgebraicNumbers Ω) (_ : S.FG) (Q' : ArtinGaloisNs1088 X (sum_eq_of_mvpoly_poly_lem K S)),
    ArtinGaloisNs1088.map X (S.val : S →+* Ω) (schemes_curves_eq_lem_4042 _) Q' = Q ∧
    ((Set.range fun s : S →ₐ[AlgebraicNumbers] AlgebraicNumbers => ArtinGaloisNs1088.map X (s : S →+* AlgebraicNumbers) (schemes_curves_eq_lem_4042 s) Q').Finite →
      ∃ P : CoreArithmeticNs1034 X, ArtinGaloisNs1088.map X (algebraMap AlgebraicNumbers Ω) rfl P = Q) := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (Q.artinGaloisDef_16 x))
  have hr : Set.range Q.artinGaloisDef_16 ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j Q.artinGaloisDef_16 hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ X.X.hom)
  have e : Spec.map a ≫ j = Q.artinGaloisDef_16 := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (sum_eq_of_mvpoly_poly_lem K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact SchemesCurvesNs34.schemes_curves_eq_lem_3556 Q
  have hab' : ∀ y : K, a (b y) = algebraMap AlgebraicNumbers Ω y := fun y =>
    congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) hab
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  let S := Algebra.adjoin AlgebraicNumbers (↑(T.image a) : Set Ω)
  have mem : ∀ z, a.hom z ∈ S := fun z => by
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)
    | algebraMap y => exact (hab' y).symm ▸ S.algebraMap_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have pt : ∀ {R' : Type} [CommRing R'] {i : K →+* R'} (c : R →+* R'), c.comp b.hom = i →
      ∃ P : ArtinGaloisNs1088 X i, P.artinGaloisDef_16 = specMap c ≫ j := by
    intro R' _ i c hc
    refine ⟨Additive.ofMul (Over.homMk (specMap c ≫ j) ?_), rfl⟩
    change (specMap c ≫ j) ≫ X.X.hom = specMap i
    rw [Category.assoc, ← hb, ← hc, ← SchemesCurvesNs34.schemes_curves_eq_lem_1962]
    rfl
  obtain ⟨Q', hQ'⟩ := pt (i := sum_eq_of_mvpoly_poly_lem K S) (a.hom.codRestrict S mem)
    (RingHom.ext fun y => Subtype.ext (hab' y))
  refine ⟨S, ⟨_, rfl⟩, Q', ArtinGaloisNs1088.ext ?_, fun hf => ?_⟩
  · rw [artin_galois_eq_lem_4408, hQ', ← Category.assoc, SchemesCurvesNs34.schemes_curves_eq_lem_1962, ← e]
    rfl
  · have mor : ∀ s : S →ₐ[AlgebraicNumbers] AlgebraicNumbers, (ArtinGaloisNs1088.map X (s : S →+* AlgebraicNumbers) (schemes_curves_eq_lem_4042 s) Q').artinGaloisDef_16 =
        specMap ((s : S →+* AlgebraicNumbers).comp (a.hom.codRestrict S mem)) ≫ j := fun s => by
      rw [artin_galois_eq_lem_4408, hQ', ← Category.assoc, SchemesCurvesNs34.schemes_curves_eq_lem_1962]
    have k : ∀ z, ∃ c, algebraMap AlgebraicNumbers S c = ⟨a.hom z, mem z⟩ := fun z => by
      refine schemes_curves_exists_lem_242 ⟨_, rfl⟩ ?_
      obtain ⟨u, hu⟩ := (Function.factorsThrough_iff
        (f := fun s : S →ₐ[AlgebraicNumbers] AlgebraicNumbers => ArtinGaloisNs1088.map X (s : S →+* AlgebraicNumbers) (schemes_curves_eq_lem_4042 s) Q')
        fun s : S →ₐ[AlgebraicNumbers] AlgebraicNumbers => s ⟨a.hom z, mem z⟩).1 fun s s' h => by
          have h' := congrArg ArtinGaloisNs1088.artinGaloisDef_16 h
          rw [mor, mor, cancel_mono] at h'
          exact congrArg (fun f : R ⟶ .of AlgebraicNumbers => f z) (Spec.map_injective h')
      rw [hu, Set.range_comp]
      exact hf.image u
    obtain ⟨s⟩ := schemes_curves_eq_lem_494 (S := S) ⟨_, rfl⟩
    refine ⟨ArtinGaloisNs1088.map X (s : S →+* AlgebraicNumbers) (schemes_curves_eq_lem_4042 s) Q', ArtinGaloisNs1088.ext ?_⟩
    rw [artin_galois_eq_lem_4408]
    refine (congrArg _ (mor s)).trans ?_
    rw [← Category.assoc, SchemesCurvesNs34.schemes_curves_eq_lem_1962, ← e]
    congr 2
    ext z
    obtain ⟨c, hc⟩ := k z
    change algebraMap AlgebraicNumbers Ω (s ⟨a.hom z, mem z⟩) = a.hom z
    rw [← hc, s.commutes]
    exact congrArg Subtype.val hc

theorem core_arithmetic_prop_lem_28 {n : ℕ} {P : CoreArithmeticNs1034 X} {Q : ArtinGaloisNs1088 X (sum_eq_of_mvpoly_poly_lem K Ω)}
    (h : n • Q = ArtinGaloisNs1088.map X (algebraMap AlgebraicNumbers Ω) rfl P) : ∃ Q₀ : CoreArithmeticNs1034 X, n • Q₀ = P := by
  obtain ⟨S, hS, Q', e, -⟩ := MatrixLinearNs2798 Q
  obtain ⟨s⟩ := schemes_curves_eq_lem_494 hS
  have k : n • Q' = ArtinGaloisNs1088.map X (algebraMap AlgebraicNumbers S) rfl P := by
    apply inj_prop_lem_2 (φ := (S.val : S →+* Ω)) Subtype.val_injective (schemes_curves_eq_lem_4042 _)
    rw [map_nsmul, e, h, matrix_eq_lem_46 _ _ _ _ (χ := algebraMap AlgebraicNumbers Ω) rfl]
  refine ⟨ArtinGaloisNs1088.map X (s : S →+* AlgebraicNumbers) (schemes_curves_eq_lem_4042 s) Q', ?_⟩
  have := congrArg (ArtinGaloisNs1088.map X (s : S →+* AlgebraicNumbers) (schemes_curves_eq_lem_4042 s)) k
  rw [map_nsmul] at this
  exact this.trans ((matrix_eq_lem_46 _ (s : S →+* AlgebraicNumbers) _ _ (χ := RingHom.id AlgebraicNumbers) (RingHom.ext s.commutes)
    rfl P).trans (mvpoly_poly_iff_lem_8 _ P))

theorem core_arithmetic_eq_lem_5498 {n : ℕ} (hf : Finite (nsmulAddMonoidHom (α := CoreArithmeticNs1034 X) n).ker) :
    Nat.card (nsmulAddMonoidHom (α := CoreArithmeticNs1034 X) n).ker =
      Nat.card (nsmulAddMonoidHom (α := ArtinGaloisNs1088 X (sum_eq_of_mvpoly_poly_lem K Ω)) n).ker := by
  refine Nat.card_eq_of_bijective (fun P => ⟨ArtinGaloisNs1088.map X (algebraMap AlgebraicNumbers Ω) rfl P.1, ?_⟩)
    ⟨fun P Q e => Subtype.ext (inj_prop_lem_106 X _ rfl (congrArg Subtype.val e)), fun Q => ?_⟩
  · show n • ArtinGaloisNs1088.map X (algebraMap AlgebraicNumbers Ω) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]
  · obtain ⟨S, hS, Q', e, h⟩ := MatrixLinearNs2798 Q.1
    have k : n • Q' = 0 := by
      apply inj_prop_lem_2 (φ := (S.val : S →+* Ω)) Subtype.val_injective (schemes_curves_eq_lem_4042 _)
      rw [map_nsmul, e, map_zero]
      exact Q.2
    obtain ⟨P, hP⟩ := h ((Set.toFinite ((nsmulAddMonoidHom (α := CoreArithmeticNs1034 X) n).ker : Set (CoreArithmeticNs1034 X))).subset
      (by
        rintro _ ⟨s, rfl⟩
        exact (map_nsmul (ArtinGaloisNs1088.map X (s : S →+* AlgebraicNumbers) (schemes_curves_eq_lem_4042 s)) n Q').symm.trans (by rw [k, map_zero])))
    refine ⟨⟨P, inj_prop_lem_106 X (algebraMap AlgebraicNumbers Ω) rfl ?_⟩, Subtype.ext hP⟩
    show ArtinGaloisNs1088.map X _ rfl (n • P) = _
    rw [map_nsmul, hP, map_zero]
    exact Q.2

theorem surj_prop_of_submodule_lem {I G : Type} [Fintype I] [AddCommGroup G] {u : (I → ℂ) →+ G}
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

end SchemesCurvesAlgebraNs

theorem schemes_curves_eq_lem_1924 (h₁ : IsSchemesCurvesEqPred340) (h₂ : IsSubmoduleEqPred36) : IsSurjNeZeroPred := by
  intro K X n hn
  obtain ⟨e⟩ := core_arithmetic_exists_lem_738
  let _ := e.toAlgebra
  obtain ⟨c⟩ := h₁ K X
  obtain ⟨u, hu⟩ := c.exp (SchemesCurvesAlgebraNs.sum_eq_of_mvpoly_poly_lem K ℂ)
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := h₂ K X c.U c.t _ u hu
  obtain ⟨s, k⟩ := SchemesCurvesAlgebraNs.surj_prop_of_submodule_lem hu.surj linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 hn
  rw [Fintype.card_fin] at k
  have : Finite (nsmulAddMonoidHom (α := ArtinGaloisNs1088 X (SchemesCurvesAlgebraNs.sum_eq_of_mvpoly_poly_lem K ℂ)) n).ker :=
    Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn)
  refine ⟨fun P => ?_, (SchemesCurvesAlgebraNs.core_arithmetic_eq_lem_5498 ?_).trans k⟩
  · obtain ⟨Q, hQ⟩ := s (ArtinGaloisNs1088.map X (algebraMap AlgebraicNumbers ℂ) rfl P)
    exact SchemesCurvesAlgebraNs.core_arithmetic_prop_lem_28 hQ
  · refine Finite.of_injective (β := (nsmulAddMonoidHom (α := ArtinGaloisNs1088 X (SchemesCurvesAlgebraNs.sum_eq_of_mvpoly_poly_lem K ℂ)) n).ker)
      (fun P => ⟨ArtinGaloisNs1088.map X (algebraMap AlgebraicNumbers ℂ) rfl P.1, ?_⟩)
      fun P Q e => Subtype.ext (inj_prop_lem_106 X _ rfl (congrArg Subtype.val e))
    show n • ArtinGaloisNs1088.map X (algebraMap AlgebraicNumbers ℂ) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]

theorem schemes_curves_eq_lem_2082 (h : IsSurjNeZeroPred) : IsCardNeZeroPred := by
  intro K X Ω _ _ i n hn
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K AlgebraicNumbers := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* Ω, e.comp (algebraMap K AlgebraicNumbers) = i := by
    let _ := i.toAlgebra
    let e : AlgebraicNumbers →ₐ[K] Ω := IsAlgClosed.lift
    exact ⟨e, RingHom.ext e.commutes⟩
  let _ := e.toAlgebra
  have k := (h K X n hn).2
  exact (SchemesCurvesAlgebraNs.core_arithmetic_eq_lem_5498 (Ω := Ω) (Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn))).symm.trans k

end SchemesCurvesNs36
