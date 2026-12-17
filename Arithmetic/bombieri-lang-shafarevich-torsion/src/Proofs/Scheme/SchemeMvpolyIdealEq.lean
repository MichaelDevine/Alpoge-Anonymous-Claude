import Proofs.Scheme.SchemeMvpolyLocalRingDefs
import Proofs.Scheme.SchemeMvpolySubmoduleDefs
import Proofs.General.AuxModule4

namespace AuxNs4304

open SchemeGaloisNs CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

private theorem eq_of_scheme_lem_152 {Y Z : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}} (f : ∀ k, U k ⟶ Y)
    [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x) (g : ∀ k, U k ⟶ Z)
    (H : ∀ k l (R : CommRingCat.{0}) (a : Spec R ⟶ U k) (b : Spec R ⟶ U l), a ≫ f k = b ≫ f l → a ≫ g k = b ≫ g l) :
    ∃ j : Y ⟶ Z, ∀ k, f k ≫ j = g k := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι U f hf
  refine ⟨𝒰.glueMorphisms g fun (k l : ι) => ?_, fun k => 𝒰.ι_glueMorphisms _ _ k⟩
  refine Scheme.Cover.hom_ext (pullback (f k) (f l)).affineOpenCover.openCover _ _ fun t => ?_
  exact (Category.assoc _ _ _).symm.trans ((H k l _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg _ pullback.condition).trans (Category.assoc _ _ _).symm))).trans (Category.assoc _ _ _))

private theorem of_scheme_lem_522 {W Y Z S : Scheme.{0}} {ι : Type} {U V : ι → Scheme.{0}} {j : W ⟶ Y} {p : W ⟶ Z}
    {q : Y ⟶ S} {s : Z ⟶ S} (f : ∀ k, U k ⟶ Y) [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x)
    {a : ∀ k, V k ⟶ U k} {e : ∀ k, V k ⟶ W} (sq : ∀ k, IsPullback (a k) (e k) (f k) j)
    (H : ∀ k, IsPullback (a k) (e k ≫ p) (f k ≫ q) s) : IsPullback j p q s := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Scheme.Cover.mkOfCovers ι U f hf) fun (k : ι) => ?_
  exact (H k).of_iso (sq k).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (sq k).flip.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans ((sq k).flip.isoPullback_hom_fst_assoc _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)

section AuxNs6103
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : AuxNs6103 Y ι)
  (O : ValuationSubring K)

private noncomputable def AuxNs6103.const (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem AuxNs6103.aux_eq_lem_5878 (k : ι) : schemeRingHomDef_27 (c.const k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

private noncomputable def AuxNs6103.aux_sym_42 (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((c.const k).comp O.subtype) (c.ratio k)

private theorem aux_eq_lem_7905 {S T : Type} [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    schemeRingHomDef_27 (a.comp b) = schemeRingHomDef_27 a ≫ schemeRingHomDef_27 b := by
  rw [schemeRingHomDef_27, CommRingCat.ofHom_comp, Spec.map_comp]

private theorem aux_eq_lem_6857 {S : Type} [CommRing S] {a b : R →+* S} (h : schemeRingHomDef_27 a = schemeRingHomDef_27 b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem AuxNs6103.aux_lem_73 {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (schemeRingHomDef_27 a ≫ (c.affine k).fromSpec) ≫ Y.hom = schemeRingHomDef_27 e) : a.comp (c.const k) = e :=
  aux_eq_lem_6857 (by rw [aux_eq_lem_7905, c.aux_eq_lem_5878, ← h, Category.assoc])

private theorem AuxNs6103.aux_sym_105 {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left, c.domain l) →+* R}
    (H : schemeRingHomDef_27 a ≫ (c.affine k).fromSpec = schemeRingHomDef_27 b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (c.const k) = b.comp (c.const l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, aux_sym_10896⟩ := aux_sym_1701.SchemeMvpolyNs6.aux_lem_12156 (c.affine k) a
  obtain ⟨hl, aux_sym_8738⟩ := aux_sym_1701.SchemeMvpolyNs6.aux_lem_12156 (c.affine l) b
  refine ⟨?_, c.aux_lem_73 ?_, fun i => ?_⟩
  · rw [← aux_sym_10896, ← aux_sym_1701.SchemeMvpolyNs6.aux_iff_lem_1376 hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, aux_eq_lem_7905, c.aux_eq_lem_5878, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← aux_sym_10896, ← aux_sym_10896, ← aux_sym_8738]
    exact this.trans (congrArg (fun P => _ * ev P _ _) H)

private theorem AuxNs6103.eq_of_ring_hom_lem_333 {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (c.aux_sym_42 O k p) = eval₂ ((a.comp (c.const k)).comp O.subtype) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem AuxNs6103.aux_lem_32280 {k : ι} {p : MvPolynomial ι O} {n : ℕ} (hp : p.IsHomogeneous n)
    (h : c.aux_sym_42 O k p = 0) (l : ι) : ∃ N, c.ratio l k ^ N * c.aux_sym_42 O l p = 0 := by
  let b := algebraMap Γ(Y.left, c.domain l) (Localization.Away (c.ratio l k))
  obtain ⟨hl, aux_sym_8738⟩ := aux_sym_1701.SchemeMvpolyNs6.aux_lem_12156 (c.affine l) b
  have hk : ⊤ ≤ (schemeRingHomDef_27 b ≫ (c.affine l).fromSpec) ⁻¹ᵁ c.domain k := by
    have := (aux_sym_1701.SchemeMvpolyNs6.aux_iff_lem_1376 hl (c.ratio l k)).2 ((aux_sym_8738 _).symm ▸ IsLocalization.Away.algebraMap_isUnit _)
    rw [← c.inf_eq, Scheme.Hom.preimage_inf] at this
    exact this.trans inf_le_right
  obtain ⟨-, h1, h2⟩ := c.aux_sym_105 (aux_sym_1701.SchemeMvpolyNs6.rep (c.affine k) hk).symm
  have : b (c.aux_sym_42 O l p) = 0 := by
    rw [c.eq_of_ring_hom_lem_333, h1, show (fun i => b (c.ratio l i)) = b (c.ratio l k) • fun i => _ from funext h2,
      aux_sym_1701.eval_eq_of_mvpoly_ring_hom_lem_19 hp, ← c.eq_of_ring_hom_lem_333, h, map_zero, mul_zero]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (c.ratio l k)) _ _).1 this
  exact ⟨N, hN⟩

private noncomputable def AuxNs6103.aux_decl_323 : Ideal (MvPolynomial ι O) :=
  Ideal.span {p | (∃ n, p.IsHomogeneous n) ∧ ∀ k, c.aux_sym_42 O k p = 0}

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem AuxNs6103.aux_mem_lem_11 : ∀ p ∈ c.aux_decl_323 O, ∀ n, homogeneousComponent n p ∈ c.aux_decl_323 O :=
  fun _ => homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ _ fun _ hx => hx.1)

private theorem AuxNs6103.aux_eq_zero_lem_944 (k : ι) : ∀ p ∈ c.aux_decl_323 O, c.aux_sym_42 O k p = 0 := fun _ hp =>
  (Ideal.span_le (I := RingHom.ker (c.aux_sym_42 O k))).2 (fun _ hx => hx.2 k) hp

private theorem AuxNs6103.mvpoly_ne_zero_lem_7 (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ≠ 0 ∧ s * c.const k o = c.aux_sym_42 O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := aux_sym_1701.SchemeMvpolyNs6.aux_lem_12156 (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (c.const k) (c.ratio k) := by
    have := hp _ (c.const k) (Over.homMk (schemeRingHomDef_27 (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [schemeRingHomDef_27, ← c.aux_eq_lem_5878])) hk
    exact (e s).symm.trans (this.trans (congrArg (p.eval₂ _) (funext fun i => e _)))
  subst hs
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, o⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) a
    refine ⟨o, C x, nonZeroDivisors.coe_ne_zero o, ?_⟩
    rw [eval₂_C, ← map_mul, AuxNs6103.aux_sym_42, eval₂Hom_C]
    exact congrArg _ h
  | add p q hp hq =>
    obtain ⟨o, p', ho, hp⟩ := hp
    obtain ⟨o', q', ho', hq⟩ := hq
    refine ⟨o * o', p' * C o' + q' * C o, mul_ne_zero ho ho', ?_⟩
    rw [map_add, map_mul, map_mul, ← hp, ← hq, eval₂_add]
    simp only [AuxNs6103.aux_sym_42, eval₂Hom_C, RingHom.comp_apply, MulMemClass.coe_mul, map_mul,
      ValuationSubring.coe_subtype]
    ring
  | mul_X p i hp =>
    obtain ⟨o, p', ho, hp⟩ := hp
    refine ⟨o, p' * X i, ho, ?_⟩
    rw [map_mul, ← hp, eval₂_mul, eval₂_X, AuxNs6103.aux_sym_42, eval₂Hom_X']
    ring

variable {c O} (M : AuxNs3132 (c.aux_decl_323 O)) {α : ∀ k, M.ring k →+* Γ(Y.left, c.domain k)}
  (hα : ∀ k, (α k).comp (M.aux_sym_8476 k) = c.aux_sym_42 O k)
include hα

private theorem eq_of_mvpoly_lem_267 (k : ι) (p : MvPolynomial ι O) : α k (M.aux_sym_8476 k p) = c.aux_sym_42 O k p :=
  RingHom.congr_fun (hα k) p

private theorem aux_eq_lem_2400 (k i : ι) : α k (M.aux_sym_8476 k (X i)) = c.ratio k i :=
  (eq_of_mvpoly_lem_267 M hα k _).trans (eval₂Hom_X' _ _ _)

private theorem aux_eq_lem_2039 (k : ι) (o : O) : α k (M.aux_sym_8476 k (C o)) = c.const k o :=
  (eq_of_mvpoly_lem_267 M hα k _).trans (eval₂Hom_C _ _ _)

private theorem aux_injective_lem_274 [Fintype ι] (k : ι) : Function.Injective (α k) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
  obtain ⟨n, p, hp, rfl⟩ := M.aux_sym_1139 k s
  choose N hN using c.aux_lem_32280 O hp ((eq_of_mvpoly_lem_267 M hα k p).symm.trans hs)
  have := M.aux_sym_597 k (X k ^ (∑ l, N l) * p) (Ideal.subset_span ⟨⟨_, ((isHomogeneous_X O k).pow _).mul hp⟩, fun l => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun _ _ => Nat.zero_le (N _)) (Finset.mem_univ l))
    rw [map_mul, map_pow, hd, pow_add, show c.aux_sym_42 O l (X k) = c.ratio l k from eval₂Hom_X' _ _ _, mul_assoc, hN,
      mul_zero]⟩)
  rwa [map_mul, map_pow, M.fld_1987, one_pow, one_mul] at this

private theorem aux_lem_25736 [Fintype ι] (k : ι) : Flat (M.aux_sym_7565 k ≫ M.space.hom) := by
  rw [M.fld_1467, Flat.SpecMap_iff]
  let := ((M.aux_sym_8476 k).comp C).toAlgebra
  refine Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (eq_bot_iff.2 fun s ⟨o, ho⟩ => ?_)
  have h1 : c.const k (o : O) * α k s = 0 := by
    rw [← aux_eq_lem_2039 M hα, ← map_mul]
    exact (congrArg (α k) ho).trans (map_zero _)
  have u : IsUnit (c.const k (o : O)) :=
    (IsUnit.mk0 _ (Subtype.coe_injective.ne (nonZeroDivisors.coe_ne_zero o))).map _
  exact aux_injective_lem_274 M hα k ((u.mul_right_eq_zero.1 h1).trans (map_zero _).symm)

private theorem aux_lem_20299 [Fintype ι] (k : ι) : IsPullback (schemeRingHomDef_27 (α k)) ((c.affine k).fromSpec ≫ Y.hom)
    (M.aux_sym_7565 k ≫ M.space.hom) (schemeRingHomDef_27 O.subtype) := by
  rw [M.fld_1467, ← c.aux_eq_lem_5878]
  let := (α k).toAlgebra
  have : IsLocalization ((nonZeroDivisors O).map ((M.aux_sym_8476 k).comp C)) Γ(Y.left, c.domain k) :=
    { map_units := by
        rintro ⟨_, o, ho, rfl⟩
        exact (aux_eq_lem_2039 M hα k o).symm ▸
          (IsUnit.mk0 _ (Subtype.coe_injective.ne (nonZeroDivisors.ne_zero ho))).map (c.const k)
      surj := fun s => by
        obtain ⟨o, q, ho, h⟩ := c.mvpoly_ne_zero_lem_7 O k s
        exact ⟨(M.aux_sym_8476 k q, ⟨_, o, mem_nonZeroDivisors_of_ne_zero ho, rfl⟩),
          (congrArg _ (aux_eq_lem_2039 M hα k o)).trans (h.trans (eq_of_mvpoly_lem_267 M hα k q).symm)⟩
      exists_of_eq := fun h => ⟨1, congrArg _ (aux_injective_lem_274 M hα k h)⟩ }
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization ((M.aux_sym_8476 k).comp C)
    (c.const k) (RingHom.ext fun o => (aux_eq_lem_2039 M hα k o).symm) (nonZeroDivisors O))

omit hα in
private theorem AuxNs6103.aux_eq_lem_3997 (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

private theorem aux_eq_lem_6715 : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = schemeRingHomDef_27 (α k) ≫ M.aux_sym_7565 k := by
  refine eq_of_scheme_lem_152 _ c.aux_eq_lem_3997 _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := c.aux_sym_105 (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [aux_eq_lem_2039 M hα] using RingHom.congr_fun h1 o)
    fun i => by simpa [aux_eq_lem_2400 M hα] using h2 i
  rwa [aux_eq_lem_7905, aux_eq_lem_7905, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k, (c.affine k).fromSpec ≫ j = schemeRingHomDef_27 (α k) ≫ M.aux_sym_7565 k)
include hj

private theorem aux_eq_lem_12673 (k : ι) : j ⁻¹ᵁ (M.aux_sym_7565 k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := c.aux_eq_lem_3997 x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.aux_sym_7565 k).opensRange) = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← aux_eq_lem_2400 M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem aux_lem_17824 [Fintype ι] : IsPullback j Y.hom M.space.hom (schemeRingHomDef_27 O.subtype) :=
  of_scheme_lem_522 M.aux_sym_7565 M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((aux_eq_lem_12673 M hα hj k).trans (c.affine k).opensRange_fromSpec.symm)) (aux_lem_20299 M hα)

end AuxNs6103

variable {K : AuxStruct297} {A : AuxNs4256 K} {ι : Type} {c : AuxNs6103 A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

theorem aux_exists_lem_424 [Fintype ι] (c : AuxNs6103 A.X ι) (O : ValuationSubring K) :
    ∃ (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left), AuxNs3603 c G j := by
  obtain ⟨M⟩ := AuxNs3132.aux_nonempty_lem _ (c.aux_mem_lem_11 O)
  choose α hα using fun k => M.lift k _ (c.aux_sym_42 O k) ((eval₂Hom_X' _ _ _).trans (c.aux_sym_6992 k)) (c.aux_eq_zero_lem_944 O k)
  obtain ⟨j, hj⟩ := aux_eq_lem_6715 M hα
  have h_step_27125 : ∀ {F : Type} [Field F] {i : K →+* F} (P : aux_sym_3628 A i) {k}, ⊤ ≤ P.aux_decl_92 ⁻¹ᵁ c.domain k →
      ∃ a : Γ(A.X.left, c.domain k) →+* F, (∀ s, ev P.aux_decl_92 _ s = a s) ∧ schemeRingHomDef_27 (a.comp (α k)) ≫ M.aux_sym_7565 k = P.aux_decl_92 ≫ j ∧
        ∀ p, a (α k (M.aux_sym_8476 k p)) = eval₂ (i.comp O.subtype) (fun l => a (c.ratio k l)) p := by
    intro F _ i P k hk
    have r := aux_sym_1701.SchemeMvpolyNs6.rep (c.affine k) hk
    refine ⟨aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hk, aux_sym_1701.SchemeMvpolyNs6.aux_sym_4299 hk, ?_, fun p => ?_⟩
    · rw [aux_eq_lem_7905, Category.assoc, ← hj, ← Category.assoc]
      exact congrArg (· ≫ j) r
    · rw [eq_of_mvpoly_lem_267 M hα, c.eq_of_ring_hom_lem_333, c.aux_lem_73 ((congrArg (· ≫ _) r).trans (Over.w P.hom))]
  have aux_sym_7565 : ∀ {F : Type} [Field F] {P : Spec (.of F) ⟶ A.X.left} {x}, c.AuxNs2941 P x → ∀ k, x k ≠ 0 →
      ⊤ ≤ P ⁻¹ᵁ c.domain k ∧ ∀ l, x l = x k * ev P _ (c.ratio k l) := fun h k hk =>
    have := aux_sym_1701.AuxStruct9.aux_sym_6738.aux_sym_7565 ⟨c.domain, c.ratio, c.affine, c.cover, c.aux_sym_6992, c.inf_eq, c.ratio_mul, c.generate⟩ h k
    ⟨this.1.2 hk.isUnit, this.2 hk.isUnit⟩
  refine ⟨M.space, j, M.proper, ?_, aux_lem_17824 M hα hj, fun F _ i R _ P hR => ⟨?_, ?_⟩, fun y => ?_⟩
  · have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{0}) (Q := RingHom.Flat)
    exact IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers ι _ M.aux_sym_7565 M.cover) (aux_lem_25736 M hα)
  · rintro ⟨Q, hQ⟩
    obtain ⟨k, z, hz⟩ := M.cover (Q (IsLocalRing.closedPoint R))
    have hU : ⊤ ≤ Q ⁻¹ᵁ (M.aux_sym_7565 k ''ᵁ ⊤) := (Scheme.preimage_eq_top_of_closedPoint_mem Q (U := M.aux_sym_7565 k ''ᵁ ⊤) ⟨z, trivial, hz⟩).ge
    obtain ⟨φ, rfl⟩ := aux_sym_1701.ring_hom_eq_of_scheme_lem _ hU
    have hk : ⊤ ≤ P.aux_decl_92 ⁻¹ᵁ c.domain k := by
      rw [← aux_eq_lem_12673 M hα hj, ← Scheme.Hom.comp_preimage, ← hQ, ← Scheme.Hom.image_top_eq_opensRange]
      exact fun x _ => hU (Set.mem_univ (schemeRingHomDef_27 R.subtype x))
    obtain ⟨a, ha, h1, -⟩ := h_step_27125 P hk
    rw [← hQ, ← Category.assoc, cancel_mono, ← aux_eq_lem_7905] at h1
    have one : a (c.ratio k k) = 1 := by rw [c.aux_sym_6992, map_one]
    refine ⟨fun l => a (c.ratio k l), ⟨k, hk, by simp [one], fun l => by simp [one, ha]⟩, one_ne_zero,
      fun l => ?_, k, by simp [one], by simp [one]⟩
    simp only [div_one, ← aux_eq_lem_2400 M hα]
    exact (RingHom.congr_fun (aux_eq_lem_6857 h1) _).symm ▸ (φ (M.aux_sym_8476 k (X l))).2
  · rintro ⟨x, hx, -, h1, k, hk, h2⟩
    obtain ⟨hk', hx'⟩ := aux_sym_7565 hx k hk
    obtain ⟨a, ha, h3, h4⟩ := h_step_27125 P hk'
    have mem : ∀ s, a.comp (α k) s ∈ R := fun s => by
      obtain ⟨n, p, -, rfl⟩ := M.aux_sym_1139 k s
      rw [RingHom.comp_apply, h4]
      refine eval₂_mem (p := p) (f := i.comp O.subtype) (fun m _ => hR _ (p.coeff m).2) fun l => ?_
      rw [← ha, show ev P.aux_decl_92 _ (c.ratio k l) = x l / 1 * (1 / x k) by rw [hx' l]; field_simp]
      exact R.mul_mem (h1 l) h2
    exact ⟨schemeRingHomDef_27 ((a.comp (α k)).codRestrict R mem) ≫ M.aux_sym_7565 k, by
      rw [← Category.assoc, ← aux_eq_lem_7905]; exact h3⟩
  · obtain ⟨k, z, rfl⟩ := M.cover y
    refine ⟨M.aux_sym_7565 k ''ᵁ ⊤, k, (aux_sym_1701.schemeRingHomDef_24 _).comp (M.aux_sym_8476 k), ⟨z, trivial, rfl⟩,
      (isAffineOpen_top _).image_of_isOpenImmersion _, (aux_sym_1701.aux_surjective_lem_7 _).comp fun s => ?_, ?_,
      fun F _ i P x hx hk p => ?_⟩
    · obtain ⟨n, p, -, e⟩ := M.aux_sym_1139 k s
      exact ⟨p, e⟩
    · rw [Scheme.Hom.image_top_eq_opensRange, aux_eq_lem_12673 M hα hj]
    · obtain ⟨hk', hx'⟩ := aux_sym_7565 hx k (hk ▸ one_ne_zero)
      obtain ⟨a, ha, h3, h4⟩ := h_step_27125 P hk'
      rw [← h3]
      refine ((aux_sym_1701.le_of_ring_hom_lem_7 _ _).2 _).trans ((h4 p).trans ?_)
      exact congrArg (eval₂ _ · p) (funext fun l => by rw [hx' l, hk, one_mul, ha])

end AuxNs4304
