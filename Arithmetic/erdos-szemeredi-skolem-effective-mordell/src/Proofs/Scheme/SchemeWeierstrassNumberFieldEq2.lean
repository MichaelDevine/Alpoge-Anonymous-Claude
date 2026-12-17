import Proofs.Scheme.SchemeWeierstrassNumberField2
import Proofs.Weierstrass.WeierstrassDerivationMvpoly3

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs3266
open Dual AlgebraicGeometry NumberField AuxNs4886 AuxNs1944 AuxNs372 aux_sym_1701 MvPolynomial CategoryTheory Limits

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
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : AuxNs4304.AuxNs6103 Y ι)
  (O : Type) [CommRing O] [Algebra O K]

private def ringHomDef_134 (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem aux_eq_lem_5750 (k : ι) : SchemeGaloisNs.schemeRingHomDef_27 (ringHomDef_134 c k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

private def aux_sym_3112 (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((ringHomDef_134 c k).comp (algebraMap O K)) (c.ratio k)

omit [CommRing R] in
private theorem aux_eq_lem_7905 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    SchemeGaloisNs.schemeRingHomDef_27 (a.comp b) = SchemeGaloisNs.schemeRingHomDef_27 a ≫ SchemeGaloisNs.schemeRingHomDef_27 b := by
  rw [SchemeGaloisNs.schemeRingHomDef_27, CommRingCat.ofHom_comp, Spec.map_comp]

omit [CommRing R] in
private theorem aux_eq_lem_6857 {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : SchemeGaloisNs.schemeRingHomDef_27 a = SchemeGaloisNs.schemeRingHomDef_27 b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem eq_of_ring_hom_lem_98 {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (SchemeGaloisNs.schemeRingHomDef_27 a ≫ (c.affine k).fromSpec) ≫ Y.hom = SchemeGaloisNs.schemeRingHomDef_27 e) : a.comp (ringHomDef_134 c k) = e :=
  aux_eq_lem_6857 (by rw [aux_eq_lem_7905, aux_eq_lem_5750, ← h, Category.assoc])

private theorem aux_lem_9134 {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left, c.domain l) →+* R}
    (H : SchemeGaloisNs.schemeRingHomDef_27 a ≫ (c.affine k).fromSpec = SchemeGaloisNs.schemeRingHomDef_27 b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (ringHomDef_134 c k) = b.comp (ringHomDef_134 c l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, aux_sym_10896⟩ := aux_sym_1701.SchemeMvpolyNs6.aux_lem_12156 (c.affine k) a
  obtain ⟨hl, aux_sym_8738⟩ := aux_sym_1701.SchemeMvpolyNs6.aux_lem_12156 (c.affine l) b
  refine ⟨?_, eq_of_ring_hom_lem_98 c ?_, fun i => ?_⟩
  · rw [← aux_sym_10896, ← aux_sym_1701.SchemeMvpolyNs6.aux_iff_lem_1376 hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, aux_eq_lem_7905, aux_eq_lem_5750, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← aux_sym_10896, ← aux_sym_10896, ← aux_sym_8738]
    exact this.trans (congrArg (fun P => _ * ev P _ _) H)

private theorem alg_hom_eval_of_mvpoly_lem_2 {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (aux_sym_3112 c O k p) =
      eval₂ ((a.comp (ringHomDef_134 c k)).comp (algebraMap O K)) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem mvpoly_alg_hom_eq_lem_72 [IsFractionRing O K] (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ∈ nonZeroDivisors O ∧
      s * ringHomDef_134 c k (algebraMap O K o) = aux_sym_3112 c O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := aux_sym_1701.SchemeMvpolyNs6.aux_lem_12156 (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (ringHomDef_134 c k) (c.ratio k) := by
    have := hp _ (ringHomDef_134 c k) (Over.homMk (SchemeGaloisNs.schemeRingHomDef_27 (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [SchemeGaloisNs.schemeRingHomDef_27, ← aux_eq_lem_5750])) hk
    exact (e s).symm.trans (this.trans (congrArg (p.eval₂ _) (funext fun i => e _)))
  subst hs
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, o⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) a
    refine ⟨o, C x, o.2, ?_⟩
    rw [eval₂_C, ← map_mul, aux_sym_3112, eval₂Hom_C, RingHom.comp_apply]
    exact congrArg _ h
  | add p q hp hq =>
    obtain ⟨o, p', ho, hp⟩ := hp
    obtain ⟨o', q', ho', hq⟩ := hq
    refine ⟨o * o', p' * C o' + q' * C o, mul_mem ho ho', ?_⟩
    rw [map_add, map_mul (aux_sym_3112 c O k) p', map_mul (aux_sym_3112 c O k) q', ← hp, ← hq, eval₂_add]
    simp only [aux_sym_3112, eval₂Hom_C, RingHom.comp_apply, map_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨o, p', ho, hp⟩ := hp
    refine ⟨o, p' * X i, ho, ?_⟩
    rw [map_mul, ← hp, eval₂_mul, eval₂_X, aux_sym_3112, eval₂Hom_X']
    ring

private theorem aux_eq_lem_3997 (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

variable {c O} {I : Ideal (MvPolynomial ι O)} (M : AuxNs4304.AuxNs3132 I)
  {α : ∀ k, M.ring k →+* Γ(Y.left, c.domain k)} (hα : ∀ k, (α k).comp (M.aux_sym_8476 k) = aux_sym_3112 c O k)
include hα

private theorem eq_of_mvpoly_lem_267 (k : ι) (p : MvPolynomial ι O) : α k (M.aux_sym_8476 k p) = aux_sym_3112 c O k p :=
  RingHom.congr_fun (hα k) p

private theorem aux_eq_lem_2400 (k i : ι) : α k (M.aux_sym_8476 k (X i)) = c.ratio k i :=
  (eq_of_mvpoly_lem_267 M hα k _).trans (eval₂Hom_X' _ _ _)

private theorem aux_eq_lem_2039 (k : ι) (o : O) : α k (M.aux_sym_8476 k (C o)) = ringHomDef_134 c k (algebraMap O K o) :=
  (eq_of_mvpoly_lem_267 M hα k _).trans (eval₂Hom_C _ _ _)

private theorem aux_lem_20299 [Nontrivial O] [IsFractionRing O K]
    (aux_sym_5181 : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors O, M.aux_sym_8476 k (C o) * s = 0) (k : ι) :
    IsPullback (SchemeGaloisNs.schemeRingHomDef_27 (α k)) ((c.affine k).fromSpec ≫ Y.hom) (M.aux_sym_7565 k ≫ M.space.hom)
      (SchemeGaloisNs.schemeRingHomDef_27 (algebraMap O K)) := by
  rw [M.fld_1467, ← aux_eq_lem_5750]
  let := (α k).toAlgebra
  have : IsLocalization ((nonZeroDivisors O).map ((M.aux_sym_8476 k).comp C)) Γ(Y.left, c.domain k) :=
    { map_units := by
        rintro ⟨_, o, ho, rfl⟩
        exact (aux_eq_lem_2039 M hα k o).symm ▸
          (IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ho)).map (ringHomDef_134 c k)
      surj := fun s => by
        obtain ⟨o, q, ho, h⟩ := mvpoly_alg_hom_eq_lem_72 c O k s
        exact ⟨(M.aux_sym_8476 k q, ⟨_, o, ho, rfl⟩),
          (congrArg _ (aux_eq_lem_2039 M hα k o)).trans (h.trans (eq_of_mvpoly_lem_267 M hα k q).symm)⟩
      exists_of_eq := fun {x y} h => by
        obtain ⟨o, ho, e⟩ := aux_sym_5181 k (x - y) (by rw [map_sub]; exact sub_eq_zero.2 h)
        exact ⟨⟨_, o, ho, rfl⟩, by rw [← sub_eq_zero, ← mul_sub]; exact e⟩ }
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization ((M.aux_sym_8476 k).comp C)
    (ringHomDef_134 c k) (RingHom.ext fun o => (aux_eq_lem_2039 M hα k o).symm) (nonZeroDivisors O))

private theorem aux_eq_lem_6715 : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = SchemeGaloisNs.schemeRingHomDef_27 (α k) ≫ M.aux_sym_7565 k := by
  refine eq_of_scheme_lem_152 _ (aux_eq_lem_3997 c) _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := aux_lem_9134 c (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [aux_eq_lem_2039 M hα] using RingHom.congr_fun h1 (algebraMap O K o))
    fun i => by simpa [aux_eq_lem_2400 M hα] using h2 i
  rwa [aux_eq_lem_7905, aux_eq_lem_7905, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k, (c.affine k).fromSpec ≫ j = SchemeGaloisNs.schemeRingHomDef_27 (α k) ≫ M.aux_sym_7565 k)
include hj

private theorem aux_eq_lem_12673 (k : ι) : j ⁻¹ᵁ (M.aux_sym_7565 k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := aux_eq_lem_3997 c x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.aux_sym_7565 k).opensRange) = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← aux_eq_lem_2400 M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem aux_lem_17824 [Nontrivial O] [IsFractionRing O K]
    (aux_sym_5181 : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors O, M.aux_sym_8476 k (C o) * s = 0) :
    IsPullback j Y.hom M.space.hom (SchemeGaloisNs.schemeRingHomDef_27 (algebraMap O K)) :=
  of_scheme_lem_522 M.aux_sym_7565 M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((aux_eq_lem_12673 M hα hj k).trans (c.affine k).opensRange_fromSpec.symm)) (aux_lem_20299 M hα aux_sym_5181)

end AuxNs6103

section Cubic
variable {O : Type} [CommRing O]

private theorem of_weierstrass_lem_5 (W : WeierstrassCurve.Projective O) : W.polynomial.IsHomogeneous 3 := by
  have x := isHomogeneous_X O (0 : Fin 3)
  have y := isHomogeneous_X O (1 : Fin 3)
  have z := isHomogeneous_X O (2 : Fin 3)
  have c := fun a : O => isHomogeneous_C (Fin 3) a
  rw [WeierstrassCurve.Projective.polynomial]
  exact ((((y.pow 2).mul z).add ((((c _).mul x).mul y).mul z)).add (((c _).mul y).mul (z.pow 2))).sub
    ((((x.pow 3).add (((c _).mul (x.pow 2)).mul z)).add (((c _).mul x).mul (z.pow 2))).add ((c _).mul (z.pow 3)))

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem ideal_mem_of_mvpoly_lem_5 {ι : Type} {f : MvPolynomial ι O} {d : ℕ} (hf : f.IsHomogeneous d) :
    ∀ p ∈ Ideal.span {f}, ∀ n, homogeneousComponent n p ∈ Ideal.span {f} :=
  fun _ => homogeneousComponent_mem_of_mem
    (Ideal.homogeneous_span _ _ fun _ hx => ⟨d, (Set.mem_singleton_iff.1 hx) ▸ hf⟩)

private def aux_sym_10633 {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι : Type} (c : AuxStruct9 Y ι) : AuxNs4304.AuxNs6103 Y ι :=
  ⟨c.U, c.t, c.aux_sym_3151, c.cover, c.one, c.inf, c.mul, c.gen⟩

variable {K : AuxStruct297} [Algebra O K] {A : AuxNs4256 K} {c : AuxStruct9 A.X (Fin 3)} {W : WeierstrassCurve.Projective O}

private theorem eq_zero_of_alg_hom_lem_6 (hA : aux_decl_850 A c (map (algebraMap O K) W.polynomial)) (k : Fin 3) :
    aux_sym_3112 (aux_sym_10633 c) O k W.polynomial = 0 := by
  obtain ⟨hk, e⟩ := aux_sym_1701.SchemeMvpolyNs6.aux_lem_12156 (c.aux_sym_3151 k) (RingHom.id _)
  let P : aux_sym_3628 A (ringHomDef_134 (aux_sym_10633 c) k) := Additive.ofMul (Over.homMk
    (SchemeGaloisNs.schemeRingHomDef_27 (RingHom.id _) ≫ (c.aux_sym_3151 k).fromSpec) ((Category.assoc _ _ _).trans
      ((congrArg (SchemeGaloisNs.schemeRingHomDef_27 (RingHom.id _) ≫ ·) (aux_eq_lem_5750 (aux_sym_10633 c) k).symm).trans
        ((aux_eq_lem_7905 (RingHom.id _) (ringHomDef_134 (aux_sym_10633 c) k)).symm.trans
          (congrArg SchemeGaloisNs.schemeRingHomDef_27 (RingHom.id_comp _))))))
  have h1 : c.aux_sym_6738 P.aux_decl_92 fun i => c.t k i :=
    ⟨k, hk, by simp only [c.one]; exact isUnit_one, fun i => by
      show c.t k i = c.t k k * _
      rw [c.one]
      exact (e _).symm.trans (one_mul _).symm⟩
  have := (hA _ (ringHomDef_134 (aux_sym_10633 c) k) (fun i => c.t k i) ⟨k, by simp only [c.one]; exact isUnit_one⟩).1 ⟨P, h1⟩
  exact (MvPolynomial.eval₂_map _ _ _ _).symm.trans this

private theorem ideal_alg_hom_mem_of_mvpoly_lem_3 (hA : aux_decl_850 A c (map (algebraMap O K) W.polynomial)) (k : Fin 3)
    (p : MvPolynomial (Fin 3) O) (hp : aux_sym_3112 (aux_sym_10633 c) O k p = 0) :
    map (algebraMap O K) p ∈ Ideal.span {map (algebraMap O K) W.polynomial, X k - 1} := by
  let J : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {map (algebraMap O K) W.polynomial, X k - 1}
  let π : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K ⧸ J := Ideal.Quotient.mk J
  have hπ : ∀ q, eval₂ (π.comp C) (fun i => π (X i)) q = π q := fun q =>
    (eval₂_comp_left π C X q).symm.trans (congrArg π (eval₂_eta q))
  have h1 : π (X k) = 1 :=
    (Ideal.Quotient.eq (I := J)).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) |>.trans (map_one π)
  have u : IsUnit ((fun i => π (X i)) k) := by
    show IsUnit (π (X k))
    rw [h1]
    exact isUnit_one
  have hf : eval₂ (π.comp C) (fun i => π (X i)) (map (algebraMap O K) W.polynomial) = 0 :=
    (hπ _).trans ((Ideal.Quotient.eq_zero_iff_mem (I := J)).2 (Ideal.subset_span (Set.mem_insert _ _)))
  obtain ⟨P, hP⟩ := (hA (MvPolynomial (Fin 3) K ⧸ J) (π.comp C) (fun i => π (X i)) ⟨k, u⟩).2 hf
  obtain ⟨hk, hy⟩ := aux_sym_1701.AuxStruct9.aux_sym_6738.aux_sym_7565 c hP k
  have hk' := hk.2 u
  have r := aux_sym_1701.SchemeMvpolyNs6.rep (c.aux_sym_3151 k) hk'
  have hc : (aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hk').comp (ringHomDef_134 (aux_sym_10633 c) k) = π.comp C :=
    eq_of_ring_hom_lem_98 (aux_sym_10633 c) ((congrArg (· ≫ _) r).trans (Over.w P.hom))
  have aux_sym_5223 : (fun i => aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hk' ((aux_sym_10633 c).ratio k i)) = fun i => π (X i) := funext fun i => by
    have h4 : π (X i) = π (X k) * ev P.aux_decl_92 (c.U k) (c.t k i) := hy u i
    exact (aux_sym_1701.SchemeMvpolyNs6.aux_sym_4299 hk' _).symm.trans (h4.trans (by rw [h1]; exact one_mul _)).symm
  have h2 : eval₂ ((π.comp C).comp (algebraMap O K)) (fun i => π (X i)) p = 0 :=
    (congrArg₂ (fun φ g => eval₂ (φ.comp (algebraMap O K)) g p) hc aux_sym_5223).symm.trans
      ((alg_hom_eval_of_mvpoly_lem_2 (aux_sym_10633 c) O (aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hk') p).symm.trans ((congrArg (aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hk') hp).trans (map_zero _)))
  have h3 := (MvPolynomial.eval₂_map (algebraMap O K) (fun i => π (X i)) (π.comp C) p).trans h2
  exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).1 ((hπ _).symm.trans h3)

omit [Algebra O K] in
private theorem ideal_mem_of_mvpoly_alg_hom_lem {F : Type} [Field F] [Algebra O F] [IsFractionRing O F] (k : Fin 3)
    (f p : MvPolynomial (Fin 3) O) (h : map (algebraMap O F) p ∈ Ideal.span {map (algebraMap O F) f, X k - 1}) :
    ∃ o ∈ nonZeroDivisors O, C o * p ∈ Ideal.span {f, X k - 1} := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  letI := MvPolynomial.algebraMvPolynomial (σ := Fin 3) (R := O) (S := F)
  obtain ⟨⟨a', _, aux_sym_9003, h_step_6791, rfl⟩, ha⟩ := IsLocalization.surj ((nonZeroDivisors O).map (C (σ := Fin 3))) a
  obtain ⟨⟨b', _, aux_sym_6212, h_step_38745, rfl⟩, hb⟩ := IsLocalization.surj ((nonZeroDivisors O).map (C (σ := Fin 3))) b
  have aux_sym_10896 : map (algebraMap O F) a' = a * C (algebraMap O F aux_sym_9003) := by rw [← map_C]; exact ha.symm
  have aux_sym_8738 : map (algebraMap O F) b' = b * C (algebraMap O F aux_sym_6212) := by rw [← map_C]; exact hb.symm
  refine ⟨aux_sym_9003 * aux_sym_6212, mul_mem h_step_6791 h_step_38745, ?_⟩
  have e : C (aux_sym_9003 * aux_sym_6212) * p = C aux_sym_6212 * a' * f + C aux_sym_9003 * b' * (X k - 1) := by
    apply map_injective (algebraMap O F) (IsFractionRing.injective O F)
    simp only [map_mul, map_add, map_sub, map_C, map_X, map_one, aux_sym_10896, aux_sym_8738, ← hab]
    ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

private theorem of_ideal_lem_44 (hS : AuxNs1477) (hΔ : IsUnit W.Δ)
    (M : AuxNs4304.AuxNs3132 (Ideal.span {W.polynomial})) (k : Fin 3) :
    letI := ((M.aux_sym_8476 k).comp C).toAlgebra; Algebra.Smooth O (M.ring k) := by
  letI := ((M.aux_sym_8476 k).comp C).toAlgebra
  let φ : MvPolynomial (Fin 3) O →ₐ[O] M.ring k := ⟨M.aux_sym_8476 k, fun _ => rfl⟩
  have surj : Function.Surjective φ := fun s =>
    let ⟨_, p, _, e⟩ := M.aux_sym_1139 k s
    ⟨p, e⟩
  have ker : RingHom.ker φ = Ideal.span {W.polynomial, X k - 1} := by
    refine le_antisymm (fun p hp => ?_) ((Ideal.span_le (I := RingHom.ker φ)).2 ?_)
    · let J : Ideal (MvPolynomial (Fin 3) O) := Ideal.span {W.polynomial, X k - 1}
      let π : MvPolynomial (Fin 3) O →+* MvPolynomial (Fin 3) O ⧸ J := Ideal.Quotient.mk J
      obtain ⟨β, hβ⟩ := M.lift k (MvPolynomial (Fin 3) O ⧸ J) π
        (((Ideal.Quotient.eq (I := J)).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))).trans (map_one π))
        fun q hq => (Ideal.Quotient.eq_zero_iff_mem (I := J)).2
          (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) hq)
      have : π p = 0 := (RingHom.congr_fun hβ p).symm.trans ((congrArg β (RingHom.mem_ker.1 hp)).trans (map_zero β))
      exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).1 this
    · rintro q (rfl | rfl)
      · exact M.aux_sym_597 k _ (Ideal.subset_span rfl)
      · show M.aux_sym_8476 k (X k - 1) = 0
        rw [map_sub, M.fld_1987, map_one, sub_self]
  exact hS O (M.ring k) W k φ hΔ surj ker

private theorem aux_lem_24680 (hS : AuxNs1477) (hΔ : IsUnit W.Δ) (M : AuxNs4304.AuxNs3132 (Ideal.span {W.polynomial}))
    (k : Fin 3) : Smooth (M.aux_sym_7565 k ≫ M.space.hom) := by
  rw [M.fld_1467, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact of_ideal_lem_44 hS hΔ M k

end Cubic

attribute [local instance] AuxNs4304.AuxNs3132.commRing

theorem aux_lem_5303 : AuxNs3266 := by
  intro K _ W A c hΔ hA
  obtain ⟨M⟩ := AuxNs4304.AuxNs3132.aux_nonempty_lem _ (ideal_mem_of_mvpoly_lem_5 (of_weierstrass_lem_5 W))
  have aux_sym_6589 : ∀ k, ∀ p ∈ Ideal.span {W.polynomial}, aux_sym_3112 (aux_sym_10633 c) (𝓞 K) k p = 0 := fun k _ hp =>
    (Ideal.span_le (I := RingHom.ker (aux_sym_3112 (aux_sym_10633 c) (𝓞 K) k))).2
      (Set.singleton_subset_iff.2 (eq_zero_of_alg_hom_lem_6 hA k)) hp
  choose α hα using fun k => M.lift k _ (aux_sym_3112 (aux_sym_10633 c) (𝓞 K) k) ((eval₂Hom_X' _ _ _).trans (c.one k)) (aux_sym_6589 k)
  obtain ⟨j, hj⟩ := aux_eq_lem_6715 M hα
  have aux_sym_5181 : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors (𝓞 K), M.aux_sym_8476 k (C o) * s = 0 := by
    intro k s hs
    obtain ⟨_, p, -, rfl⟩ := M.aux_sym_1139 k s
    obtain ⟨o, ho, hm⟩ := ideal_mem_of_mvpoly_alg_hom_lem k W.polynomial p
      (ideal_alg_hom_mem_of_mvpoly_lem_3 hA k p ((eq_of_mvpoly_lem_267 M hα k p).symm.trans hs))
    refine ⟨o, ho, ?_⟩
    rw [← map_mul]
    refine (Ideal.span_le (I := RingHom.ker (M.aux_sym_8476 k))).2 ?_ hm
    rintro q (rfl | rfl)
    · exact M.aux_sym_597 k _ (Ideal.subset_span rfl)
    · show M.aux_sym_8476 k (X k - 1) = 0
      rw [map_sub, M.fld_1987, map_one, sub_self]
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0}) (Q := RingHom.Smooth)
  let 𝒰 : M.space.left.OpenCover := Scheme.Cover.mkOfCovers (Fin 3) _ M.aux_sym_7565 M.cover
  have smooth : Smooth M.space.hom := IsZariskiLocalAtSource.of_openCover 𝒰 (aux_lem_24680 Dual.aux_lem_22522 hΔ M)
  have hinj : ∀ k, Function.Injective (α k) := by
    intro k
    letI := ((M.aux_sym_8476 k).comp C).toAlgebra
    haveI := of_ideal_lem_44 Dual.aux_lem_22522 hΔ M k
    refine (injective_iff_map_eq_zero (α k)).2 fun s hs => ?_
    obtain ⟨o, ho, aux_sym_10391⟩ := aux_sym_5181 k s hs
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors ho
      (show o • s = o • (0 : M.ring k) by rw [smul_zero, Algebra.smul_def]; exact aux_sym_10391)
  have h_step_23599 : IsReduced M.space.left := by
    haveI : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
    haveI : ∀ k, _root_.IsReduced (M.ring k) := fun k => isReduced_of_injective (α k) (hinj k)
    haveI : ∀ k : Fin 3, IsReduced (𝒰.X k) := fun k =>
      (affine_isReduced_iff _).2 (show _root_.IsReduced (M.ring k) from inferInstance)
    exact (IsReduced.iff_of_openCover (X := M.space.left) 𝒰).2 this
  refine ⟨M, j, smooth, h_step_23599, aux_lem_17824 M hα hj aux_sym_5181, ?_⟩
  rintro R _ e P y ⟨k, hk, hu, hy⟩
  have r : SchemeGaloisNs.schemeRingHomDef_27 (aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hk) ≫ ((aux_sym_10633 c).affine k).fromSpec = P.aux_decl_92 :=
    aux_sym_1701.SchemeMvpolyNs6.rep ((aux_sym_10633 c).affine k) hk
  have hc : (aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hk).comp (ringHomDef_134 (aux_sym_10633 c) k) = e :=
    eq_of_ring_hom_lem_98 (aux_sym_10633 c) ((congrArg (· ≫ _) r).trans (Over.w P.hom))
  refine ⟨k, hu.unit, (aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hk).comp (α k), ?_, fun o => ?_, fun i => ?_⟩
  · calc P.aux_decl_92 ≫ j = (SchemeGaloisNs.schemeRingHomDef_27 (aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hk) ≫ ((aux_sym_10633 c).affine k).fromSpec) ≫ j := by rw [r]
      _ = SchemeGaloisNs.schemeRingHomDef_27 (aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hk) ≫ (((aux_sym_10633 c).affine k).fromSpec ≫ j) := Category.assoc     _ _ _
      _ = SchemeGaloisNs.schemeRingHomDef_27 (aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hk) ≫ (SchemeGaloisNs.schemeRingHomDef_27 (α k) ≫ M.aux_sym_7565 k) :=
        congrArg (fun g => SchemeGaloisNs.schemeRingHomDef_27 (aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hk) ≫ g) (hj k)
      _ = SchemeGaloisNs.schemeRingHomDef_27 ((aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hk).comp (α k)) ≫ M.aux_sym_7565 k := by
        exact ((congrArg (· ≫ M.aux_sym_7565 k) (aux_eq_lem_7905 (aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hk) (α k))).trans (Category.assoc       _ _ _)).symm
  · exact (congrArg (aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hk) (aux_eq_lem_2039 M hα k o)).trans (RingHom.congr_fun hc _)
  · rw [hy i, IsUnit.unit_spec, aux_sym_1701.SchemeMvpolyNs6.aux_sym_4299 hk]
    exact congrArg (y k * aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hk ·) (aux_eq_lem_2400 M hα k i).symm

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs3266

namespace aux_sym_5167.aux_sym_6953.AuxNs4104

theorem aux_lem_31942 : AuxNs3266 := AuxNs3266.aux_lem_5303

end aux_sym_5167.aux_sym_6953.AuxNs4104
