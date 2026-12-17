import Proofs.Scheme.SchemeMvpolyPolyEq5
import Proofs.Scheme.SchemeMvpolyIdealDefs
import Proofs.Scheme.SchemeMvpolySubmoduleDefs2

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5197
namespace AuxNs4304

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : intermediateFieldDef_13} {A : SchemeStruct7 K} {ι : Type} {c : AuxNs6103 A.X ι}
    {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

section
variable {S R : Type} [CommRing S] [CommRing R]

noncomputable def aux_sym_7374 (k : ι) (n : ℕ) (p : MvPolynomial ι S) : MvPolynomial ι S :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X k ^ (n - d) * homogeneousComponent d p

private theorem aux_lem_19354 (k : ι) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.totalDegree < n) :
    (aux_sym_7374 k n p).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have := Finset.mem_range.1 hd
  have h₁ := (isHomogeneous_X_pow (R := S) k (n - d)).mul (homogeneousComponent_isHomogeneous d p)
  rwa [Nat.sub_add_cancel (by omega)] at h₁

private theorem eval_eq_of_mvpoly_ring_hom_lem_5 (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 1) (n : ℕ)
    (p : MvPolynomial ι S) :
    eval₂ e x (aux_sym_7374 k n p) = eval₂ e x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [aux_sym_7374, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, hx, one_pow, one_mul]

private theorem eval_eq_zero_of_mvpoly_ring_hom_lem_5 (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 0) {n : ℕ}
    {p : MvPolynomial ι S}
    (h : p.totalDegree < n) : eval₂ e x (aux_sym_7374 k n p) = 0 := by
  rw [aux_sym_7374, eval₂_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have := Finset.mem_range.1 hd
  rw [eval₂_mul, eval₂_pow, eval₂_X, hx, zero_pow (by omega), zero_mul]

private theorem eval_eq_of_ring_hom_lem_6 (e : S →+* R) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.IsHomogeneous n) (a : R)
    (x : ι → R) : eval₂ e (fun i => a * x i) p = a ^ n * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    h.degree_eq_sum_deg_support hm]
  ring

variable {Y : Scheme.{0}} (g : Y ⟶ Spec (.of S)) {U : Y.Opens}

private theorem eq_of_scheme_lem_458 {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    auxDef_7241 P U s = schemeRingHomDef_30 h s :=
  aux_eq_lem_1789 h s

noncomputable def aux_sym_391 (U : Y.Opens) : S →+* Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of S)).inv ≫ g.appLE ⊤ U le_top).hom

private theorem aux_eq_lem_7462 (hU : IsAffineOpen U) :
    hU.fromSpec ≫ g = schemeRingHomDef_6 (aux_sym_391 g U) := by
  rw [← (isAffineOpen_top _).SpecMap_appLE_fromSpec g hU le_top, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp]
  rfl

private theorem eq_of_scheme_ring_hom_lem_10 {P : Spec (.of R) ⟶ Y} (hP : ⊤ ≤ P ⁻¹ᵁ U) {e : S →+* R}
    (he : P ≫ g = schemeRingHomDef_6 e) (a : S) :
    auxDef_7241 P U (aux_sym_391 g U a) = e a :=
  (aux_eq_lem_2405 hP g (U := ⊤) le_top _).trans (he ▸ scheme_eq_of_ring_hom_lem e a)

private theorem aux_lem_1356 {y : Y} (hy : y ∈ U) {a : S} (ha : a ∉ (g y).asIdeal) :
    IsUnit (Y.presheaf.germ U y hy (aux_sym_391 g U a)) := by
  rw [← Scheme.mem_basicOpen]
  refine (Scheme.basicOpen_appLE g U ⊤ le_top ((Scheme.ΓSpecIso (.of S)).inv a)).ge ?_
  rw [basicOpen_eq_of_affine]
  exact ⟨hy, ha⟩

private theorem ideal_of_ring_hom_lem_2 (σ : S →+* R) (I : Ideal S) (h : (I.map σ).IsRadical) :
    IsReduced (pullback (schemeRingHomDef_6 σ) (schemeRingHomDef_6 (Ideal.Quotient.mk I))) := by
  let := σ.toAlgebra
  have : _root_.IsReduced (R ⧸ I.map (algebraMap S R)) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 h
  have : _root_.IsReduced (R ⊗[S] (S ⧸ I)) :=
    isReduced_of_injective _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).symm.injective
  exact isReduced_of_isOpenImmersion (pullbackSpecIso S R (S ⧸ I)).hom

private theorem ideal_lem_26 (I : Ideal S)
    (h : ∀ y : Y, ∃ U, y ∈ U ∧ IsAffineOpen U ∧ (I.map (aux_sym_391 g U)).IsRadical) :
    IsReduced (pullback g (schemeRingHomDef_6 (Ideal.Quotient.mk I))) := by
  choose U hy hU h using h
  let 𝒰 : Y.OpenCover :=
    Scheme.Cover.mkOfCovers Y (fun y => Spec Γ(Y, U y)) (fun y => (hU y).fromSpec) fun y =>
    ⟨y, show y ∈ Set.range (hU y).fromSpec from (hU y).range_fromSpec ▸ hy y⟩
  refine (IsReduced.iff_of_openCover _ (Scheme.Pullback.openCoverOfLeft 𝒰 g _)).2 fun y => ?_
  change IsReduced (pullback ((hU y).fromSpec ≫ g) _)
  rw [aux_eq_lem_7462]
  exact ideal_of_ring_hom_lem_2 _ I (h y)

end

theorem AuxNs3603.aux_lem_7 (h : AuxNs3603 c G j) {F : Type} [Field F] {i : K →+* F}
    (P : AuxNs3789 A i) :
    (P.schemeRingHomDef ≫ j) ≫ G.hom = schemeRingHomDef_6 (i.comp O.subtype) := by
  rw [Category.assoc, h.aux_sym_7162.w, ← Category.assoc,
    show P.schemeRingHomDef ≫ A.X.hom = schemeRingHomDef_6 i from Over.w P.aux_sym_4280,
    ← Spec.map_comp]
  rfl

theorem AuxNs3603.aeval_of_mvpoly_lem_16 (h : AuxNs3603 c G j) {U : G.left.Opens} {k : ι}
    {φ : MvPolynomial ι O →+* Γ(G.left, U)} (hφ : ∀ (F : Type) [Field F] (i : K →+* F)
      (P : AuxNs3789 A i) x,
      c.AuxNs2941 P.schemeRingHomDef x → x k = 1 → ∀ p,
        auxDef_7241 (P.schemeRingHomDef ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p)
    {p q : MvPolynomial ι O} {π : O} {m n : ℕ} (hm : m ≠ 0) (hp : p.totalDegree < n)
      (hq : q.totalDegree < n * m)
    (e : φ p ^ m = aux_sym_391 G.hom U π * φ q) (P : algHomDef_172 A) (y : ι →
      aux_sym_7787) (hy : c.AuxNs2941 P.schemeRingHomDef y) :
    aeval y (map O.subtype (aux_sym_7374 k n p ^ m - C π * aux_sym_7374 k (n * m) q)) = 0 := by
  rw [aeval_def, eval₂_map]
  by_cases hk : y k = 0
  · rw [eval₂_sub, eval₂_pow, eval₂_mul, eval_eq_zero_of_mvpoly_ring_hom_lem_5 _ hk hp,
      eval_eq_zero_of_mvpoly_ring_hom_lem_5 _ hk hq,
      zero_pow hm, mul_zero, sub_zero]
  obtain ⟨l, hl, hu, hy⟩ := hy
  have hx : c.AuxNs2941 P.schemeRingHomDef fun i => (y k)⁻¹ * y i :=
    ⟨l, hl, (inv_ne_zero hk).isUnit.mul hu, fun i => by rw [mul_assoc, ← hy]⟩
  have h₁ := hφ _ _ P _ hx (inv_mul_cancel₀ hk)
  have hP : ⊤ ≤ (P.schemeRingHomDef ≫ j) ⁻¹ᵁ U := by
    by_contra hP
    have := h₁ 1
    rw [auxDef_7241, dite_eq_right hP, eval₂_one] at this
    exact zero_ne_one this
  have h₂ := congrArg (schemeRingHomDef_30 hP) e
  rw [map_pow, map_mul, ← eq_of_scheme_lem_458, ← eq_of_scheme_lem_458, ← eq_of_scheme_lem_458, h₁, h₁,
    eq_of_scheme_ring_hom_lem_10 _ hP (h.aux_lem_7 P)] at h₂
  have h₃ := eval_eq_of_ring_hom_lem_6 ((algebraMap K aux_sym_7787).comp O.subtype)
    (((aux_lem_19354 k hp).pow m).sub ((aux_lem_19354 k hq).C_mul π))
      (y k)⁻¹ y
  rw [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, eval_eq_of_mvpoly_ring_hom_lem_5 _ (by
    exact inv_mul_cancel₀ hk),
    eval_eq_of_mvpoly_ring_hom_lem_5 _ (by exact inv_mul_cancel₀ hk), h₂, sub_self] at h₃
  exact (mul_eq_zero.1 h₃.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hk))

theorem AuxNs3603.local_ring_lem [IsDiscreteValuationRing O] (h : AuxNs3603 c G j)
    {π : O.toSubring}
    (hπ : Irreducible π) (law : localRingAlgHomSubringDef c O.toSubring π) :
    IsReduced (pullback G.hom (schemeRingHomDef_6 (IsLocalRing.residue O))) := by
  refine ideal_lem_26 G.hom (IsLocalRing.maximalIdeal O) fun y₀ => ?_
  obtain ⟨U, k, φ, hy₀, hU, hφ, hk, aux_sym_398⟩ := h.aux_sym_10633 y₀
  refine ⟨U, hy₀, hU, ?_⟩
  have hπ' : Irreducible (M := O) π := hπ
  rw [hπ'.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  rintro s ⟨m, hm⟩
  obtain rfl | hm₀ := eq_or_ne m 0
  · rw [pow_zero, ← Ideal.eq_top_iff_one] at hm
    exact hm ▸ Submodule.mem_top
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hm
  obtain ⟨p, rfl⟩ := hφ s
  obtain ⟨q, rfl⟩ := hφ t
  refine hU.mem_ideal_iff.2 fun y hy => ?_
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  by_cases hj : y ∈ Set.range j
  · obtain ⟨x, rfl⟩ := hj
    refine (aux_lem_1356 G.hom hy ?_).dvd
    rw [← Scheme.Hom.comp_apply, h.aux_sym_7162.w, Scheme.Hom.comp_apply]
    exact fun hx => (A.X.hom x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
      (IsUnit.mk0 (π : K) fun h₀ => hπ.ne_zero (Subtype.ext h₀)))
  have := h.flat
  have := h.proper
  obtain ⟨F, _, _, _, _, R, _, e, η, hR, -, hη⟩ := scheme_local_ring_eq_lem_2 h.aux_sym_7162 hj
  let P : AuxNs3789 A (algebraMap K F) := Additive.ofMul η
  let ψ : Γ(G.left, U) →+* R := (G.left.presheaf.germ U y hy ≫ e.hom).hom
  have hP : P.schemeRingHomDef ≫ j = schemeRingHomDef_6 (R.subtype.comp ψ) ≫ hU.fromSpec := by
    refine hη.symm.trans ?_
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    rfl
  obtain ⟨h₁, h₂⟩ :
    ⊤ ≤ (P.schemeRingHomDef ≫ j) ⁻¹ᵁ U ∧ ∀ s, auxDef_7241 (P.schemeRingHomDef ≫ j) U s = R.subtype.comp ψ s :=
    hP ▸ le_of_ring_hom_lem_11 hU (R.subtype.comp ψ)
  have h₃ : ⊤ ≤ P.schemeRingHomDef ⁻¹ᵁ c.domain k := hk ▸ h₁
  obtain ⟨x, h₄, hx⟩ : ∃ x, x k = 1 ∧ c.AuxNs2941 P.schemeRingHomDef x := by
    have h₄ : auxDef_7241 P.schemeRingHomDef (c.domain k) (c.ratio k k) = 1 := by
      rw [c.aux_sym_6992, eq_of_scheme_lem_458 h₃, map_one]
    exact ⟨fun i => auxDef_7241 P.schemeRingHomDef (c.domain k) (c.ratio k i), h₄, k, h₃, by
      simp only [h₄, isUnit_one],
      fun i => by simp only [h₄, one_mul]⟩
  have h₅ := aux_sym_398 F _ P _ hx h₄
  have hg : AuxNs48 R x 1 := by
    refine ⟨one_ne_zero, fun i => ?_, k, h₄ ▸ one_ne_zero, by simp only [h₄, div_one, one_mem]⟩
    have h₆ := h₅ (X i)
    rw [eval₂_X, h₂] at h₆
    rw [div_one, ← h₆]
    exact (ψ _).2
  have hp : p.totalDegree < p.totalDegree + q.totalDegree + 1 := by omega
  have hq : q.totalDegree < (p.totalDegree + q.totalDegree + 1) * m :=
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm₀))
  have hr := (law F R hR).reduced _ _ _ m (aux_lem_19354 k hp)
    (aux_lem_19354 k hq)
    (h.aeval_of_mvpoly_lem_16 aux_sym_398 hm₀ hp hq ht) P _ hx hg
  have h₇ := (h₂ _).symm.trans (eq_of_scheme_ring_hom_lem_10 G.hom h₁ (h.aux_lem_7 P) π)
  have h₈ := (eval_eq_of_mvpoly_ring_hom_lem_5 _ h₄ (p.totalDegree + q.totalDegree + 1) p).trans
    ((h₅ p).symm.trans (h₂ _))
  have h₉ : algebraMap K F π ≠ 0 := (map_ne_zero _).2 fun h₀ => hπ.ne_zero (Subtype.ext h₀)
  have hd : ψ (aux_sym_391 G.hom U π) ∣ ψ (φ p) :=
    ⟨⟨_, hr⟩, Subtype.ext (h₈.symm.trans ((mul_div_cancel₀ _ h₉).symm.trans
      (congrArg₂ (· * ·) h₇.symm rfl)))⟩
  exact (map_dvd_iff e.commRingCatIsoToRingEquiv).1 hd

end AuxNs4304

end

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5197
namespace AuxNs4304

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

private theorem eq_of_scheme_lem_152 {Y Z : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}} (f : ∀ k,
    U k ⟶ Y)
    [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x) (g : ∀ k, U k ⟶ Z)
    (H : ∀ k l (R : CommRingCat.{0}) (a : Spec R ⟶ U k) (b : Spec R ⟶ U l), a ≫ f k = b ≫ f l →
      a ≫ g k = b ≫ g l) :
    ∃ j : Y ⟶ Z, ∀ k, f k ≫ j = g k := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι U f hf
  refine ⟨𝒰.glueMorphisms g fun (k l : ι) => ?_, fun k => 𝒰.ι_glueMorphisms _ _ k⟩
  refine Scheme.Cover.hom_ext (pullback (f k) (f l)).affineOpenCover.openCover _ _ fun t => ?_
  exact (Category.assoc _ _ _).symm.trans ((H k l _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg _ pullback.condition).trans (Category.assoc _ _ _).symm))).trans
      (Category.assoc _ _ _))

private theorem of_scheme_lem_522 {W Y Z S : Scheme.{0}} {ι : Type} {U V : ι →
    Scheme.{0}} {j : W ⟶ Y} {p : W ⟶ Z}
    {q : Y ⟶ S} {s : Z ⟶ S} (f : ∀ k, U k ⟶ Y) [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y,
      f k y = x)
    {a : ∀ k, V k ⟶ U k} {e : ∀ k, V k ⟶ W} (sq : ∀ k, IsPullback (a k) (e k) (f k) j)
    (H : ∀ k, IsPullback (a k) (e k ≫ p) (f k ≫ q) s) : IsPullback j p q s := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Scheme.Cover.mkOfCovers ι U f hf) fun (k : ι) => ?_
  exact (H k).of_iso (sq k).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (sq k).flip.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans ((sq k).flip.isoPullback_hom_fst_assoc _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans
      (Category.id_comp _).symm)

section AuxNs6103
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : AuxNs6103 Y ι)
  (O : ValuationSubring K)

noncomputable def AuxNs6103.const (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem AuxNs6103.aux_eq_lem_5878 (k : ι) :
    schemeRingHomDef_6 (c.const k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

noncomputable def AuxNs6103.aux_sym_42 (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((c.const k).comp O.subtype) (c.ratio k)

private theorem aux_eq_lem_7905 {S T : Type} [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    schemeRingHomDef_6 (a.comp b) = schemeRingHomDef_6 a ≫ schemeRingHomDef_6 b := by
  rw [schemeRingHomDef_6, CommRingCat.ofHom_comp, Spec.map_comp]

private theorem aux_eq_lem_6857 {S : Type} [CommRing S] {a b : R →+* S}
    (h : schemeRingHomDef_6 a = schemeRingHomDef_6 b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem AuxNs6103.aux_lem_73 {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (schemeRingHomDef_6 a ≫ (c.affine k).fromSpec) ≫ Y.hom = schemeRingHomDef_6 e) :
      a.comp (c.const k) = e :=
  aux_eq_lem_6857 (by rw [aux_eq_lem_7905, c.aux_eq_lem_5878, ← h, Category.assoc])

private theorem AuxNs6103.aux_sym_105 {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left,
    c.domain l) →+* R}
    (H : schemeRingHomDef_6 a ≫ (c.affine k).fromSpec = schemeRingHomDef_6 b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (c.const k) = b.comp (c.const l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, aux_sym_10896⟩ := le_of_ring_hom_lem_11 (c.affine k) a
  obtain ⟨hl, aux_sym_8738⟩ := le_of_ring_hom_lem_11 (c.affine l) b
  refine ⟨?_, c.aux_lem_73 ?_, fun i => ?_⟩
  · rw [← aux_sym_10896, ← aux_iff_lem_1031 hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, aux_eq_lem_7905, c.aux_eq_lem_5878, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← aux_sym_10896, ← aux_sym_10896, ← aux_sym_8738]
    exact this.trans (congrArg (fun P => _ * auxDef_7241 P _ _) H)

private theorem AuxNs6103.eq_of_ring_hom_lem_333 {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (c.aux_sym_42 O k p) = eval₂ ((a.comp (c.const k)).comp O.subtype) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem AuxNs6103.aux_lem_32280 {k : ι} {p : MvPolynomial ι O} {n : ℕ}
    (hp : p.IsHomogeneous n)
    (h : c.aux_sym_42 O k p = 0) (l : ι) : ∃ N, c.ratio l k ^ N * c.aux_sym_42 O l p = 0 := by
  let b := algebraMap Γ(Y.left, c.domain l) (Localization.Away (c.ratio l k))
  obtain ⟨hl, aux_sym_8738⟩ := le_of_ring_hom_lem_11 (c.affine l) b
  have hk : ⊤ ≤ (schemeRingHomDef_6 b ≫ (c.affine l).fromSpec) ⁻¹ᵁ c.domain k := by
    have := (aux_iff_lem_1031 hl (c.ratio l k)).2
      ((aux_sym_8738 _).symm ▸ IsLocalization.Away.algebraMap_isUnit _)
    rw [← c.inf_eq, Scheme.Hom.preimage_inf] at this
    exact this.trans inf_le_right
  obtain ⟨-, h1, h2⟩ := c.aux_sym_105 (aux_eq_lem_7723 (c.affine k) hk).symm
  have : b (c.aux_sym_42 O l p) = 0 := by
    rw [c.eq_of_ring_hom_lem_333, h1, show (fun i => b (c.ratio l i)) = b (c.ratio l k) • fun i =>
      _ from funext h2,
      eval_eq_of_mvpoly_ring_hom_lem_36 hp, ← c.eq_of_ring_hom_lem_333, h, map_zero, mul_zero]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (c.ratio l k)) _ _).1 this
  exact ⟨N, hN⟩

noncomputable def AuxNs6103.aux_decl_323 : Ideal (MvPolynomial ι O) :=
  Ideal.span {p | (∃ n, p.IsHomogeneous n) ∧ ∀ k, c.aux_sym_42 O k p = 0}

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem AuxNs6103.aux_mem_lem_11 :
    ∀ p ∈ c.aux_decl_323 O, ∀ n, homogeneousComponent n p ∈ c.aux_decl_323 O :=
  fun _ => homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ _ fun _ hx => hx.1)

private theorem AuxNs6103.aux_eq_zero_lem_944 (k : ι) : ∀ p ∈ c.aux_decl_323 O, c.aux_sym_42 O k p = 0 := fun _ hp =>
  (Ideal.span_le (I := RingHom.ker (c.aux_sym_42 O k))).2 (fun _ hx => hx.2 k) hp

private theorem AuxNs6103.mvpoly_ne_zero_lem_7 (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ≠ 0 ∧ s * c.const k o = c.aux_sym_42 O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := le_of_ring_hom_lem_11 (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (c.const k) (c.ratio k) := by
    have := hp _ (c.const k) (Over.homMk (schemeRingHomDef_6 (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [schemeRingHomDef_6, ← c.aux_eq_lem_5878])) hk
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
  have := M.aux_sym_597 k (X k ^ (∑ l, N l) * p) (Ideal.subset_span ⟨⟨_,
    ((isHomogeneous_X O k).pow _).mul hp⟩, fun l => by
    obtain ⟨d, hd⟩ :=
      Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun _ _ =>
      Nat.zero_le (N _)) (Finset.mem_univ l))
    rw [map_mul, map_pow, hd, pow_add, show c.aux_sym_42 O l (X k) = c.ratio l k from eval₂Hom_X' _ _ _,
      mul_assoc, hN,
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

private theorem aux_lem_20299 [Fintype ι] (k : ι) :
    IsPullback (schemeRingHomDef_6 (α k)) ((c.affine k).fromSpec ≫ Y.hom)
    (M.aux_sym_7565 k ≫ M.space.hom) (schemeRingHomDef_6 O.subtype) := by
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
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization
    ((M.aux_sym_8476 k).comp C)
    (c.const k) (RingHom.ext fun o => (aux_eq_lem_2039 M hα k o).symm) (nonZeroDivisors O))

omit hα in
private theorem AuxNs6103.aux_eq_lem_3997 (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

private theorem aux_eq_lem_6715 : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = schemeRingHomDef_6 (α k) ≫ M.aux_sym_7565 k := by
  refine eq_of_scheme_lem_152 _ c.aux_eq_lem_3997 _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := c.aux_sym_105 (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [aux_eq_lem_2039 M hα] using RingHom.congr_fun h1 o)
    fun i => by simpa [aux_eq_lem_2400 M hα] using h2 i
  rwa [aux_eq_lem_7905, aux_eq_lem_7905, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k,
    (c.affine k).fromSpec ≫ j = schemeRingHomDef_6 (α k) ≫ M.aux_sym_7565 k)
include hj

private theorem aux_eq_lem_12673 (k : ι) : j ⁻¹ᵁ (M.aux_sym_7565 k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := c.aux_eq_lem_3997 x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.aux_sym_7565 k).opensRange) = PrimeSpectrum.basicOpen
    (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← aux_eq_lem_2400 M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem aux_lem_17824 [Fintype ι] :
    IsPullback j Y.hom M.space.hom (schemeRingHomDef_6 O.subtype) :=
  of_scheme_lem_522 M.aux_sym_7565 M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((aux_eq_lem_12673 M hα hj k).trans (c.affine k).opensRange_fromSpec.symm))
      (aux_lem_20299 M hα)

end AuxNs6103

variable {K : intermediateFieldDef_13} {A : SchemeStruct7 K} {ι : Type} {c : AuxNs6103 A.X ι}
    {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

theorem aux_exists_lem_424 [Fintype ι] (c : AuxNs6103 A.X ι) (O : ValuationSubring K) :
    ∃ (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left), AuxNs3603 c G j := by
  obtain ⟨M⟩ := AuxNs3132.aux_nonempty_lem _ (c.aux_mem_lem_11 O)
  choose α hα using fun k => M.lift k _ (c.aux_sym_42 O k) ((eval₂Hom_X' _ _ _).trans (c.aux_sym_6992 k))
    (c.aux_eq_zero_lem_944 O k)
  obtain ⟨j, hj⟩ := aux_eq_lem_6715 M hα
  have h_step_27125 : ∀ {F : Type} [Field F] {i : K →+* F} (P : AuxNs3789 A i) {k},
    ⊤ ≤ P.schemeRingHomDef ⁻¹ᵁ c.domain k →
      ∃ a : Γ(A.X.left, c.domain k) →+* F, (∀ s, auxDef_7241 P.schemeRingHomDef _ s = a s) ∧
        schemeRingHomDef_6 (a.comp (α k)) ≫ M.aux_sym_7565 k = P.schemeRingHomDef ≫ j ∧
        ∀ p, a (α k (M.aux_sym_8476 k p)) = eval₂ (i.comp O.subtype) (fun l => a (c.ratio k l)) p := by
    intro F _ i P k hk
    have r := aux_eq_lem_7723 (c.affine k) hk
    refine ⟨schemeRingHomDef_30 hk, aux_eq_lem_1789 hk, ?_, fun p => ?_⟩
    · rw [aux_eq_lem_7905, Category.assoc, ← hj, ← Category.assoc]
      exact congrArg (· ≫ j) r
    · rw [eq_of_mvpoly_lem_267 M hα, c.eq_of_ring_hom_lem_333,
        c.aux_lem_73 ((congrArg (· ≫ _) r).trans (Over.w P.aux_sym_4280))]
  have aux_sym_7565 : ∀ {F : Type} [Field F] {P : Spec (.of F) ⟶ A.X.left} {x}, c.AuxNs2941 P x → ∀ k,
    x k ≠ 0 →
      ⊤ ≤ P ⁻¹ᵁ c.domain k ∧ ∀ l, x l = x k * auxDef_7241 P _ (c.ratio k l) := fun h k hk =>
    have := AuxNs1505.AuxNs3792.aux_sym_7565 ⟨c.domain, c.ratio, c.affine, c.cover, c.aux_sym_6992,
      c.inf_eq, c.ratio_mul, c.generate⟩ h k
    ⟨this.1.2 hk.isUnit, this.2 hk.isUnit⟩
  refine ⟨M.space, j, M.proper, ?_, aux_lem_17824 M hα hj, fun F _ i R _ P hR => ⟨?_, ?_⟩,
    fun y => ?_⟩
  · have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{0}) (Q := RingHom.Flat)
    exact IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers ι _ M.aux_sym_7565 M.cover)
      (aux_lem_25736 M hα)
  · rintro ⟨Q, hQ⟩
    obtain ⟨k, z, hz⟩ := M.cover (Q (IsLocalRing.closedPoint R))
    have hU : ⊤ ≤ Q ⁻¹ᵁ (M.aux_sym_7565 k ''ᵁ ⊤) :=
      (Scheme.preimage_eq_top_of_closedPoint_mem Q (U := M.aux_sym_7565 k ''ᵁ ⊤) ⟨z, trivial, hz⟩).ge
    obtain ⟨φ, rfl⟩ := ring_hom_eq_of_scheme_lem_11 _ hU
    have hk : ⊤ ≤ P.schemeRingHomDef ⁻¹ᵁ c.domain k := by
      rw [← aux_eq_lem_12673 M hα hj, ← Scheme.Hom.comp_preimage, ← hQ,
        ← Scheme.Hom.image_top_eq_opensRange]
      exact fun x _ => hU (Set.mem_univ (schemeRingHomDef_6 R.subtype x))
    obtain ⟨a, ha, h1, -⟩ := h_step_27125 P hk
    rw [← hQ, ← Category.assoc, cancel_mono, ← aux_eq_lem_7905] at h1
    have one : a (c.ratio k k) = 1 := by rw [c.aux_sym_6992, map_one]
    refine ⟨fun l => a (c.ratio k l), ⟨k, hk, by simp [one], fun l => by simp [one, ha]⟩,
      one_ne_zero,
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
      rw [← ha, show auxDef_7241 P.schemeRingHomDef _ (c.ratio k l) = x l / 1 * (1 / x k) by
        rw [hx' l]; field_simp]
      exact R.mul_mem (h1 l) h2
    exact ⟨schemeRingHomDef_6 ((a.comp (α k)).codRestrict R mem) ≫ M.aux_sym_7565 k, by
      rw [← Category.assoc, ← aux_eq_lem_7905]; exact h3⟩
  · obtain ⟨k, z, rfl⟩ := M.cover y
    refine ⟨M.aux_sym_7565 k ''ᵁ ⊤, k, (schemeRingHomDef_16 _).comp (M.aux_sym_8476 k), ⟨z, trivial, rfl⟩,
      (isAffineOpen_top _).image_of_isOpenImmersion _, (aux_surjective_lem_42 _).comp fun s =>
        ?_, ?_,
      fun F _ i P x hx hk p => ?_⟩
    · obtain ⟨n, p, -, e⟩ := M.aux_sym_1139 k s
      exact ⟨p, e⟩
    · rw [Scheme.Hom.image_top_eq_opensRange, aux_eq_lem_12673 M hα hj]
    · obtain ⟨hk', hx'⟩ := aux_sym_7565 hx k (hk ▸ one_ne_zero)
      obtain ⟨a, ha, h3, h4⟩ := h_step_27125 P hk'
      rw [← h3]
      refine ((le_of_ring_hom_lem_6 _ _).2 _).trans ((h4 p).trans ?_)
      exact congrArg (eval₂ _ · p) (funext fun l => by rw [hx' l, hk, one_mul, ha])

end AuxNs4304

end

namespace AuxNs4304

open NumberField CategoryTheory

theorem aux_lem_27156 : numberFieldDef_120 := by
  intro K _ A w ι _ c π hπ law
  have : Finite (IsLocalRing.ResidueField (aux_sym_5398 w)) := by
    rw [aux_sym_5398, ← w.valuationSubringAtPrime_eq_valuationSubring]
    exact .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal
      (w.valuationSubringAtPrime K)).toEquiv
  obtain ⟨G, j, h⟩ := aux_exists_lem_424 c (aux_sym_5398 w)
  obtain ⟨d, hd⟩ := h.aux_exists_lem_431 law
  obtain ⟨_, k⟩ := h.aux_exists_lem_555 hd
  exact ⟨Grp.mk G, h.proper, h.aux_lem_163 (h.local_ring_lem hπ law), k⟩

end AuxNs4304
