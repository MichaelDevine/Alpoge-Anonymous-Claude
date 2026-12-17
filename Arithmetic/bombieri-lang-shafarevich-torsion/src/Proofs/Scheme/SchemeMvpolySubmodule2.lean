import Proofs.Scheme.SchemeMvpolyIdeal2
import Proofs.General.AuxModule4

namespace AuxNs4304

open SchemeGaloisNs CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : AuxStruct297} {A : AuxNs4256 K} {ι : Type} {c : AuxNs6103 A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

section
variable {S R : Type} [CommRing S] [CommRing R]

noncomputable def aux_sym_7374 (k : ι) (n : ℕ) (p : MvPolynomial ι S) : MvPolynomial ι S :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X k ^ (n - d) * homogeneousComponent d p

theorem aux_lem_19354 (k : ι) {n : ℕ} {p : MvPolynomial ι S} (h : p.totalDegree < n) :
    (aux_sym_7374 k n p).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have := Finset.mem_range.1 hd
  have h₁ := (isHomogeneous_X_pow (R := S) k (n - d)).mul (homogeneousComponent_isHomogeneous d p)
  rwa [Nat.sub_add_cancel (by omega)] at h₁

theorem eval_eq_of_mvpoly_ring_hom_lem_5 (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 1) (n : ℕ) (p : MvPolynomial ι S) :
    eval₂ e x (aux_sym_7374 k n p) = eval₂ e x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [aux_sym_7374, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, hx, one_pow, one_mul]

theorem eval_eq_zero_of_mvpoly_ring_hom_lem_5 (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 0) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.totalDegree < n) : eval₂ e x (aux_sym_7374 k n p) = 0 := by
  rw [aux_sym_7374, eval₂_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have := Finset.mem_range.1 hd
  rw [eval₂_mul, eval₂_pow, eval₂_X, hx, zero_pow (by omega), zero_mul]

theorem eval_eq_of_ring_hom_lem_6 (e : S →+* R) {n : ℕ} {p : MvPolynomial ι S} (h : p.IsHomogeneous n) (a : R)
    (x : ι → R) : eval₂ e (fun i => a * x i) p = a ^ n * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h.degree_eq_sum_deg_support hm]
  ring

variable {Y : Scheme.{0}} (g : Y ⟶ Spec (.of S)) {U : Y.Opens}

theorem eq_of_scheme_lem_27 {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : ev P U s = aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 h s :=
  aux_sym_1701.SchemeMvpolyNs6.aux_sym_4299 h s

noncomputable def aux_sym_391 (U : Y.Opens) : S →+* Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of S)).inv ≫ g.appLE ⊤ U le_top).hom

theorem aux_eq_lem_7462 (hU : IsAffineOpen U) : hU.fromSpec ≫ g = schemeRingHomDef_27 (aux_sym_391 g U) := by
  rw [← (isAffineOpen_top _).SpecMap_appLE_fromSpec g hU le_top, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp]
  rfl

theorem eq_of_scheme_ring_hom_lem_4 {P : Spec (.of R) ⟶ Y} (hP : ⊤ ≤ P ⁻¹ᵁ U) {e : S →+* R} (he : P ≫ g = schemeRingHomDef_27 e) (a : S) :
    ev P U (aux_sym_391 g U a) = e a :=
  (aux_sym_1701.SchemeMvpolyNs3.aux_eq_lem_6503 hP g (U := ⊤) le_top _).trans (he ▸ aux_sym_1701.SchemeMvpolyNs3.aux_sym_5272 e a)

theorem aux_lem_1356 {y : Y} (hy : y ∈ U) {a : S} (ha : a ∉ (g y).asIdeal) :
    IsUnit (Y.presheaf.germ U y hy (aux_sym_391 g U a)) := by
  rw [← Scheme.mem_basicOpen]
  refine (Scheme.basicOpen_appLE g U ⊤ le_top ((Scheme.ΓSpecIso (.of S)).inv a)).ge ?_
  rw [basicOpen_eq_of_affine]
  exact ⟨hy, ha⟩

theorem ideal_of_ring_hom_lem_2 (σ : S →+* R) (I : Ideal S) (h : (I.map σ).IsRadical) :
    IsReduced (pullback (schemeRingHomDef_27 σ) (schemeRingHomDef_27 (Ideal.Quotient.mk I))) := by
  let := σ.toAlgebra
  have : _root_.IsReduced (R ⧸ I.map (algebraMap S R)) := (Ideal.isRadical_iff_quotient_reduced _).1 h
  have : _root_.IsReduced (R ⊗[S] (S ⧸ I)) :=
    isReduced_of_injective _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).symm.injective
  exact isReduced_of_isOpenImmersion (pullbackSpecIso S R (S ⧸ I)).hom

theorem ideal_lem_26 (I : Ideal S)
    (h : ∀ y : Y, ∃ U, y ∈ U ∧ IsAffineOpen U ∧ (I.map (aux_sym_391 g U)).IsRadical) :
    IsReduced (pullback g (schemeRingHomDef_27 (Ideal.Quotient.mk I))) := by
  choose U hy hU h using h
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers Y (fun y => Spec Γ(Y, U y)) (fun y => (hU y).fromSpec) fun y =>
    ⟨y, show y ∈ Set.range (hU y).fromSpec from (hU y).range_fromSpec ▸ hy y⟩
  refine (IsReduced.iff_of_openCover _ (Scheme.Pullback.openCoverOfLeft 𝒰 g _)).2 fun y => ?_
  change IsReduced (pullback ((hU y).fromSpec ≫ g) _)
  rw [aux_eq_lem_7462]
  exact ideal_of_ring_hom_lem_2 _ I (h y)

end

theorem AuxNs3603.aux_lem_7 (h : AuxNs3603 c G j) {F : Type} [Field F] {i : K →+* F} (P : aux_sym_3628 A i) :
    (P.aux_decl_92 ≫ j) ≫ G.hom = schemeRingHomDef_27 (i.comp O.subtype) := by
  rw [Category.assoc, h.aux_sym_7162.w, ← Category.assoc, show P.aux_decl_92 ≫ A.X.hom = schemeRingHomDef_27 i from Over.w P.hom,
    ← Spec.map_comp]
  rfl

theorem AuxNs3603.aeval_of_mvpoly_lem_16 (h : AuxNs3603 c G j) {U : G.left.Opens} {k : ι}
    {φ : MvPolynomial ι O →+* Γ(G.left, U)} (hφ : ∀ (F : Type) [Field F] (i : K →+* F) (P : aux_sym_3628 A i) x,
      c.AuxNs2941 P.aux_decl_92 x → x k = 1 → ∀ p, ev (P.aux_decl_92 ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p)
    {p q : MvPolynomial ι O} {π : O} {m n : ℕ} (hm : m ≠ 0) (hp : p.totalDegree < n) (hq : q.totalDegree < n * m)
    (e : φ p ^ m = aux_sym_391 G.hom U π * φ q) (P : AuxStruct92 A) (y : ι → aux_sym_4014) (hy : c.AuxNs2941 P.aux_decl_92 y) :
    aeval y (map O.subtype (aux_sym_7374 k n p ^ m - C π * aux_sym_7374 k (n * m) q)) = 0 := by
  rw [aeval_def, eval₂_map]
  by_cases hk : y k = 0
  · rw [eval₂_sub, eval₂_pow, eval₂_mul, eval_eq_zero_of_mvpoly_ring_hom_lem_5 _ hk hp, eval_eq_zero_of_mvpoly_ring_hom_lem_5 _ hk hq,
      zero_pow hm, mul_zero, sub_zero]
  obtain ⟨l, hl, hu, hy⟩ := hy
  have hx : c.AuxNs2941 P.aux_decl_92 fun i => (y k)⁻¹ * y i :=
    ⟨l, hl, (inv_ne_zero hk).isUnit.mul hu, fun i => by rw [mul_assoc, ← hy]⟩
  have h₁ := hφ _ _ P _ hx (inv_mul_cancel₀ hk)
  have hP : ⊤ ≤ (P.aux_decl_92 ≫ j) ⁻¹ᵁ U := by
    by_contra hP
    have := h₁ 1
    rw [ev, dite_eq_right hP, eval₂_one] at this
    exact zero_ne_one this
  have h₂ := congrArg (aux_sym_1701.SchemeMvpolyNs6.aux_sym_9821 hP) e
  rw [map_pow, map_mul, ← eq_of_scheme_lem_27, ← eq_of_scheme_lem_27, ← eq_of_scheme_lem_27, h₁, h₁,
    eq_of_scheme_ring_hom_lem_4 _ hP (h.aux_lem_7 P)] at h₂
  have h₃ := eval_eq_of_ring_hom_lem_6 ((algebraMap K aux_sym_4014).comp O.subtype)
    (((aux_lem_19354 k hp).pow m).sub ((aux_lem_19354 k hq).C_mul π)) (y k)⁻¹ y
  rw [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, eval_eq_of_mvpoly_ring_hom_lem_5 _ (by exact inv_mul_cancel₀ hk),
    eval_eq_of_mvpoly_ring_hom_lem_5 _ (by exact inv_mul_cancel₀ hk), h₂, sub_self] at h₃
  exact (mul_eq_zero.1 h₃.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hk))

theorem AuxNs3603.local_ring_lem [IsDiscreteValuationRing O] (h : AuxNs3603 c G j) {π : O.toSubring}
    (hπ : Irreducible π) (law : localRingAlgHomSubringDef c O.toSubring π) :
    IsReduced (pullback G.hom (schemeRingHomDef_27 (IsLocalRing.residue O))) := by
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
  let P : aux_sym_3628 A (algebraMap K F) := Additive.ofMul η
  let ψ : Γ(G.left, U) →+* R := (G.left.presheaf.germ U y hy ≫ e.hom).hom
  have hP : P.aux_decl_92 ≫ j = schemeRingHomDef_27 (R.subtype.comp ψ) ≫ hU.fromSpec := by
    refine hη.symm.trans ?_
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    rfl
  obtain ⟨h₁, h₂⟩ : ⊤ ≤ (P.aux_decl_92 ≫ j) ⁻¹ᵁ U ∧ ∀ s, ev (P.aux_decl_92 ≫ j) U s = R.subtype.comp ψ s :=
    hP ▸ aux_sym_1701.SchemeMvpolyNs6.aux_lem_12156 hU (R.subtype.comp ψ)
  have h₃ : ⊤ ≤ P.aux_decl_92 ⁻¹ᵁ c.domain k := hk ▸ h₁
  obtain ⟨x, h₄, hx⟩ : ∃ x, x k = 1 ∧ c.AuxNs2941 P.aux_decl_92 x := by
    have h₄ : ev P.aux_decl_92 (c.domain k) (c.ratio k k) = 1 := by rw [c.aux_sym_6992, eq_of_scheme_lem_27 h₃, map_one]
    exact ⟨fun i => ev P.aux_decl_92 (c.domain k) (c.ratio k i), h₄, k, h₃, by simp only [h₄, isUnit_one],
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
  have hr := (law F R hR).reduced _ _ _ m (aux_lem_19354 k hp) (aux_lem_19354 k hq)
    (h.aeval_of_mvpoly_lem_16 aux_sym_398 hm₀ hp hq ht) P _ hx hg
  have h₇ := (h₂ _).symm.trans (eq_of_scheme_ring_hom_lem_4 G.hom h₁ (h.aux_lem_7 P) π)
  have h₈ := (eval_eq_of_mvpoly_ring_hom_lem_5 _ h₄ (p.totalDegree + q.totalDegree + 1) p).trans
    ((h₅ p).symm.trans (h₂ _))
  have h₉ : algebraMap K F π ≠ 0 := (map_ne_zero _).2 fun h₀ => hπ.ne_zero (Subtype.ext h₀)
  have hd : ψ (aux_sym_391 G.hom U π) ∣ ψ (φ p) :=
    ⟨⟨_, hr⟩, Subtype.ext (h₈.symm.trans ((mul_div_cancel₀ _ h₉).symm.trans (congrArg₂ (· * ·) h₇.symm rfl)))⟩
  exact (map_dvd_iff e.commRingCatIsoToRingEquiv).1 hd

end AuxNs4304
