import Proofs.Scheme.SchemeSheafIdealMem
import Proofs.Scheme.SchemeSheafLocalRing

noncomputable section

open CategoryTheory AlgebraicGeometry aux_sym_5167.V.aux_sym_956 MvPolynomial

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3109

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem scheme_of_subalgebra_lem_3 (A : Subalgebra k K) :
    auxDef_704 (Spec.map (CommRingCat.ofHom A.val.toRingHom)) := by
  intro q
  refine (PrimeSpectrum.le_iff_specializes (R := A) _ _).mp ?_
  intro a ha
  have h0 : (A.val a : K) = 0 := by
    by_contra h
    exact ha (isUnit_iff_ne_zero.mpr h)
  have : a = 0 := Subtype.ext h0
  rw [this]
  exact q.asIdeal.zero_mem

theorem scheme_eq_of_subalgebra_lem (A : Subalgebra k K) (q : Spec (CommRingCat.of A)) (a : A) :
    schemeRingHomDef_15 (Spec.map (CommRingCat.ofHom A.val.toRingHom)) (scheme_of_subalgebra_lem_3 A) q
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = (a : K) := by
  have h1 : ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (scheme_of_subalgebra_lem_3 A q)).hom
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
      (Spec (CommRingCat.of A)).presheaf.germ ⊤
        ((Spec.map (CommRingCat.ofHom A.val.toRingHom)).base (aux_decl_903 K)) trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := by
    exact ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes
      (Spec (CommRingCat.of A)).presheaf (U := ⊤) trivial (scheme_of_subalgebra_lem_3 A q)) _
  have h2 := Scheme.Hom.germ_stalkMap_apply (Spec.map (CommRingCat.ofHom A.val.toRingHom)) ⊤
    (aux_decl_903 K) trivial ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
  have h3 : (Spec.map (CommRingCat.ofHom A.val.toRingHom)).app ⊤
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv (A.val a) :=
    (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom A.val.toRingHom)) a).symm
  have h4 := ConcreteCategory.congr_hom
    (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of K) (x := aux_decl_903 K)) (A.val a)
  simp only [schemeRingHomDef_15, RingHom.comp_apply, CommRingCat.hom_comp]
  rw [h1, h2, h3]
  erw [← h4, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  exact IsLocalization.lift_eq _ _

theorem eq_of_scheme_lem_166 {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) (hη : auxDef_704 η)
    (U : X.Opens) (s : Γ(X, U)) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    schemeRingHomDef_15 η hη x (X.presheaf.germ U x hx s) = schemeRingHomDef_15 η hη y (X.presheaf.germ U y hy s) := by
  have key : ∀ z (hz : z ∈ U), (X.presheaf.stalkSpecializes (hη z)).hom (X.presheaf.germ U z hz s)
      = X.presheaf.germ U (η.base (aux_decl_903 K)) ((hη z).mem_open U.isOpen hz) s := fun z hz =>
    ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes X.presheaf hz (hη z)) s
  simp only [schemeRingHomDef_15, RingHom.comp_apply, CommRingCat.hom_comp, key]

theorem of_scheme_lem_212 {X X' : Scheme.{0}} (π : X' ⟶ X) {η : Spec (CommRingCat.of K) ⟶ X}
    {η' : Spec (CommRingCat.of K) ⟶ X'} (hη : auxDef_704 η) (aux_sym_600 : auxDef_704 η') (h : η' ≫ π = η)
    (V : X.Opens) (s : Γ(X, V)) (x' : X') (hx : π.base x' ∈ V) :
    schemeRingHomDef_15 η' aux_sym_600 x' (X'.presheaf.germ (π ⁻¹ᵁ V) x' hx (π.app V s)) =
      schemeRingHomDef_15 η hη (π.base x') (X.presheaf.germ V (π.base x') hx s) := by
  rw [← Scheme.Hom.germ_stalkMap_apply, eq_of_scheme_lem_279 π hη aux_sym_600 h]

theorem aeval_eq_of_mvpoly_lem_180 {σ : Type} (x : σ → K) (c : σ) {p : MvPolynomial σ k} {d : ℕ}
    (hp : p.IsHomogeneous d) : aeval (fun i => x i / x c) p = aeval x p / x c ^ d := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.sum_div, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have aux_sym_8921 : (m.sum fun _ e => e) = d := by
    have := hp (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [mul_div_assoc]
  congr 1
  simp only [Finsupp.prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← aux_sym_8921]
  rfl

theorem aeval_mem_of_mvpoly_lem_60 (Y : AuxNs400 k K) (c : Fin (Y.M + 1)) {p : MvPolynomial (Fin (Y.M + 1)) k}
    {d : ℕ} (hp : p.IsHomogeneous d) : aeval Y.x p / Y.x c ^ d ∈ Y.aux_sym_7565 c := by
  rw [← aeval_eq_of_mvpoly_lem_180 _ _ hp, AuxNs400.aux_sym_7565, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p, rfl⟩

theorem of_scheme_lem_470 {Y : AuxNs400 k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X} (hι : schemeAlgHomDef_12 Y f η ι)
    (b : Fin (Y.M + 1)) : QuasiCompact (ι b) := by
  have hO : ∀ c, IsOpenImmersion (ι c) := fun c => (hι.1 c).1
  refine @HasAffineProperty.of_iSup_eq_top _ _
    AlgebraicGeometry.instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat _ _
    (ι b) _ (fun c => (⟨(ι c).opensRange, isAffineOpen_opensRange _⟩ : X.affineOpens)) ?_ ?_
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨c, q, hq⟩ := hι.2.1 x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨c, q, hq⟩
  · intro c
    refine isCompact_iff_compactSpace.mp ?_
    have hs : ((ι b ⁻¹ᵁ (ι c).opensRange : (Spec (CommRingCat.of (Y.aux_sym_7565 b))).Opens) :
        Set (Spec (CommRingCat.of (Y.aux_sym_7565 b)))) =
        (PrimeSpectrum.basicOpen (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.aux_sym_7565 b) :
          Set (PrimeSpectrum (Y.aux_sym_7565 b))) :=
      Set.ext fun q => hι.2.2 b c q
    have hc := PrimeSpectrum.isCompact_basicOpen
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.aux_sym_7565 b)
    rw [← hs] at hc
    exact hc

def aux_sym_8349 (Y : AuxNs400 k K) (c : Fin (Y.M + 1)) {p : MvPolynomial (Fin (Y.M + 1)) k} {d : ℕ}
    (hp : p.IsHomogeneous d) : Y.aux_sym_7565 c :=
  ⟨aeval Y.x p / Y.x c ^ d, aeval_mem_of_mvpoly_lem_60 Y c hp⟩

def schemeSheafMvpolyDef (Y : AuxNs400 k K) (c : Fin (Y.M + 1)) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d) :
    (Spec (CommRingCat.of (Y.aux_sym_7565 c))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop ((Ideal.span (Set.range fun l => aux_sym_8349 Y c (hg l))).map
    (Scheme.ΓSpecIso (CommRingCat.of (Y.aux_sym_7565 c))).inv.hom)

section AuxNs6103

variable {Y : AuxNs400 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
  {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X}
  [∀ b, IsOpenImmersion (ι b)]

theorem aux_mem_lem_809 (hι : schemeAlgHomDef_12 Y f η ι) (c : Fin (Y.M + 1)) :
    η.base (aux_decl_903 K) ∈ (ι c) ''ᵁ ⊤ := by
  rw [← (hι.1 c).2.2]
  exact ⟨_, trivial, rfl⟩

theorem scheme_mem_of_mvpoly_lem (hι : schemeAlgHomDef_12 Y f η ι) (hη : auxDef_704 η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (b c : Fin (Y.M + 1)) (l : Fin s) (H : IsAffineOpen ((ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤))) :
    (ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.aux_sym_7565 c))).inv (aux_sym_8349 Y c (hg l)))) ∈
      (schemeSheafMvpolyDef Y b hg).ideal ⟨_, H⟩ := by
  set t : Y.aux_sym_7565 b := ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ with ht
  have h_step_32225 : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ (Spec (CommRingCat.of (Y.aux_sym_7565 b))).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.aux_sym_7565 b))).inv t) := by
    intro q hq
    rw [basicOpen_eq_of_affine]
    obtain ⟨q', -, hq'⟩ := hq
    exact (hι.2.2 b c q).mp ⟨q', hq'⟩
  have hu : IsUnit ((Spec (CommRingCat.of (Y.aux_sym_7565 b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.aux_sym_7565 b))).inv t)) := by
    have h0 := RingedSpace.isUnit_res_basicOpen (Spec (CommRingCat.of (Y.aux_sym_7565 b))).toRingedSpace
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.aux_sym_7565 b))).inv t)
    have h1 := h0.map ((Spec (CommRingCat.of (Y.aux_sym_7565 b))).presheaf.map (homOfLE h_step_32225).op).hom
    convert h1 using 1
    exact (ConcreteCategory.congr_hom ((Spec (CommRingCat.of (Y.aux_sym_7565 b))).presheaf.map_comp _ _)
      _)
  obtain ⟨u, hu⟩ := hu
  have aux_sym_2439 : (Spec.map (CommRingCat.ofHom (Y.aux_sym_7565 b).val.toRingHom)).base (aux_decl_903 K) ∈
      (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) := by
    have e : (ι b).base ((Spec.map (CommRingCat.ofHom (Y.aux_sym_7565 b).val.toRingHom)).base (aux_decl_903 K)) =
        η.base (aux_decl_903 K) := by
      rw [← (hι.1 b).2.2]
      rfl
    change (ι b).base _ ∈ (ι c) ''ᵁ ⊤
    rw [e]
    exact aux_mem_lem_809 hι c
  have aux_sym_1386 : (ι c).base ((Spec.map (CommRingCat.ofHom (Y.aux_sym_7565 c).val.toRingHom)).base (aux_decl_903 K)) ∈
      (ι c) ''ᵁ ⊤ := ⟨_, trivial, rfl⟩
  have h_step_33486 : ∀ a : Y.aux_sym_7565 b, schemeRingHomDef_15 _ (scheme_of_subalgebra_lem_3 (Y.aux_sym_7565 b)) _
      ((Spec (CommRingCat.of (Y.aux_sym_7565 b))).presheaf.germ _ _ aux_sym_2439
        ((Spec (CommRingCat.of (Y.aux_sym_7565 b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of (Y.aux_sym_7565 b))).inv a))) = (a : K) := fun a => by
    rw [TopCat.Presheaf.germ_res_apply]
    exact scheme_eq_of_subalgebra_lem _ _ a
  have aux_sym_7407 : schemeRingHomDef_15 _ (scheme_of_subalgebra_lem_3 (Y.aux_sym_7565 b)) _
      ((Spec (CommRingCat.of (Y.aux_sym_7565 b))).presheaf.germ _ _ aux_sym_2439 u.inv) =
      (Y.x c / Y.x b)⁻¹ := by
    have h1 := congrArg (fun z => schemeRingHomDef_15 _ (scheme_of_subalgebra_lem_3 (Y.aux_sym_7565 b)) _
      ((Spec (CommRingCat.of (Y.aux_sym_7565 b))).presheaf.germ _ _ aux_sym_2439 z)) u.val_inv
    simp only [map_mul, map_one, hu, h_step_33486 t] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have aux_sym_4233 : schemeRingHomDef_15 _ (scheme_of_subalgebra_lem_3 (Y.aux_sym_7565 b)) _
      ((Spec (CommRingCat.of (Y.aux_sym_7565 b))).presheaf.germ _ _ aux_sym_2439
        ((ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
          ((Scheme.ΓSpecIso (CommRingCat.of (Y.aux_sym_7565 c))).inv (aux_sym_8349 Y c (hg l)))))) =
      aeval Y.x (g l) / Y.x c ^ d := by
    refine (of_scheme_lem_212 (ι b) hη (scheme_of_subalgebra_lem_3 (Y.aux_sym_7565 b)) (hι.1 b).2.2 _ _ _ aux_sym_2439).trans ?_
    refine (eq_of_scheme_lem_166 η hη _ _ aux_sym_2439 aux_sym_1386).trans ?_
    refine (of_scheme_lem_212 (ι c) hη (scheme_of_subalgebra_lem_3 (Y.aux_sym_7565 c)) (hι.1 c).2.2 _ _ _
      aux_sym_1386).symm.trans ?_
    rw [Scheme.Hom.appIso_inv_app_apply]
    erw [TopCat.Presheaf.germ_res_apply]
    exact scheme_eq_of_subalgebra_lem _ _ _
  have key : (ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.aux_sym_7565 c))).inv (aux_sym_8349 Y c (hg l)))) =
      (Spec (CommRingCat.of (Y.aux_sym_7565 b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of (Y.aux_sym_7565 b))).inv (aux_sym_8349 Y b (hg l))) *
        u.inv ^ d := by
    apply (injective_of_scheme_lem _ (scheme_of_subalgebra_lem_3 (Y.aux_sym_7565 b)) _).comp
      (germ_injective_of_isIntegral _ _ aux_sym_2439)
    simp only [Function.comp_apply, map_mul, map_pow]
    rw [aux_sym_4233, h_step_33486, aux_sym_7407]
    have hb := Y.x_ne b
    have hc := Y.x_ne c
    simp only [aux_sym_8349, inv_div, div_pow]
    field_simp
  rw [key, schemeSheafMvpolyDef, Scheme.IdealSheafData.ofIdealTop_ideal]
  exact Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)))

theorem aux_lem_13442 (hι : schemeAlgHomDef_12 Y f η ι) (b c : Fin (Y.M + 1)) :
    IsAffineOpen ((ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤)) := by
  have e : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) = (Spec (CommRingCat.of (Y.aux_sym_7565 b))).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.aux_sym_7565 b))).inv
        ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩) := by
    rw [basicOpen_eq_of_affine]
    ext q
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨q', -, hq'⟩ := h
      exact (hι.2.2 b c q).mp ⟨q', hq'⟩
    · obtain ⟨q', hq'⟩ := (hι.2.2 b c q).mpr h
      exact ⟨q', trivial, hq'⟩
  rw [e]
  exact (isAffineOpen_top _).basicOpen _

variable (ι) in
def sheafMvpolyIInfDef {s d : ℕ} {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k}
    (hg : ∀ l, (g l).IsHomogeneous d) : X.IdealSheafData :=
  ⨅ b, (schemeSheafMvpolyDef Y b hg).map (ι b)

theorem comap_eq_of_mvpoly_lem (hι : schemeAlgHomDef_12 Y f η ι) (hη : auxDef_704 η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (c : Fin (Y.M + 1)) : (sheafMvpolyIInfDef ι hg).comap (ι c) = schemeSheafMvpolyDef Y c hg := by
  apply le_antisymm
  · exact (Scheme.IdealSheafData.comap_mono (ι c) (iInf_le _ c)).trans
      (Scheme.IdealSheafData.comap_map_le _ _)
  · apply Scheme.IdealSheafData.le_of_isAffine
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, schemeSheafMvpolyDef,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap,
      Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    rw [sheafMvpolyIInfDef, Scheme.IdealSheafData.ideal_iInf, iInf_apply, Ideal.mem_iInf]
    intro b
    have := of_scheme_lem_470 hι b
    rw [Scheme.IdealSheafData.ideal_map _ _ _ (aux_lem_13442 hι b c), Ideal.mem_comap]
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
    exact scheme_mem_of_mvpoly_lem hι hη hg b c l _

theorem ideal_aeval_eq_of_scheme_lem (hι : schemeAlgHomDef_12 Y f η ι) (hη : auxDef_704 η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (c : Fin (Y.M + 1)) (q : Spec (CommRingCat.of (Y.aux_sym_7565 c))) :
    ∃ e : Fin s → X.presheaf.stalk ((ι c).base q),
      (∀ l, schemeRingHomDef_15 η hη _ (e l) = aeval Y.x (g l) / Y.x c ^ d) ∧
        sheafIdealDef (sheafMvpolyIInfDef ι hg) ((ι c).base q) = Ideal.span (Set.range e) := by
  have hψ : Function.Bijective ((ι c).stalkMap q).hom :=
    ConcreteCategory.bijective_of_isIso ((ι c).stalkMap q)
  let aux_sym_7778 : Fin s → (Spec (CommRingCat.of (Y.aux_sym_7565 c))).presheaf.stalk q := fun l =>
    (Spec (CommRingCat.of (Y.aux_sym_7565 c))).presheaf.germ ⊤ q trivial
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.aux_sym_7565 c))).inv (aux_sym_8349 Y c (hg l)))
  have hinv : ∀ l, ((ι c).stalkMap q).hom ((inv ((ι c).stalkMap q)).hom (aux_sym_7778 l)) = aux_sym_7778 l :=
    fun l => by rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]
  refine ⟨fun l => (inv ((ι c).stalkMap q)).hom (aux_sym_7778 l), fun l => ?_, ?_⟩
  · rw [← eq_of_scheme_lem_279 (ι c) hη (scheme_of_subalgebra_lem_3 (Y.aux_sym_7565 c)) (hι.1 c).2.2 q, hinv]
    exact scheme_eq_of_subalgebra_lem _ _ _
  · have h1 := comap_of_scheme_sheaf_lem_79 (ι c) (sheafMvpolyIInfDef ι hg) q
    rw [comap_eq_of_mvpoly_lem hι hη hg c,
      eq_of_scheme_sheaf_lem_296 (schemeSheafMvpolyDef Y c hg) ⟨⊤, isAffineOpen_top _⟩ (x := q) trivial,
      schemeSheafMvpolyDef, Scheme.IdealSheafData.ofIdealTop_ideal] at h1
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
      Ideal.map_span, ← Set.range_comp] at h1
    rw [← Ideal.comap_map_of_bijective _ hψ (I := Ideal.span (Set.range _)), Ideal.map_span,
      ← Set.range_comp]
    have hcomp : (((ι c).stalkMap q).hom ∘ fun l => (inv ((ι c).stalkMap q)).hom (aux_sym_7778 l)) =
        aux_sym_7778 := funext hinv
    rw [hcomp]
    have h2 : Ideal.span (Set.range aux_sym_7778) = Ideal.map ((ι c).stalkMap q).hom
        (sheafIdealDef (sheafMvpolyIInfDef ι hg) ((ι c).base q)) := by
      rw [← h1]
      rfl
    rw [h2, Ideal.comap_map_of_bijective _ hψ]

end AuxNs6103

theorem sheaf_ideal_eq_of_scheme_lem {Y : AuxNs400 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X}
    (hι : schemeAlgHomDef_12 Y f η ι) (hη : auxDef_704 η) {s d : ℕ} (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k)
    (hg : ∀ l, (g l).IsHomogeneous d) : ∃ J : X.IdealSheafData, ∀ (x : X) (c : Fin (Y.M + 1))
      (q : PrimeSpectrum (Y.aux_sym_7565 c)), (ι c).base q = x → ∃ e : Fin s → X.presheaf.stalk x,
        (∀ l, schemeRingHomDef_15 η hη x (e l) = aeval Y.x (g l) / Y.x c ^ d) ∧
          sheafIdealDef J x = Ideal.span (Set.range e) := by
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι.1 b).1
  refine ⟨sheafMvpolyIInfDef ι hg, fun x c q hx => ?_⟩
  subst hx
  exact ideal_aeval_eq_of_scheme_lem hι hη hg c q

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3109
