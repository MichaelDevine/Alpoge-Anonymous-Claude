import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936PolyEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme64
import Reductions.MatrixLinear.SchemesCurvesNs936IdealMem226
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

universe u

section h_step_hyp_47244

variable {B A : Type u} [CommRing B] [CommRing A]

def IsIdealAbsIdealIffPred (f g : B →+* A) (J : Ideal A) : Set B := {b | f b - g b ∈ J}

theorem schemes_curves_iff_of_ideal_lem (f g : B →+* A) (J : Ideal A) (b : B) :
    b ∈ IsIdealAbsIdealIffPred f g J ↔ f b - g b ∈ J := Iff.rfl

private theorem schemes_curves_mem_of_ideal_lem_62 (f g : B →+* A) (J : Ideal A) :
    (1 : B) ∈ IsIdealAbsIdealIffPred f g J := by
  show f 1 - g 1 ∈ J
  rw [map_one, map_one, sub_self]
  exact J.zero_mem

private theorem schemes_curves_mem_of_ideal_lem_8 (f g : B →+* A) (J : Ideal A) :
    (0 : B) ∈ IsIdealAbsIdealIffPred f g J := by
  show f 0 - g 0 ∈ J
  rw [map_zero, map_zero, sub_self]
  exact J.zero_mem

private theorem schemes_curves_mem_of_ideal_lem_28 (f g : B →+* A) (J : Ideal A) {x y : B}
    (hx : x ∈ IsIdealAbsIdealIffPred f g J) (hy : y ∈ IsIdealAbsIdealIffPred f g J) : x + y ∈ IsIdealAbsIdealIffPred f g J := by
  show f (x + y) - g (x + y) ∈ J
  rw [map_add, map_add]
  have hrw : f x + f y - (g x + g y) = (f x - g x) + (f y - g y) := by ring
  rw [hrw]
  exact J.add_mem hx hy

private theorem schemes_curves_mem_of_ideal_lem_110 (f g : B →+* A) (J : Ideal A) {x : B}
    (hx : x ∈ IsIdealAbsIdealIffPred f g J) : -x ∈ IsIdealAbsIdealIffPred f g J := by
  show f (-x) - g (-x) ∈ J
  rw [map_neg, map_neg]
  have hrw : -f x - -g x = -(f x - g x) := by ring
  rw [hrw]
  exact J.neg_mem hx

private theorem schemes_curves_mem_of_ideal_lem_22 (f g : B →+* A) (J : Ideal A) {x y : B}
    (hx : x ∈ IsIdealAbsIdealIffPred f g J) (hy : y ∈ IsIdealAbsIdealIffPred f g J) : x * y ∈ IsIdealAbsIdealIffPred f g J := by
  show f (x * y) - g (x * y) ∈ J
  rw [map_mul, map_mul]
  have hrw : f x * f y - g x * g y = f x * (f y - g y) + (f x - g x) * g y := by ring
  rw [hrw]
  exact J.add_mem (J.mul_mem_left _ hy) (J.mul_mem_right _ hx)

def idealDef_204 (f g : B →+* A) (J : Ideal A) : Subring B where
  carrier := IsIdealAbsIdealIffPred f g J
  one_mem' := schemes_curves_mem_of_ideal_lem_62 f g J
  zero_mem' := schemes_curves_mem_of_ideal_lem_8 f g J
  add_mem' := schemes_curves_mem_of_ideal_lem_28 f g J
  neg_mem' := schemes_curves_mem_of_ideal_lem_110 f g J
  mul_mem' := schemes_curves_mem_of_ideal_lem_22 f g J

theorem schemes_curves_mem_of_ideal_lem_38 (f g : B →+* A) (J : Ideal A) (S : Set B)
    (hS : Subring.closure S = ⊤) (hmem : ∀ b ∈ S, f b - g b ∈ J) (b : B) :
    f b - g b ∈ J := by
  have hsub : Subring.closure S ≤ idealDef_204 f g J :=
    Subring.closure_le.mpr (fun x hx => hmem x hx)
  rw [hS] at hsub
  exact hsub (Subring.mem_top b)

end h_step_hyp_47244

private theorem schemes_curves_eq_lem_4086 {M : Type u} [CommRing M] (x c : M) : x = x * c ^ 0 := by ring

private theorem schemes_curves_eq_lem_2530 {M : Type u} [CommRing M] (x y c : M) :
    x * c + y * c = (x + y) * c := by ring

private theorem schemes_curves_eq_zero_lem_122 {M : Type u} [CommRing M] (x : M) : x - x = 0 := by ring

private theorem schemes_curves_eq_lem_1396 {M : Type u} [CommMonoid M] {S : Submonoid M}
    (x y d : M) (hd : d ∈ S) (h : x = d * y) :
    Localization.mk x ⟨d, hd⟩ = Localization.mk y (1 : ↥S) := by
  rw [Localization.mk_eq_mk_iff]
  refine Localization.r_of_eq ?_
  simp [h]

section IsAbsExistsPred186

variable {R : Type u} [CommRing R]

private theorem schemes_curves_eq_of_ideal_lem_498 (I : Ideal R) (a : I) (t : R) :
    HomogeneousLocalization.val (idealDef_158 I a t)
      = Localization.mk (↑(idealBijIdealDef I t) : ↥(reesAlgebra I))
          (1 : ↥(Submonoid.powers (polyIdealIdealDef I a))) := by
  rw [schemes_curves_eq_of_ideal_lem_404]
  rfl

private theorem schemes_curves_eq_of_ideal_lem_12 (I : Ideal R) (a : I)
    (z : HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) :
    ∃ (n : ℕ) (r : R), r ∈ I ^ n ∧
      z * idealDef_158 I a (a : R) ^ n = idealDef_158 I a r := by
  obtain ⟨m, hm⟩ := HomogeneousLocalization.den_mem z
  have hden : HomogeneousLocalization.den z = polyIdealIdealDef I a ^ m := hm.symm
  have h_poly_hyp_28 : ((HomogeneousLocalization.den z : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial m ((a : R) ^ m) := by
    rw [hden, SubmonoidClass.coe_pow, poly_eq_of_ideal_lem_4, Polynomial.monomial_pow, one_mul]
  have deriv_coeff_nat_deg_le_lem_6 : (idealDef_158 I a) ((a : R) ^ m) = (idealDef_158 I a) (a : R) ^ m :=
    map_pow (idealDef_158 I a) (a : R) m
  by_cases IsPolyCoeffNatDegLePred6 : HomogeneousLocalization.deg z = m
  · have hnum : HomogeneousLocalization.num z ∈ polySubmoduleIdealDef I m := by
      rw [← IsPolyCoeffNatDegLePred6]
      exact HomogeneousLocalization.num_mem_deg z
    obtain ⟨s, hs, hseq⟩ :=
      (poly_iff_of_ideal_lem I m (HomogeneousLocalization.num z)).mp hnum
    refine ⟨m, s, hs, ?_⟩
    have key : (HomogeneousLocalization.num z)
          * (↑(idealBijIdealDef I ((a : R) ^ m)) : ↥(reesAlgebra I))
        = (HomogeneousLocalization.den z) * (↑(idealBijIdealDef I s) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, hseq, h_poly_hyp_28, poly_eq_of_ideal_lem_10]
      rw [mul_comm (Polynomial.monomial m s) (Polynomial.C ((a : R) ^ m)),
        Polynomial.C_mul_monomial,
        mul_comm (Polynomial.monomial m ((a : R) ^ m)) (Polynomial.C s),
        Polynomial.C_mul_monomial, mul_comm ((a : R) ^ m) s]
    rw [← deriv_coeff_nat_deg_le_lem_6]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (polyIdealIdealDef I a))
    rw [HomogeneousLocalization.val_mul, schemes_curves_eq_of_ideal_lem_498, schemes_curves_eq_of_ideal_lem_498,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul, mul_one]
    exact schemes_curves_eq_lem_1396 _ _ _ _ key
  · have witt_subspace_eq_zero_lem_174 : (a : R) ^ m = 0 := by
      have h1 := (coeff_iff_of_ideal_lem I (HomogeneousLocalization.deg z)
        (HomogeneousLocalization.den z)).mp (HomogeneousLocalization.den_mem_deg z) m
        (fun h => IsPolyCoeffNatDegLePred6 h.symm)
      rw [h_poly_hyp_28] at h1
      simpa using h1
    refine ⟨m, 0, Ideal.zero_mem _, ?_⟩
    rw [← deriv_coeff_nat_deg_le_lem_6, witt_subspace_eq_zero_lem_174, map_zero]
    exact mul_zero z

private theorem schemes_curves_exists_of_ideal_lem_34 (I : Ideal R) (a : I) (n : ℕ) :
    ∀ r ∈ I ^ n, ∃ w ∈ Subring.closure
        (Set.range ⇑(idealDef_158 I a) ∪ Set.range (idealDef_84 I a)),
      idealDef_158 I a r = w * idealDef_158 I a (a : R) ^ n := by
  induction n with
  | zero =>
    intro r _
    refine ⟨idealDef_158 I a r, Subring.subset_closure (Or.inl ⟨r, rfl⟩), ?_⟩
    exact schemes_curves_eq_lem_4086 (M := HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) _ _
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro s hs b hb
      obtain ⟨w, hw, h_eq_hyp_9176⟩ := ih s hs
      have h_ne_zero_hyp_1932 : idealDef_158 I a b
          = idealDef_84 I a ⟨b, hb⟩ * idealDef_158 I a (a : R) :=
        schemes_curves_eq_of_ideal_lem_294 I a ⟨b, hb⟩
      refine ⟨w * idealDef_84 I a ⟨b, hb⟩,
        Subring.mul_mem _ hw (Subring.subset_closure (Or.inr ⟨⟨b, hb⟩, rfl⟩)), ?_⟩
      rw [map_mul, h_eq_hyp_9176, h_ne_zero_hyp_1932]
      ring
    · rintro x y ⟨core_arithmetic_eq_lem_9530, hwx, hx⟩ ⟨wittSubspaceDef_1018, hwy, hy⟩
      refine ⟨core_arithmetic_eq_lem_9530 + wittSubspaceDef_1018, Subring.add_mem _ hwx hwy, ?_⟩
      rw [map_add, hx, hy]
      exact schemes_curves_eq_lem_2530 core_arithmetic_eq_lem_9530 wittSubspaceDef_1018 _

theorem schemes_curves_eq_of_ideal_lem_528 (I : Ideal R) (a : I) :
    Subring.closure
        (Set.range ⇑(idealDef_158 I a) ∪ Set.range (idealDef_84 I a)) = ⊤ := by
  rw [Subring.eq_top_iff']
  intro z
  obtain ⟨n, r, hr, hz⟩ := schemes_curves_eq_of_ideal_lem_12 I a z
  obtain ⟨w, hw, h_eq_hyp_9176⟩ := schemes_curves_exists_of_ideal_lem_34 I a n r hr
  have e1 : (z - w) * idealDef_158 I a (a : R) ^ n
      = z * idealDef_158 I a (a : R) ^ n - w * idealDef_158 I a (a : R) ^ n :=
    sub_mul z w _
  have h0 : (z - w) * idealDef_158 I a (a : R) ^ n = 0 := by
    rw [e1, hz, ← h_eq_hyp_9176]
    exact schemes_curves_eq_zero_lem_122
      (M := HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) _
  have hnzd : idealDef_158 I a (a : R) ^ n
      ∈ nonZeroDivisors (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) :=
    pow_mem (schemes_curves_mem_of_ideal_lem_76 I a) n
  have hzw : z - w = 0 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  have hzeq : z = w := sub_eq_zero.mp hzw
  rw [hzeq]
  exact hw

theorem schemes_curves_mem_of_ideal_lem_66 {A : Type u} [CommRing A] (I : Ideal R) (a : I)
    (φ φ' : HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a) →+* A)
    (σ σ' : R →+* A) (𝔟 : Ideal A)
    (hφ : ∀ r : R, φ (idealDef_158 I a r) = σ r)
    (hφ' : ∀ r : R, φ' (idealDef_158 I a r) = σ' r)
    (h_integral_hyp_50 : ∀ r : R, σ r - σ' r ∈ Ideal.span {σ (a : R)} * 𝔟)
    (hnzd : σ (a : R) ∈ nonZeroDivisors A)
    (u : A) (hu : σ' (a : R) = u * σ (a : R)) (b : I) :
    φ (idealDef_84 I a b) - φ' (idealDef_84 I a b) ∈ 𝔟 := by
  obtain ⟨c, hc, h_step_hyp_5924⟩ := Ideal.mem_span_singleton_mul.mp (h_integral_hyp_50 (a : R))
  obtain ⟨d, hd, h_step_hyp_20430⟩ := Ideal.mem_span_singleton_mul.mp (h_integral_hyp_50 (b : R))
  have matrix_linear_le_lem_796 : (1 : A) - u ∈ 𝔟 := by
    have h1 : σ (a : R) - σ' (a : R) = σ (a : R) * c := h_step_hyp_5924.symm
    rw [hu] at h1
    have h0 : ((1 : A) - u - c) * σ (a : R) = 0 := by linear_combination h1
    have h2 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
    have h3 : (1 : A) - u = c := by linear_combination h2
    rw [h3]
    exact hc
  have hb1 : σ (b : R) = φ (idealDef_84 I a b) * σ (a : R) := by
    rw [← hφ (b : R), ← hφ (a : R), ← map_mul, schemes_curves_eq_of_ideal_lem_294 I a b]
  have hb2 : σ' (b : R) = φ' (idealDef_84 I a b) * σ' (a : R) := by
    rw [← hφ' (b : R), ← hφ' (a : R), ← map_mul, schemes_curves_eq_of_ideal_lem_294 I a b]
  have h2 : σ (b : R) - σ' (b : R) = σ (a : R) * d := h_step_hyp_20430.symm
  rw [hb1, hb2, hu] at h2
  have h0 : (φ (idealDef_84 I a b) - u * φ' (idealDef_84 I a b) - d) * σ (a : R) = 0 := by
    linear_combination h2
  have h3 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  have hfin : φ (idealDef_84 I a b) - φ' (idealDef_84 I a b)
      = d - (1 - u) * φ' (idealDef_84 I a b) := by linear_combination h3
  rw [hfin]
  exact 𝔟.sub_mem hd (𝔟.mul_mem_right _ matrix_linear_le_lem_796)

end IsAbsExistsPred186

section Geometry

variable {R : Type u} [CommRing R]

private theorem scheme_eq_lem_276 {A : Type u} [CommRing A] {Z W : Scheme.{u}} (p : Z ⟶ W)
    (ρ : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) (V' : Z.Opens)
    (hle : V' ≤ (Opens.map p.base).obj V) (r : A) :
    schemeDef_64 (p ≫ ρ) V' r
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE p V V' hle)) (schemeDef_64 ρ V r) := by
  rw [scheme_eq_lem_78, scheme_eq_lem_78]
  conv_rhs => rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

private theorem schemes_curves_mem_of_ideal_scheme_lem_2 {W : Scheme.{u}} (𝔞 : W.IdealSheafData) (V : W.affineOpens)
    (x : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hx : (CommRingCat.Hom.hom (Scheme.Hom.app 𝔞.subschemeι (V : W.Opens))) x = 0) :
    x ∈ 𝔞.ideal V := by
  rw [Scheme.IdealSheafData.subschemeι_app 𝔞 V, CommRingCat.comp_apply] at hx
  have h2 := congrArg (CommRingCat.Hom.hom (𝔞.subschemeObjIso V).hom) hx
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id] at h2
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h2

private theorem scheme_eq_zero_of_ideal_lem {W : Scheme.{u}} (𝔞 : W.IdealSheafData)
    (V : W.affineOpens) {x : ↥(W.presheaf.obj (Opposite.op (V : W.Opens)))}
    (hx : x ∈ 𝔞.ideal V) :
    (CommRingCat.Hom.hom (Scheme.Hom.app 𝔞.subschemeι (V : W.Opens))) x = 0 := by
  rw [Scheme.IdealSheafData.subschemeι_app 𝔞 V, CommRingCat.comp_apply]
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]

private theorem schemes_curves_eq_of_scheme_lem_662 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : (⊤ : X.Opens) ≤ (Opens.map f.base).obj ⊤) :
    Scheme.Hom.appLE f ⊤ ⊤ e = Scheme.Hom.appTop f :=
  Scheme.Hom.appLE_eq_app (f := f)

private theorem schemes_curves_eq_of_scheme_lem_354 {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g)
    (U : Y.Opens) (V : X.Opens) (e : V ≤ (Opens.map f.base).obj U)
    (e' : V ≤ (Opens.map g.base).obj U) :
    Scheme.Hom.appLE f U V e = Scheme.Hom.appLE g U V e' := by
  subst hfg
  rfl

theorem schemes_curves_mem_of_ideal_scheme_lem_64 {A : Type u} [CommRing A] {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of A)) (𝔞 : W.IdealSheafData)
    (h_step_hyp_48690 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (V : W.affineOpens) (r : A) :
    schemeDef_64 ρ (V : W.Opens) r - schemeDef_64 ρ' (V : W.Opens) r ∈ 𝔞.ideal V := by
  apply schemes_curves_mem_of_ideal_scheme_lem_2
  have h1 : schemeDef_64 (𝔞.subschemeι ≫ ρ)
        ((Opens.map 𝔞.subschemeι.base).obj (V : W.Opens)) r
      = schemeDef_64 (𝔞.subschemeι ≫ ρ')
        ((Opens.map 𝔞.subschemeι.base).obj (V : W.Opens)) r := by
    rw [h_step_hyp_48690]
  rw [scheme_eq_lem_276 𝔞.subschemeι ρ (V : W.Opens) _ le_rfl r,
    scheme_eq_lem_276 𝔞.subschemeι ρ' (V : W.Opens) _ le_rfl r] at h1
  rw [Scheme.Hom.app_eq_appLE, map_sub, h1]
  exact sub_self _

private theorem scheme_prop_of_ideal_lem_14 (I : Ideal R) {W : Scheme.{u}} (k : W ⟶ idealSchemeIdealDef_6 I) (a : I)
    {T : Scheme.{u}} (p : T ⟶ W) (V : W.Opens)
    (hk : V ≤ (Opens.map k.base).obj
      ((Scheme.Hom.opensFunctor (idealDef_34 I a)).obj ⊤))
    (hψ : (⊤ : T.Opens) ≤ (Opens.map p.base).obj V)
    (hrange : Set.range ⇑(p ≫ k).base ⊆ Set.range ⇑(idealDef_34 I a).base)
    (z : HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) :
    (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (IsOpenImmersion.lift (idealDef_34 I a) (p ≫ k) hrange)))
      ((CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)))).inv) z)
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE p V ⊤ hψ))
          (idealSchemeDef_74 I k a V hk z) := by
  have h_step_hyp_24538 : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)))).Opens)
      ≤ (Opens.map (idealDef_34 I a).base).obj
        ((Scheme.Hom.opensFunctor (idealDef_34 I a)).obj ⊤) :=
    fun x _ => ⟨x, trivial, rfl⟩
  have h_step_hyp_7254 : (CommRingCat.Hom.hom (Scheme.Hom.appLE (idealDef_34 I a)
        ((Scheme.Hom.opensFunctor (idealDef_34 I a)).obj ⊤) ⊤ h_step_hyp_24538))
        ((CommRingCat.Hom.hom (idealDef_298 I a).hom) z)
      = (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)))).inv) z := by
    rw [scheme_eq_of_ideal_lem_2, ← CommRingCat.comp_apply,
      show Scheme.Hom.appLE (idealDef_34 I a)
          ((Scheme.Hom.opensFunctor (idealDef_34 I a)).obj ⊤) ⊤ h_step_hyp_24538
        = (Scheme.Hom.appIso (idealDef_34 I a) ⊤).hom from
          (Scheme.Hom.appIso_hom' (idealDef_34 I a) ⊤).symm,
      Iso.inv_hom_id, CommRingCat.id_apply]
  have hlift := IsOpenImmersion.lift_fac (idealDef_34 I a) (p ≫ k) hrange
  have h_step_hyp_52172 : (⊤ : T.Opens)
      ≤ (Opens.map (IsOpenImmersion.lift (idealDef_34 I a) (p ≫ k) hrange).base).obj ⊤ := by
    simp
  have h_eq_hyp_1326 : Scheme.Hom.appLE (idealDef_34 I a)
        ((Scheme.Hom.opensFunctor (idealDef_34 I a)).obj ⊤) ⊤ h_step_hyp_24538
        ≫ Scheme.Hom.appLE (IsOpenImmersion.lift (idealDef_34 I a) (p ≫ k) hrange) ⊤ ⊤ h_step_hyp_52172
      = Scheme.Hom.appLE k ((Scheme.Hom.opensFunctor (idealDef_34 I a)).obj ⊤) V hk
        ≫ Scheme.Hom.appLE p V ⊤ hψ := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact schemes_curves_eq_of_scheme_lem_354 hlift _ _ _ _
  rw [schemes_curves_eq_of_scheme_lem_662 _ h_step_hyp_52172] at h_eq_hyp_1326
  have happ := congrArg (fun m : _ ⟶ _ =>
      (CommRingCat.Hom.hom m) ((CommRingCat.Hom.hom (idealDef_298 I a).hom) z)) h_eq_hyp_1326
  simp only [CommRingCat.comp_apply] at happ
  rw [h_step_hyp_7254, ← schemes_curves_eq_of_ideal_scheme_lem_436] at happ
  exact happ

theorem schemes_curves_prop_of_ideal_scheme_lem_524 (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ idealSchemeIdealDef_6 I) (a : I) (𝔟 : W.IdealSheafData) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (idealDef_34 I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (idealDef_34 I a)).obj ⊤))
    (h_integral_hyp_50 : ∀ z : HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a),
      idealSchemeDef_74 I h a (V : W.Opens) hV z - idealSchemeDef_74 I h' a (V : W.Opens) hV' z
        ∈ 𝔟.ideal V) :
    Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι ≫ h
      = Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι ≫ h' := by
  rw [← Category.assoc, ← Category.assoc]
  have hψ : (⊤ : (Scheme.Opens.toScheme
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).Opens)
      ≤ (Opens.map (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
            ≫ 𝔟.subschemeι).base).obj (V : W.Opens) := by
    intro x _
    simp
  have hι : (⊤ : (Scheme.Opens.toScheme
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).Opens)
      ≤ (Opens.map (Scheme.Opens.ι
          ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).base).obj
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) := by
    intro x _
    simp
  have hrange : ∀ (k : W ⟶ idealSchemeIdealDef_6 I),
      (V : W.Opens) ≤ (Opens.map k.base).obj
        ((Scheme.Hom.opensFunctor (idealDef_34 I a)).obj ⊤) →
      Set.range ⇑((Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
          ≫ 𝔟.subschemeι) ≫ k).base ⊆ Set.range ⇑(idealDef_34 I a).base := by
    intro k hk
    rintro y ⟨x, rfl⟩
    have h3 : k.base (𝔟.subschemeι.base x.1)
        ∈ Scheme.Hom.opensRange (idealDef_34 I a) := by
      rw [← Scheme.Hom.image_top_eq_opensRange]
      exact hk x.2
    obtain ⟨q, hq⟩ := h3
    exact ⟨q, hq⟩
  have h_step_hyp_14332 : ∀ x ∈ 𝔟.ideal V,
      (CommRingCat.Hom.hom (Scheme.Hom.appLE
        (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι)
        (V : W.Opens) ⊤ hψ)) x = 0 := by
    intro x hx
    have hcomp : Scheme.Hom.appLE 𝔟.subschemeι (V : W.Opens)
          ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) le_rfl
        ≫ Scheme.Hom.appLE (Scheme.Opens.ι
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)))
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ⊤ hι
        = Scheme.Hom.appLE (Scheme.Opens.ι
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι)
            (V : W.Opens) ⊤ hψ := by
      rw [Scheme.Hom.appLE_comp_appLE]
    have h2 := congrArg (fun m : _ ⟶ _ => (CommRingCat.Hom.hom m) x) hcomp
    simp only [CommRingCat.comp_apply] at h2
    rw [Scheme.Hom.appLE_eq_app, scheme_eq_zero_of_ideal_lem 𝔟 V hx, map_zero] at h2
    exact h2.symm
  have happ : Scheme.Hom.appTop (IsOpenImmersion.lift (idealDef_34 I a) _ (hrange h hV))
      = Scheme.Hom.appTop (IsOpenImmersion.lift (idealDef_34 I a) _ (hrange h' hV')) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    have hy : (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)))).inv)
        ((CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)))).hom) y) = y := by
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
    obtain ⟨z, rfl⟩ : ∃ z, (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
        (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)))).inv) z = y :=
      ⟨_, hy⟩
    rw [scheme_prop_of_ideal_lem_14 I h a (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
        ≫ 𝔟.subschemeι) (V : W.Opens) hV hψ (hrange h hV) z,
      scheme_prop_of_ideal_lem_14 I h' a (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
        ≫ 𝔟.subschemeι) (V : W.Opens) hV' hψ (hrange h' hV') z]
    have hz := h_step_hyp_14332 _ (h_integral_hyp_50 z)
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have hfin : IsOpenImmersion.lift (idealDef_34 I a) _ (hrange h hV)
      = IsOpenImmersion.lift (idealDef_34 I a) _ (hrange h' hV') := by
    have hcomp : IsOpenImmersion.lift (idealDef_34 I a) _ (hrange h hV)
          ≫ (Spec (CommRingCat.of
              (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)))).toSpecΓ
        = IsOpenImmersion.lift (idealDef_34 I a) _ (hrange h' hV')
          ≫ (Spec (CommRingCat.of
              (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)))).toSpecΓ := by
      rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, happ]
    exact (cancel_mono _).mp hcomp
  rw [← IsOpenImmersion.lift_fac (idealDef_34 I a) _ (hrange h hV),
    ← IsOpenImmersion.lift_fac (idealDef_34 I a) _ (hrange h' hV'), hfin]

private theorem ideal_mem_of_scheme_lem_16 (I : Ideal R) {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 h_ideal_hyp_32 : W.IdealSheafData) (V : W.affineOpens)
    (h_step_hyp_48690 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (hfac : (idealSchemeIdealDef_16 I).comap ρ * h_ideal_hyp_32 = 𝔞)
    (s : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (h_mem_hyp_2074 : ((idealSchemeIdealDef_16 I).comap ρ).ideal V = Ideal.span {s})
    (r : R) :
    schemeDef_64 ρ (V : W.Opens) r - schemeDef_64 ρ' (V : W.Opens) r
      ∈ Ideal.span {s} * h_ideal_hyp_32.ideal V := by
  have h1 := schemes_curves_mem_of_ideal_scheme_lem_64 ρ ρ' 𝔞 h_step_hyp_48690 V r
  rw [← hfac] at h1
  rw [← h_mem_hyp_2074]
  exact h1

private theorem schemes_curves_prop_of_ideal_scheme_lem_460 (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ idealSchemeIdealDef_6 I) (h_ideal_hyp_32 : W.IdealSheafData) (a : I) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (idealDef_34 I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (idealDef_34 I a)).obj ⊤))
    (hnzd : schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (u : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hu : schemeDef_64 (h' ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R)
      = u * schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R))
    (h_integral_hyp_50 : ∀ r : R, schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) r
        - schemeDef_64 (h' ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) r
      ∈ Ideal.span {schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R)}
          * h_ideal_hyp_32.ideal V)
    (z : HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) :
    idealSchemeDef_74 I h a (V : W.Opens) hV z - idealSchemeDef_74 I h' a (V : W.Opens) hV' z
      ∈ h_ideal_hyp_32.ideal V := by
  refine schemes_curves_mem_of_ideal_lem_38 (idealSchemeDef_74 I h a (V : W.Opens) hV)
    (idealSchemeDef_74 I h' a (V : W.Opens) hV') (h_ideal_hyp_32.ideal V)
    (Set.range ⇑(idealDef_158 I a) ∪ Set.range (idealDef_84 I a))
    (schemes_curves_eq_of_ideal_lem_528 I a) ?_ z
  rintro b (⟨r, rfl⟩ | ⟨matrix_linear_eq_lem_4104, rfl⟩)
  · rw [schemes_curves_eq_of_ideal_scheme_lem_406, schemes_curves_eq_of_ideal_scheme_lem_406]
    exact (Ideal.mem_inf.mp (Ideal.mul_le_inf (h_integral_hyp_50 r))).2
  · exact schemes_curves_mem_of_ideal_lem_66 I a (idealSchemeDef_74 I h a (V : W.Opens) hV)
      (idealSchemeDef_74 I h' a (V : W.Opens) hV')
      (schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens))
      (schemeDef_64 (h' ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens)) (h_ideal_hyp_32.ideal V)
      (schemes_curves_eq_of_ideal_scheme_lem_406 I h a (V : W.Opens) hV)
      (schemes_curves_eq_of_ideal_scheme_lem_406 I h' a (V : W.Opens) hV')
      h_integral_hyp_50 hnzd u hu matrix_linear_eq_lem_4104

theorem schemes_curves_prop_of_ideal_scheme_lem_274 (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ idealSchemeIdealDef_6 I) (𝔞 h_ideal_hyp_32 : W.IdealSheafData) (a : I) (V : W.affineOpens)
    (h_step_hyp_48690 : 𝔞.subschemeι ≫ (h ≫ SchemesCurvesNs310.idealDef_60 I)
      = 𝔞.subschemeι ≫ (h' ≫ SchemesCurvesNs310.idealDef_60 I))
    (analyticMatrixDef : (idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I)
      = (idealSchemeIdealDef_16 I).comap (h' ≫ SchemesCurvesNs310.idealDef_60 I))
    (hfac : (idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I) * h_ideal_hyp_32 = 𝔞)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (idealDef_34 I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (idealDef_34 I a)).obj ⊤))
    (hnzd : schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (h_mem_hyp_2074 : ((idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I)).ideal V
      = Ideal.span {schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R)}) :
    Scheme.Opens.ι ((Opens.map h_ideal_hyp_32.subschemeι.base).obj (V : W.Opens)) ≫ h_ideal_hyp_32.subschemeι ≫ h
      = Scheme.Opens.ι ((Opens.map h_ideal_hyp_32.subschemeι.base).obj (V : W.Opens)) ≫ h_ideal_hyp_32.subschemeι ≫ h' := by
  have hmem : schemeDef_64 (h' ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R)
      ∈ Ideal.span {schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R)} := by
    rw [← h_mem_hyp_2074, analyticMatrixDef, ideal_eq_of_scheme_lem_48 I h' a V hV']
    exact Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hmem
  refine schemes_curves_prop_of_ideal_scheme_lem_524 I h h' a h_ideal_hyp_32 V hV hV' (fun z => ?_)
  refine schemes_curves_prop_of_ideal_scheme_lem_460 I h h' h_ideal_hyp_32 a V hV hV' hnzd u hu.symm (fun r => ?_) z
  exact ideal_mem_of_scheme_lem_16 I (h ≫ SchemesCurvesNs310.idealDef_60 I) (h' ≫ SchemesCurvesNs310.idealDef_60 I) 𝔞 h_ideal_hyp_32 V
    h_step_hyp_48690 hfac (schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R)) h_mem_hyp_2074 r

theorem schemes_curves_prop_of_ideal_scheme_lem_406 (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ idealSchemeIdealDef_6 I) (𝔞 h_ideal_hyp_32 : W.IdealSheafData)
    (h_step_hyp_48690 : 𝔞.subschemeι ≫ (h ≫ SchemesCurvesNs310.idealDef_60 I)
      = 𝔞.subschemeι ≫ (h' ≫ SchemesCurvesNs310.idealDef_60 I))
    (analyticMatrixDef : (idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I)
      = (idealSchemeIdealDef_16 I).comap (h' ≫ SchemesCurvesNs310.idealDef_60 I))
    (h_step_hyp_53988 : SchemesCurvesNs714 ((idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I)))
    (hfac : (idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I) * h_ideal_hyp_32 = 𝔞)
    (w : ↥W) :
    ∃ (a : I) (V V' : W.affineOpens),
      w ∈ (V : W.Opens) ∧
      (Opens.map h_ideal_hyp_32.subschemeι.base).obj (V' : W.Opens)
        = (Opens.map h_ideal_hyp_32.subschemeι.base).obj (V : W.Opens) ∧
      (V' : W.Opens) ≤ (Opens.map h.base).obj
        ((Scheme.Hom.opensFunctor (idealDef_34 I a)).obj ⊤) ∧
      (V' : W.Opens) ≤ (Opens.map h'.base).obj
        ((Scheme.Hom.opensFunctor (idealDef_34 I a)).obj ⊤) ∧
      schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V' : W.Opens) (a : R)
        ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V' : W.Opens))) ∧
      ((idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I)).ideal V'
        = Ideal.span {schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V' : W.Opens) (a : R)} := by
  obtain ⟨a, V, hwV, h_step_hyp_45380, h_step_hyp_61346⟩ := schemes_curves_exists_of_ideal_scheme_lem_12 I h h_step_hyp_53988 w
  have h_step_hyp_40112 : ((idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I)).ideal V
      = Ideal.span {schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R)} :=
    ideal_eq_of_scheme_lem_48 I h a V h_step_hyp_45380
  have hsub := schemes_curves_mem_of_ideal_scheme_lem_64 (h ≫ SchemesCurvesNs310.idealDef_60 I)
    (h' ≫ SchemesCurvesNs310.idealDef_60 I) 𝔞 h_step_hyp_48690 V (a : R)
  have hmul : ((idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I) * h_ideal_hyp_32).ideal V
      = ((idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I)).ideal V * h_ideal_hyp_32.ideal V := rfl
  rw [← hfac, hmul, h_step_hyp_40112] at hsub
  obtain ⟨c, hc, h_step_hyp_13646⟩ := Ideal.mem_span_singleton_mul.mp hsub
  set f : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))) := 1 - c with h_step_hyp_24744
  have hf'' : schemeDef_64 (h' ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R)
      = schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R) * f := by
    rw [h_step_hyp_24744]
    linear_combination h_step_hyp_13646
  have hle : W.basicOpen f ≤ (V : W.Opens) := W.basicOpen_le f
  have h_step_hyp_45892 : IsAffineOpen (W.basicOpen f) := V.2.basicOpen f
  have h_le_hyp_9704 : W.basicOpen f ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (idealDef_34 I a)).obj ⊤) := le_trans hle h_step_hyp_45380
  have mvpoly_poly_submodule_exists_lem_6 : ((idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I)).ideal
        ⟨W.basicOpen f, h_step_hyp_45892⟩
      = Ideal.span {schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen f) (a : R)} :=
    ideal_eq_of_scheme_lem_48 I h a ⟨W.basicOpen f, h_step_hyp_45892⟩ h_le_hyp_9704
  have h_step_hyp_14920 : schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen f) (a : R)
      = (CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op))
          (schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R)) :=
    schemes_curves_eq_of_scheme_lem_1188 (h ≫ SchemesCurvesNs310.idealDef_60 I) hle (a : R)
  have h_step_hyp_25048 : schemeDef_64 (h' ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen f) (a : R)
      = (CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op))
          (schemeDef_64 (h' ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R)) :=
    schemes_curves_eq_of_scheme_lem_1188 (h' ≫ SchemesCurvesNs310.idealDef_60 I) hle (a : R)
  have hloc : IsLocalization.Away f ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) :=
    V.2.isLocalization_basicOpen f
  have hunit : IsUnit ((CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op)) f) :=
    IsLocalization.map_units
      (S := ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))))
      (M := Submonoid.powers f) ⟨f, Submonoid.mem_powers f⟩
  have h_step_hyp_15956 : algebraMap ↥(W.presheaf.obj (Opposite.op (V : W.Opens)))
        ↥(W.presheaf.obj (Opposite.op (W.basicOpen f)))
        (schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R))
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) := by
    have hcomap := IsLocalization.nonZeroDivisors_le_comap (M := Submonoid.powers f)
      (S := ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))))
    exact hcomap h_step_hyp_61346
  have h_step_hyp_39912 : schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen f) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) := by
    rw [h_step_hyp_14920]
    exact h_step_hyp_15956
  have h_step_hyp_56248 : SchemesCurvesNs714
      ((idealSchemeIdealDef_16 I).comap (h' ≫ SchemesCurvesNs310.idealDef_60 I)) := by
    rw [← analyticMatrixDef]
    exact h_step_hyp_53988
  have h_step_hyp_5000 : ((idealSchemeIdealDef_16 I).comap (h' ≫ SchemesCurvesNs310.idealDef_60 I)).ideal
        ⟨W.basicOpen f, h_step_hyp_45892⟩
      = Ideal.span {schemeDef_64 (h' ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen f) (a : R)} := by
    rw [← analyticMatrixDef, mvpoly_poly_submodule_exists_lem_6, h_step_hyp_14920, h_step_hyp_25048, hf'', map_mul]
    exact (Ideal.span_singleton_mul_right_unit hunit _).symm
  have hpre : (Opens.map h_ideal_hyp_32.subschemeι.base).obj (W.basicOpen f)
      = (Opens.map h_ideal_hyp_32.subschemeι.base).obj (V : W.Opens) := by
    rw [Scheme.preimage_basicOpen]
    have happ : (CategoryTheory.ConcreteCategory.hom
        (Scheme.Hom.app h_ideal_hyp_32.subschemeι (V : W.Opens))) f = 1 := by
      show (CommRingCat.Hom.hom (Scheme.Hom.app h_ideal_hyp_32.subschemeι (V : W.Opens))) f = 1
      rw [h_step_hyp_24744, map_sub, map_one, scheme_eq_zero_of_ideal_lem h_ideal_hyp_32 V hc, sub_zero]
    rw [happ, Scheme.basicOpen_one]
  refine ⟨a, V, ⟨W.basicOpen f, h_step_hyp_45892⟩, hwV, hpre, h_le_hyp_9704, ?_, h_step_hyp_39912, mvpoly_poly_submodule_exists_lem_6⟩
  intro x hx
  have h_eq_hyp_3558 := schemes_curves_mem_of_ideal_scheme_lem_28 I h' h_step_hyp_56248 x a
    ⟨⟨W.basicOpen f, h_step_hyp_45892⟩, hx, h_step_hyp_5000⟩
  rw [← Scheme.Hom.image_top_eq_opensRange] at h_eq_hyp_3558
  exact h_eq_hyp_3558

theorem schemes_curves_eq_of_ideal_scheme_lem_346 (I : Ideal R) {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 h_ideal_hyp_32 : W.IdealSheafData)
    (h h' : W ⟶ idealSchemeIdealDef_6 I)
    (h_step_hyp_48690 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (analyticMatrixDef : (idealSchemeIdealDef_16 I).comap ρ = (idealSchemeIdealDef_16 I).comap ρ')
    (h_step_hyp_53988 : SchemesCurvesNs714 ((idealSchemeIdealDef_16 I).comap ρ))
    (hfac : (idealSchemeIdealDef_16 I).comap ρ * h_ideal_hyp_32 = 𝔞)
    (hh : h ≫ SchemesCurvesNs310.idealDef_60 I = ρ)
    (hh' : h' ≫ SchemesCurvesNs310.idealDef_60 I = ρ') :
    h_ideal_hyp_32.subschemeι ≫ h = h_ideal_hyp_32.subschemeι ≫ h' := by
  subst hh
  subst hh'
  choose a V V' hw hpre h_ne_zero_hyp_820 h_step_hyp_7036 hn hs using
    schemes_curves_prop_of_ideal_scheme_lem_406 I h h' 𝔞 h_ideal_hyp_32 h_step_hyp_48690 analyticMatrixDef h_step_hyp_53988 hfac
  have hcov : ∀ z : ↥(h_ideal_hyp_32.subscheme), ∃ (w : ↥W)
      (y : ↥((Opens.map h_ideal_hyp_32.subschemeι.base).obj ((V w : W.Opens)))),
      (Scheme.Opens.ι ((Opens.map h_ideal_hyp_32.subschemeι.base).obj ((V w : W.Opens)))).base y = z := by
    intro z
    exact ⟨h_ideal_hyp_32.subschemeι.base z, ⟨z, hw (h_ideal_hyp_32.subschemeι.base z)⟩, rfl⟩
  refine Scheme.Cover.hom_ext
    (Scheme.Cover.mkOfCovers (↥W)
      (fun w => Scheme.Opens.toScheme
        ((Opens.map h_ideal_hyp_32.subschemeι.base).obj ((V w : W.Opens))))
      (fun w => Scheme.Opens.ι
        ((Opens.map h_ideal_hyp_32.subschemeι.base).obj ((V w : W.Opens)))) hcov) _ _ ?_
  intro w
  show Scheme.Opens.ι ((Opens.map h_ideal_hyp_32.subschemeι.base).obj ((V w : W.Opens)))
        ≫ (h_ideal_hyp_32.subschemeι ≫ h)
      = Scheme.Opens.ι ((Opens.map h_ideal_hyp_32.subschemeι.base).obj ((V w : W.Opens)))
        ≫ (h_ideal_hyp_32.subschemeι ≫ h')
  rw [← hpre w]
  exact schemes_curves_prop_of_ideal_scheme_lem_274 I h h' 𝔞 h_ideal_hyp_32 (a w) (V' w) h_step_hyp_48690 analyticMatrixDef hfac
    (h_ne_zero_hyp_820 w) (h_step_hyp_7036 w) (hn w) (hs w)

end Geometry

end SchemesCurvesNs936
