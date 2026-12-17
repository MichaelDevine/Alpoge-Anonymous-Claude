import Mathlib
import Reductions.Scheme.SchemePolyIdeal
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal12
import Reductions.Scheme.SchemeSheafPoly2
import Reductions.Polynomial.PolySubmoduleLinearMapMem
import Reductions.Scheme.SchemeSheafIdeal8

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

universe u

section h_step_41761

variable {B A : Type u} [CommRing B] [CommRing A]

def idealRingHomDef_4 (f g : B →+* A) (J : Ideal A) : Set B := {b | f b - g b ∈ J}

theorem iff_of_ideal_ring_hom_lem (f g : B →+* A) (J : Ideal A) (b : B) :
    b ∈ idealRingHomDef_4 f g J ↔ f b - g b ∈ J := Iff.rfl

private theorem mem_of_ideal_ring_hom_lem_8 (f g : B →+* A) (J : Ideal A) :
    (1 : B) ∈ idealRingHomDef_4 f g J := by
  show f 1 - g 1 ∈ J
  rw [map_one, map_one, sub_self]
  exact J.zero_mem

private theorem mem_of_ideal_ring_hom_lem_2 (f g : B →+* A) (J : Ideal A) :
    (0 : B) ∈ idealRingHomDef_4 f g J := by
  show f 0 - g 0 ∈ J
  rw [map_zero, map_zero, sub_self]
  exact J.zero_mem

private theorem mem_of_ideal_ring_hom_lem_4 (f g : B →+* A) (J : Ideal A) {x y : B}
    (hx : x ∈ idealRingHomDef_4 f g J) (hy : y ∈ idealRingHomDef_4 f g J) : x + y ∈ idealRingHomDef_4 f g J := by
  show f (x + y) - g (x + y) ∈ J
  rw [map_add, map_add]
  have hrw : f x + f y - (g x + g y) = (f x - g x) + (f y - g y) := by ring
  rw [hrw]
  exact J.add_mem hx hy

private theorem mem_of_ideal_ring_hom_lem_14 (f g : B →+* A) (J : Ideal A) {x : B}
    (hx : x ∈ idealRingHomDef_4 f g J) : -x ∈ idealRingHomDef_4 f g J := by
  show f (-x) - g (-x) ∈ J
  rw [map_neg, map_neg]
  have hrw : -f x - -g x = -(f x - g x) := by ring
  rw [hrw]
  exact J.neg_mem hx

private theorem mem_of_ideal_ring_hom_lem_3 (f g : B →+* A) (J : Ideal A) {x y : B}
    (hx : x ∈ idealRingHomDef_4 f g J) (hy : y ∈ idealRingHomDef_4 f g J) : x * y ∈ idealRingHomDef_4 f g J := by
  show f (x * y) - g (x * y) ∈ J
  rw [map_mul, map_mul]
  have hrw : f x * f y - g x * g y = f x * (f y - g y) + (f x - g x) * g y := by ring
  rw [hrw]
  exact J.add_mem (J.mul_mem_left _ hy) (J.mul_mem_right _ hx)

def idealRingHomSubringDef_5 (f g : B →+* A) (J : Ideal A) : Subring B where
  carrier := idealRingHomDef_4 f g J
  one_mem' := mem_of_ideal_ring_hom_lem_8 f g J
  zero_mem' := mem_of_ideal_ring_hom_lem_2 f g J
  add_mem' := mem_of_ideal_ring_hom_lem_4 f g J
  neg_mem' := mem_of_ideal_ring_hom_lem_14 f g J
  mul_mem' := mem_of_ideal_ring_hom_lem_3 f g J

theorem mem_of_ideal_ring_hom_lem_5 (f g : B →+* A) (J : Ideal A) (S : Set B)
    (hS : Subring.closure S = ⊤) (hmem : ∀ b ∈ S, f b - g b ∈ J) (b : B) :
    f b - g b ∈ J := by
  have hsub : Subring.closure S ≤ idealRingHomSubringDef_5 f g J :=
    Subring.closure_le.mpr (fun x hx => hmem x hx)
  rw [hS] at hsub
  exact hsub (Subring.mem_top b)

end h_step_41761

private theorem aux_eq_lem_16563 {M : Type u} [CommRing M] (x c : M) : x = x * c ^ 0 := by ring

private theorem aux_eq_lem_10270 {M : Type u} [CommRing M] (x y c : M) :
    x * c + y * c = (x + y) * c := by ring

private theorem aux_eq_zero_lem_1407 {M : Type u} [CommRing M] (x : M) : x - x = 0 := by ring

private theorem localization_eq_of_submonoid_lem_3 {M : Type u} [CommMonoid M] {S : Submonoid M}
    (x y d : M) (hd : d ∈ S) (h : x = d * y) :
    Localization.mk x ⟨d, hd⟩ = Localization.mk y (1 : ↥S) := by
  rw [Localization.mk_eq_mk_iff]
  refine Localization.r_of_eq ?_
  simp [h]

section auxDef_6737

variable {R : Type u} [CommRing R]

private theorem localization_submonoid_of_ideal_lem (I : Ideal R) (a : I) (t : R) :
    HomogeneousLocalization.val (ringHomDef_81 I a t)
      = Localization.mk (↑(idealRingHomDef_13 I t) : ↥(reesAlgebra I))
          (1 : ↥(Submonoid.powers (idealDef_40 I a))) := by
  rw [submonoid_of_ideal_lem]
  rfl

private theorem aux_eq_lem_790 (I : Ideal R) (a : I)
    (z : HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) :
    ∃ (n : ℕ) (r : R), r ∈ I ^ n ∧
      z * ringHomDef_81 I a (a : R) ^ n = ringHomDef_81 I a r := by
  obtain ⟨m, hm⟩ := HomogeneousLocalization.den_mem z
  have hden : HomogeneousLocalization.den z = idealDef_40 I a ^ m := hm.symm
  have h_step_18944 : ((HomogeneousLocalization.den z : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial m ((a : R) ^ m) := by
    rw [hden, SubmonoidClass.coe_pow, poly_eq_of_ideal_lem_2, Polynomial.monomial_pow, one_mul]
  have aux_sym_5406 : (ringHomDef_81 I a) ((a : R) ^ m) = (ringHomDef_81 I a) (a : R) ^ m :=
    map_pow (ringHomDef_81 I a) (a : R) m
  by_cases aux_sym_8921 : HomogeneousLocalization.deg z = m
  · have hnum : HomogeneousLocalization.num z ∈ polySubmoduleLinearMapDef I m := by
      rw [← aux_sym_8921]
      exact HomogeneousLocalization.num_mem_deg z
    obtain ⟨s, hs, hseq⟩ :=
      (poly_iff_of_ideal_lem I m (HomogeneousLocalization.num z)).mp hnum
    refine ⟨m, s, hs, ?_⟩
    have key : (HomogeneousLocalization.num z)
          * (↑(idealRingHomDef_13 I ((a : R) ^ m)) : ↥(reesAlgebra I))
        = (HomogeneousLocalization.den z) * (↑(idealRingHomDef_13 I s) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, hseq, h_step_18944, poly_eq_of_ideal_lem_5]
      rw [mul_comm (Polynomial.monomial m s) (Polynomial.C ((a : R) ^ m)),
        Polynomial.C_mul_monomial,
        mul_comm (Polynomial.monomial m ((a : R) ^ m)) (Polynomial.C s),
        Polynomial.C_mul_monomial, mul_comm ((a : R) ^ m) s]
    rw [← aux_sym_5406]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (idealDef_40 I a))
    rw [HomogeneousLocalization.val_mul, localization_submonoid_of_ideal_lem, localization_submonoid_of_ideal_lem,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul, mul_one]
    exact localization_eq_of_submonoid_lem_3 _ _ _ _ key
  · have aux_sym_6647 : (a : R) ^ m = 0 := by
      have h1 := (poly_coeff_iff_of_ideal_lem I (HomogeneousLocalization.deg z)
        (HomogeneousLocalization.den z)).mp (HomogeneousLocalization.den_mem_deg z) m
        (fun h => aux_sym_8921 h.symm)
      rw [h_step_18944] at h1
      simpa using h1
    refine ⟨m, 0, Ideal.zero_mem _, ?_⟩
    rw [← aux_sym_5406, aux_sym_6647, map_zero]
    exact mul_zero z

private theorem subring_eq_of_ideal_lem (I : Ideal R) (a : I) (n : ℕ) :
    ∀ r ∈ I ^ n, ∃ w ∈ Subring.closure
        (Set.range ⇑(ringHomDef_81 I a) ∪ Set.range (idealDef_32 I a)),
      ringHomDef_81 I a r = w * ringHomDef_81 I a (a : R) ^ n := by
  induction n with
  | zero =>
    intro r _
    refine ⟨ringHomDef_81 I a r, Subring.subset_closure (Or.inl ⟨r, rfl⟩), ?_⟩
    exact aux_eq_lem_16563 (M := HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) _ _
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro s hs b hb
      obtain ⟨w, hw, h_step_52580⟩ := ih s hs
      have h_step_51704 : ringHomDef_81 I a b
          = idealDef_32 I a ⟨b, hb⟩ * ringHomDef_81 I a (a : R) :=
        eq_of_ideal_lem_59 I a ⟨b, hb⟩
      refine ⟨w * idealDef_32 I a ⟨b, hb⟩,
        Subring.mul_mem _ hw (Subring.subset_closure (Or.inr ⟨⟨b, hb⟩, rfl⟩)), ?_⟩
      rw [map_mul, h_step_52580, h_step_51704]
      ring
    · rintro x y ⟨aux_sym_4220, hwx, hx⟩ ⟨aux_sym_10634, hwy, hy⟩
      refine ⟨aux_sym_4220 + aux_sym_10634, Subring.add_mem _ hwx hwy, ?_⟩
      rw [map_add, hx, hy]
      exact aux_eq_lem_10270 aux_sym_4220 aux_sym_10634 _

theorem subring_eq_of_ideal_lem_2 (I : Ideal R) (a : I) :
    Subring.closure
        (Set.range ⇑(ringHomDef_81 I a) ∪ Set.range (idealDef_32 I a)) = ⊤ := by
  rw [Subring.eq_top_iff']
  intro z
  obtain ⟨n, r, hr, hz⟩ := aux_eq_lem_790 I a z
  obtain ⟨w, hw, h_step_52580⟩ := subring_eq_of_ideal_lem I a n r hr
  have e1 : (z - w) * ringHomDef_81 I a (a : R) ^ n
      = z * ringHomDef_81 I a (a : R) ^ n - w * ringHomDef_81 I a (a : R) ^ n :=
    sub_mul z w _
  have h0 : (z - w) * ringHomDef_81 I a (a : R) ^ n = 0 := by
    rw [e1, hz, ← h_step_52580]
    exact aux_eq_zero_lem_1407
      (M := HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) _
  have hnzd : ringHomDef_81 I a (a : R) ^ n
      ∈ nonZeroDivisors (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) :=
    pow_mem (mem_of_ideal_lem_39 I a) n
  have hzw : z - w = 0 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  have hzeq : z = w := sub_eq_zero.mp hzw
  rw [hzeq]
  exact hw

theorem mem_of_ideal_ring_hom_lem_9 {A : Type u} [CommRing A] (I : Ideal R) (a : I)
    (φ φ' : HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a) →+* A)
    (σ σ' : R →+* A) (𝔟 : Ideal A)
    (hφ : ∀ r : R, φ (ringHomDef_81 I a r) = σ r)
    (hφ' : ∀ r : R, φ' (ringHomDef_81 I a r) = σ' r)
    (h_step_54194 : ∀ r : R, σ r - σ' r ∈ Ideal.span {σ (a : R)} * 𝔟)
    (hnzd : σ (a : R) ∈ nonZeroDivisors A)
    (u : A) (hu : σ' (a : R) = u * σ (a : R)) (b : I) :
    φ (idealDef_32 I a b) - φ' (idealDef_32 I a b) ∈ 𝔟 := by
  obtain ⟨c, hc, h_step_5187⟩ := Ideal.mem_span_singleton_mul.mp (h_step_54194 (a : R))
  obtain ⟨d, hd, h_step_18073⟩ := Ideal.mem_span_singleton_mul.mp (h_step_54194 (b : R))
  have aux_sym_3753 : (1 : A) - u ∈ 𝔟 := by
    have h1 : σ (a : R) - σ' (a : R) = σ (a : R) * c := h_step_5187.symm
    rw [hu] at h1
    have h0 : ((1 : A) - u - c) * σ (a : R) = 0 := by linear_combination h1
    have h2 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
    have h3 : (1 : A) - u = c := by linear_combination h2
    rw [h3]
    exact hc
  have hb1 : σ (b : R) = φ (idealDef_32 I a b) * σ (a : R) := by
    rw [← hφ (b : R), ← hφ (a : R), ← map_mul, eq_of_ideal_lem_59 I a b]
  have hb2 : σ' (b : R) = φ' (idealDef_32 I a b) * σ' (a : R) := by
    rw [← hφ' (b : R), ← hφ' (a : R), ← map_mul, eq_of_ideal_lem_59 I a b]
  have h2 : σ (b : R) - σ' (b : R) = σ (a : R) * d := h_step_18073.symm
  rw [hb1, hb2, hu] at h2
  have h0 : (φ (idealDef_32 I a b) - u * φ' (idealDef_32 I a b) - d) * σ (a : R) = 0 := by
    linear_combination h2
  have h3 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  have hfin : φ (idealDef_32 I a b) - φ' (idealDef_32 I a b)
      = d - (1 - u) * φ' (idealDef_32 I a b) := by linear_combination h3
  rw [hfin]
  exact 𝔟.sub_mem hd (𝔟.mul_mem_right _ aux_sym_3753)

end auxDef_6737

section Geometry

variable {R : Type u} [CommRing R]

private theorem scheme_eq_lem_73 {A : Type u} [CommRing A] {Z W : Scheme.{u}} (p : Z ⟶ W)
    (ρ : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) (V' : Z.Opens)
    (hle : V' ≤ (Opens.map p.base).obj V) (r : A) :
    schemeRingHomDef_10 (p ≫ ρ) V' r
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE p V V' hle)) (schemeRingHomDef_10 ρ V r) := by
  rw [scheme_lem_29, scheme_lem_29]
  conv_rhs => rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

private theorem mem_of_scheme_sheaf_lem {W : Scheme.{u}} (𝔞 : W.IdealSheafData) (V : W.affineOpens)
    (x : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hx : (CommRingCat.Hom.hom (Scheme.Hom.app 𝔞.subschemeι (V : W.Opens))) x = 0) :
    x ∈ 𝔞.ideal V := by
  rw [Scheme.IdealSheafData.subschemeι_app 𝔞 V, CommRingCat.comp_apply] at hx
  have h2 := congrArg (CommRingCat.Hom.hom (𝔞.subschemeObjIso V).hom) hx
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id] at h2
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h2

private theorem scheme_eq_zero_of_sheaf_lem {W : Scheme.{u}} (𝔞 : W.IdealSheafData)
    (V : W.affineOpens) {x : ↥(W.presheaf.obj (Opposite.op (V : W.Opens)))}
    (hx : x ∈ 𝔞.ideal V) :
    (CommRingCat.Hom.hom (Scheme.Hom.app 𝔞.subschemeι (V : W.Opens))) x = 0 := by
  rw [Scheme.IdealSheafData.subschemeι_app 𝔞 V, CommRingCat.comp_apply]
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]

private theorem eq_of_scheme_lem_310 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : (⊤ : X.Opens) ≤ (Opens.map f.base).obj ⊤) :
    Scheme.Hom.appLE f ⊤ ⊤ e = Scheme.Hom.appTop f :=
  Scheme.Hom.appLE_eq_app (f := f)

private theorem eq_of_scheme_lem_167 {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g)
    (U : Y.Opens) (V : X.Opens) (e : V ≤ (Opens.map f.base).obj U)
    (e' : V ≤ (Opens.map g.base).obj U) :
    Scheme.Hom.appLE f U V e = Scheme.Hom.appLE g U V e' := by
  subst hfg
  rfl

theorem mem_of_scheme_sheaf_lem_40 {A : Type u} [CommRing A] {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of A)) (𝔞 : W.IdealSheafData)
    (h_step_43093 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (V : W.affineOpens) (r : A) :
    schemeRingHomDef_10 ρ (V : W.Opens) r - schemeRingHomDef_10 ρ' (V : W.Opens) r ∈ 𝔞.ideal V := by
  apply mem_of_scheme_sheaf_lem
  have h1 : schemeRingHomDef_10 (𝔞.subschemeι ≫ ρ)
        ((Opens.map 𝔞.subschemeι.base).obj (V : W.Opens)) r
      = schemeRingHomDef_10 (𝔞.subschemeι ≫ ρ')
        ((Opens.map 𝔞.subschemeι.base).obj (V : W.Opens)) r := by
    rw [h_step_43093]
  rw [scheme_eq_lem_73 𝔞.subschemeι ρ (V : W.Opens) _ le_rfl r,
    scheme_eq_lem_73 𝔞.subschemeι ρ' (V : W.Opens) _ le_rfl r] at h1
  rw [Scheme.Hom.app_eq_appLE, map_sub, h1]
  exact sub_self _

private theorem scheme_eq_of_ideal_lem (I : Ideal R) {W : Scheme.{u}} (k : W ⟶ schemeIdealDef_5 I) (a : I)
    {T : Scheme.{u}} (p : T ⟶ W) (V : W.Opens)
    (hk : V ≤ (Opens.map k.base).obj
      ((Scheme.Hom.opensFunctor (schemeIdealDef I a)).obj ⊤))
    (hψ : (⊤ : T.Opens) ≤ (Opens.map p.base).obj V)
    (hrange : Set.range ⇑(p ≫ k).base ⊆ Set.range ⇑(schemeIdealDef I a).base)
    (z : HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) :
    (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (IsOpenImmersion.lift (schemeIdealDef I a) (p ≫ k) hrange)))
      ((CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)))).inv) z)
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE p V ⊤ hψ))
          (schemeIdealRingHomDef_3 I k a V hk z) := by
  have h_step_21727 : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)))).Opens)
      ≤ (Opens.map (schemeIdealDef I a).base).obj
        ((Scheme.Hom.opensFunctor (schemeIdealDef I a)).obj ⊤) :=
    fun x _ => ⟨x, trivial, rfl⟩
  have h_step_6366 : (CommRingCat.Hom.hom (Scheme.Hom.appLE (schemeIdealDef I a)
        ((Scheme.Hom.opensFunctor (schemeIdealDef I a)).obj ⊤) ⊤ h_step_21727))
        ((CommRingCat.Hom.hom (schemeIdealDef_6 I a).hom) z)
      = (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)))).inv) z := by
    rw [scheme_of_ideal_lem, ← CommRingCat.comp_apply,
      show Scheme.Hom.appLE (schemeIdealDef I a)
          ((Scheme.Hom.opensFunctor (schemeIdealDef I a)).obj ⊤) ⊤ h_step_21727
        = (Scheme.Hom.appIso (schemeIdealDef I a) ⊤).hom from
          (Scheme.Hom.appIso_hom' (schemeIdealDef I a) ⊤).symm,
      Iso.inv_hom_id, CommRingCat.id_apply]
  have hlift := IsOpenImmersion.lift_fac (schemeIdealDef I a) (p ≫ k) hrange
  have h_step_46188 : (⊤ : T.Opens)
      ≤ (Opens.map (IsOpenImmersion.lift (schemeIdealDef I a) (p ≫ k) hrange).base).obj ⊤ := by
    simp
  have h_step_7688 : Scheme.Hom.appLE (schemeIdealDef I a)
        ((Scheme.Hom.opensFunctor (schemeIdealDef I a)).obj ⊤) ⊤ h_step_21727
        ≫ Scheme.Hom.appLE (IsOpenImmersion.lift (schemeIdealDef I a) (p ≫ k) hrange) ⊤ ⊤ h_step_46188
      = Scheme.Hom.appLE k ((Scheme.Hom.opensFunctor (schemeIdealDef I a)).obj ⊤) V hk
        ≫ Scheme.Hom.appLE p V ⊤ hψ := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact eq_of_scheme_lem_167 hlift _ _ _ _
  rw [eq_of_scheme_lem_310 _ h_step_46188] at h_step_7688
  have happ := congrArg (fun m : _ ⟶ _ =>
      (CommRingCat.Hom.hom m) ((CommRingCat.Hom.hom (schemeIdealDef_6 I a).hom) z)) h_step_7688
  simp only [CommRingCat.comp_apply] at happ
  rw [h_step_6366, ← of_scheme_ideal_lem_2] at happ
  exact happ

theorem scheme_eq_of_sheaf_ideal_lem_2 (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ schemeIdealDef_5 I) (a : I) (𝔟 : W.IdealSheafData) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (schemeIdealDef I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (schemeIdealDef I a)).obj ⊤))
    (h_step_54194 : ∀ z : HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a),
      schemeIdealRingHomDef_3 I h a (V : W.Opens) hV z - schemeIdealRingHomDef_3 I h' a (V : W.Opens) hV' z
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
  have hrange : ∀ (k : W ⟶ schemeIdealDef_5 I),
      (V : W.Opens) ≤ (Opens.map k.base).obj
        ((Scheme.Hom.opensFunctor (schemeIdealDef I a)).obj ⊤) →
      Set.range ⇑((Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
          ≫ 𝔟.subschemeι) ≫ k).base ⊆ Set.range ⇑(schemeIdealDef I a).base := by
    intro k hk
    rintro y ⟨x, rfl⟩
    have h3 : k.base (𝔟.subschemeι.base x.1)
        ∈ Scheme.Hom.opensRange (schemeIdealDef I a) := by
      rw [← Scheme.Hom.image_top_eq_opensRange]
      exact hk x.2
    obtain ⟨q, hq⟩ := h3
    exact ⟨q, hq⟩
  have h_step_12634 : ∀ x ∈ 𝔟.ideal V,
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
    rw [Scheme.Hom.appLE_eq_app, scheme_eq_zero_of_sheaf_lem 𝔟 V hx, map_zero] at h2
    exact h2.symm
  have happ : Scheme.Hom.appTop (IsOpenImmersion.lift (schemeIdealDef I a) _ (hrange h hV))
      = Scheme.Hom.appTop (IsOpenImmersion.lift (schemeIdealDef I a) _ (hrange h' hV')) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    have hy : (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)))).inv)
        ((CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)))).hom) y) = y := by
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
    obtain ⟨z, rfl⟩ : ∃ z, (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
        (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)))).inv) z = y :=
      ⟨_, hy⟩
    rw [scheme_eq_of_ideal_lem I h a (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
        ≫ 𝔟.subschemeι) (V : W.Opens) hV hψ (hrange h hV) z,
      scheme_eq_of_ideal_lem I h' a (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
        ≫ 𝔟.subschemeι) (V : W.Opens) hV' hψ (hrange h' hV') z]
    have hz := h_step_12634 _ (h_step_54194 z)
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have hfin : IsOpenImmersion.lift (schemeIdealDef I a) _ (hrange h hV)
      = IsOpenImmersion.lift (schemeIdealDef I a) _ (hrange h' hV') := by
    have hcomp : IsOpenImmersion.lift (schemeIdealDef I a) _ (hrange h hV)
          ≫ (Spec (CommRingCat.of
              (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)))).toSpecΓ
        = IsOpenImmersion.lift (schemeIdealDef I a) _ (hrange h' hV')
          ≫ (Spec (CommRingCat.of
              (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)))).toSpecΓ := by
      rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, happ]
    exact (cancel_mono _).mp hcomp
  rw [← IsOpenImmersion.lift_fac (schemeIdealDef I a) _ (hrange h hV),
    ← IsOpenImmersion.lift_fac (schemeIdealDef I a) _ (hrange h' hV'), hfin]

private theorem ideal_mem_of_scheme_sheaf_lem (I : Ideal R) {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 h_step_10040 : W.IdealSheafData) (V : W.affineOpens)
    (h_step_43093 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (hfac : (schemeSheafIdealDef_3 I).comap ρ * h_step_10040 = 𝔞)
    (s : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (h_step_26873 : ((schemeSheafIdealDef_3 I).comap ρ).ideal V = Ideal.span {s})
    (r : R) :
    schemeRingHomDef_10 ρ (V : W.Opens) r - schemeRingHomDef_10 ρ' (V : W.Opens) r
      ∈ Ideal.span {s} * h_step_10040.ideal V := by
  have h1 := mem_of_scheme_sheaf_lem_40 ρ ρ' 𝔞 h_step_43093 V r
  rw [← hfac] at h1
  rw [← h_step_26873]
  exact h1

private theorem mem_of_scheme_sheaf_lem_27 (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ schemeIdealDef_5 I) (h_step_10040 : W.IdealSheafData) (a : I) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (schemeIdealDef I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (schemeIdealDef I a)).obj ⊤))
    (hnzd : schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (u : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hu : schemeRingHomDef_10 (h' ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R)
      = u * schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R))
    (h_step_54194 : ∀ r : R, schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) r
        - schemeRingHomDef_10 (h' ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) r
      ∈ Ideal.span {schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R)}
          * h_step_10040.ideal V)
    (z : HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) :
    schemeIdealRingHomDef_3 I h a (V : W.Opens) hV z - schemeIdealRingHomDef_3 I h' a (V : W.Opens) hV' z
      ∈ h_step_10040.ideal V := by
  refine mem_of_ideal_ring_hom_lem_5 (schemeIdealRingHomDef_3 I h a (V : W.Opens) hV)
    (schemeIdealRingHomDef_3 I h' a (V : W.Opens) hV') (h_step_10040.ideal V)
    (Set.range ⇑(ringHomDef_81 I a) ∪ Set.range (idealDef_32 I a))
    (subring_eq_of_ideal_lem_2 I a) ?_ z
  rintro b (⟨r, rfl⟩ | ⟨aux_sym_3389, rfl⟩)
  · rw [of_scheme_ideal_lem, of_scheme_ideal_lem]
    exact (Ideal.mem_inf.mp (Ideal.mul_le_inf (h_step_54194 r))).2
  · exact mem_of_ideal_ring_hom_lem_9 I a (schemeIdealRingHomDef_3 I h a (V : W.Opens) hV)
      (schemeIdealRingHomDef_3 I h' a (V : W.Opens) hV')
      (schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens))
      (schemeRingHomDef_10 (h' ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens)) (h_step_10040.ideal V)
      (of_scheme_ideal_lem I h a (V : W.Opens) hV)
      (of_scheme_ideal_lem I h' a (V : W.Opens) hV')
      h_step_54194 hnzd u hu aux_sym_3389

theorem scheme_eq_of_sheaf_ideal_lem (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ schemeIdealDef_5 I) (𝔞 h_step_10040 : W.IdealSheafData) (a : I) (V : W.affineOpens)
    (h_step_43093 : 𝔞.subschemeι ≫ (h ≫ SchemePolyNs.schemeIdealRingHomDef I)
      = 𝔞.subschemeι ≫ (h' ≫ SchemePolyNs.schemeIdealRingHomDef I))
    (aux_sym_3375 : (schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I)
      = (schemeSheafIdealDef_3 I).comap (h' ≫ SchemePolyNs.schemeIdealRingHomDef I))
    (hfac : (schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I) * h_step_10040 = 𝔞)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (schemeIdealDef I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (schemeIdealDef I a)).obj ⊤))
    (hnzd : schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (h_step_26873 : ((schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I)).ideal V
      = Ideal.span {schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R)}) :
    Scheme.Opens.ι ((Opens.map h_step_10040.subschemeι.base).obj (V : W.Opens)) ≫ h_step_10040.subschemeι ≫ h
      = Scheme.Opens.ι ((Opens.map h_step_10040.subschemeι.base).obj (V : W.Opens)) ≫ h_step_10040.subschemeι ≫ h' := by
  have hmem : schemeRingHomDef_10 (h' ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R)
      ∈ Ideal.span {schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R)} := by
    rw [← h_step_26873, aux_sym_3375, ideal_comap_of_scheme_lem I h' a V hV']
    exact Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hmem
  refine scheme_eq_of_sheaf_ideal_lem_2 I h h' a h_step_10040 V hV hV' (fun z => ?_)
  refine mem_of_scheme_sheaf_lem_27 I h h' h_step_10040 a V hV hV' hnzd u hu.symm (fun r => ?_) z
  exact ideal_mem_of_scheme_sheaf_lem I (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (h' ≫ SchemePolyNs.schemeIdealRingHomDef I) 𝔞 h_step_10040 V
    h_step_43093 hfac (schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R)) h_step_26873 r

theorem scheme_ideal_le_of_sheaf_lem (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ schemeIdealDef_5 I) (𝔞 h_step_10040 : W.IdealSheafData)
    (h_step_43093 : 𝔞.subschemeι ≫ (h ≫ SchemePolyNs.schemeIdealRingHomDef I)
      = 𝔞.subschemeι ≫ (h' ≫ SchemePolyNs.schemeIdealRingHomDef I))
    (aux_sym_3375 : (schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I)
      = (schemeSheafIdealDef_3 I).comap (h' ≫ SchemePolyNs.schemeIdealRingHomDef I))
    (h_step_47782 : AuxNs5008 ((schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I)))
    (hfac : (schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I) * h_step_10040 = 𝔞)
    (w : ↥W) :
    ∃ (a : I) (V V' : W.affineOpens),
      w ∈ (V : W.Opens) ∧
      (Opens.map h_step_10040.subschemeι.base).obj (V' : W.Opens)
        = (Opens.map h_step_10040.subschemeι.base).obj (V : W.Opens) ∧
      (V' : W.Opens) ≤ (Opens.map h.base).obj
        ((Scheme.Hom.opensFunctor (schemeIdealDef I a)).obj ⊤) ∧
      (V' : W.Opens) ≤ (Opens.map h'.base).obj
        ((Scheme.Hom.opensFunctor (schemeIdealDef I a)).obj ⊤) ∧
      schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V' : W.Opens) (a : R)
        ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V' : W.Opens))) ∧
      ((schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I)).ideal V'
        = Ideal.span {schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V' : W.Opens) (a : R)} := by
  obtain ⟨a, V, hwV, h_step_40058, h_step_54282⟩ := le_of_scheme_ideal_lem I h h_step_47782 w
  have h_step_35397 : ((schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I)).ideal V
      = Ideal.span {schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R)} :=
    ideal_comap_of_scheme_lem I h a V h_step_40058
  have hsub := mem_of_scheme_sheaf_lem_40 (h ≫ SchemePolyNs.schemeIdealRingHomDef I)
    (h' ≫ SchemePolyNs.schemeIdealRingHomDef I) 𝔞 h_step_43093 V (a : R)
  have hmul : ((schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I) * h_step_10040).ideal V
      = ((schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I)).ideal V * h_step_10040.ideal V := rfl
  rw [← hfac, hmul, h_step_35397] at hsub
  obtain ⟨c, hc, h_step_12045⟩ := Ideal.mem_span_singleton_mul.mp hsub
  set f : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))) := 1 - c with h_step_21895
  have hf'' : schemeRingHomDef_10 (h' ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R)
      = schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R) * f := by
    rw [h_step_21895]
    linear_combination h_step_12045
  have hle : W.basicOpen f ≤ (V : W.Opens) := W.basicOpen_le f
  have h_step_40528 : IsAffineOpen (W.basicOpen f) := V.2.basicOpen f
  have h_step_34592 : W.basicOpen f ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (schemeIdealDef I a)).obj ⊤) := le_trans hle h_step_40058
  have aux_sym_2720 : ((schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I)).ideal
        ⟨W.basicOpen f, h_step_40528⟩
      = Ideal.span {schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen f) (a : R)} :=
    ideal_comap_of_scheme_lem I h a ⟨W.basicOpen f, h_step_40528⟩ h_step_34592
  have h_step_13164 : schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen f) (a : R)
      = (CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op))
          (schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R)) :=
    of_scheme_lem_516 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) hle (a : R)
  have h_step_22179 : schemeRingHomDef_10 (h' ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen f) (a : R)
      = (CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op))
          (schemeRingHomDef_10 (h' ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R)) :=
    of_scheme_lem_516 (h' ≫ SchemePolyNs.schemeIdealRingHomDef I) hle (a : R)
  have hloc : IsLocalization.Away f ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) :=
    V.2.isLocalization_basicOpen f
  have hunit : IsUnit ((CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op)) f) :=
    IsLocalization.map_units
      (S := ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))))
      (M := Submonoid.powers f) ⟨f, Submonoid.mem_powers f⟩
  have h_step_14071 : algebraMap ↥(W.presheaf.obj (Opposite.op (V : W.Opens)))
        ↥(W.presheaf.obj (Opposite.op (W.basicOpen f)))
        (schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R))
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) := by
    have hcomap := IsLocalization.nonZeroDivisors_le_comap (M := Submonoid.powers f)
      (S := ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))))
    exact hcomap h_step_54282
  have h_step_35233 : schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen f) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) := by
    rw [h_step_13164]
    exact h_step_14071
  have h_step_49793 : AuxNs5008
      ((schemeSheafIdealDef_3 I).comap (h' ≫ SchemePolyNs.schemeIdealRingHomDef I)) := by
    rw [← aux_sym_3375]
    exact h_step_47782
  have h_step_4408 : ((schemeSheafIdealDef_3 I).comap (h' ≫ SchemePolyNs.schemeIdealRingHomDef I)).ideal
        ⟨W.basicOpen f, h_step_40528⟩
      = Ideal.span {schemeRingHomDef_10 (h' ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen f) (a : R)} := by
    rw [← aux_sym_3375, aux_sym_2720, h_step_13164, h_step_22179, hf'', map_mul]
    exact (Ideal.span_singleton_mul_right_unit hunit _).symm
  have hpre : (Opens.map h_step_10040.subschemeι.base).obj (W.basicOpen f)
      = (Opens.map h_step_10040.subschemeι.base).obj (V : W.Opens) := by
    rw [Scheme.preimage_basicOpen]
    have happ : (CategoryTheory.ConcreteCategory.hom
        (Scheme.Hom.app h_step_10040.subschemeι (V : W.Opens))) f = 1 := by
      show (CommRingCat.Hom.hom (Scheme.Hom.app h_step_10040.subschemeι (V : W.Opens))) f = 1
      rw [h_step_21895, map_sub, map_one, scheme_eq_zero_of_sheaf_lem h_step_10040 V hc, sub_zero]
    rw [happ, Scheme.basicOpen_one]
  refine ⟨a, V, ⟨W.basicOpen f, h_step_40528⟩, hwV, hpre, h_step_34592, ?_, h_step_35233, aux_sym_2720⟩
  intro x hx
  have h_step_20235 := mem_of_scheme_ideal_lem_3 I h' h_step_49793 x a
    ⟨⟨W.basicOpen f, h_step_40528⟩, hx, h_step_4408⟩
  rw [← Scheme.Hom.image_top_eq_opensRange] at h_step_20235
  exact h_step_20235

theorem eq_of_scheme_sheaf_lem_121 (I : Ideal R) {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 h_step_10040 : W.IdealSheafData)
    (h h' : W ⟶ schemeIdealDef_5 I)
    (h_step_43093 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (aux_sym_3375 : (schemeSheafIdealDef_3 I).comap ρ = (schemeSheafIdealDef_3 I).comap ρ')
    (h_step_47782 : AuxNs5008 ((schemeSheafIdealDef_3 I).comap ρ))
    (hfac : (schemeSheafIdealDef_3 I).comap ρ * h_step_10040 = 𝔞)
    (hh : h ≫ SchemePolyNs.schemeIdealRingHomDef I = ρ)
    (hh' : h' ≫ SchemePolyNs.schemeIdealRingHomDef I = ρ') :
    h_step_10040.subschemeι ≫ h = h_step_10040.subschemeι ≫ h' := by
  subst hh
  subst hh'
  choose a V V' hw hpre h_step_23220 h_step_6163 hn hs using
    scheme_ideal_le_of_sheaf_lem I h h' 𝔞 h_step_10040 h_step_43093 aux_sym_3375 h_step_47782 hfac
  have hcov : ∀ z : ↥(h_step_10040.subscheme), ∃ (w : ↥W)
      (y : ↥((Opens.map h_step_10040.subschemeι.base).obj ((V w : W.Opens)))),
      (Scheme.Opens.ι ((Opens.map h_step_10040.subschemeι.base).obj ((V w : W.Opens)))).base y = z := by
    intro z
    exact ⟨h_step_10040.subschemeι.base z, ⟨z, hw (h_step_10040.subschemeι.base z)⟩, rfl⟩
  refine Scheme.Cover.hom_ext
    (Scheme.Cover.mkOfCovers (↥W)
      (fun w => Scheme.Opens.toScheme
        ((Opens.map h_step_10040.subschemeι.base).obj ((V w : W.Opens))))
      (fun w => Scheme.Opens.ι
        ((Opens.map h_step_10040.subschemeι.base).obj ((V w : W.Opens)))) hcov) _ _ ?_
  intro w
  show Scheme.Opens.ι ((Opens.map h_step_10040.subschemeι.base).obj ((V w : W.Opens)))
        ≫ (h_step_10040.subschemeι ≫ h)
      = Scheme.Opens.ι ((Opens.map h_step_10040.subschemeι.base).obj ((V w : W.Opens)))
        ≫ (h_step_10040.subschemeι ≫ h')
  rw [← hpre w]
  exact scheme_eq_of_sheaf_ideal_lem I h h' 𝔞 h_step_10040 (a w) (V' w) h_step_43093 aux_sym_3375 hfac
    (h_step_23220 w) (h_step_6163 w) (hn w) (hs w)

end Geometry

end AuxNs6572
