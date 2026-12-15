import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_lem_3460 {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {o : Option (Fin n)} {j : Fin n}
    (h : o.bind (fun ideal_zmod_eventually_lem => if P ideal_zmod_eventually_lem then none else some ideal_zmod_eventually_lem) = some j) : o = some j ∧ ¬ P j := by
  cases o with
  | none => simp at h
  | some ideal_zmod_eventually_lem =>
    by_cases hb : P ideal_zmod_eventually_lem
    · simp [hb] at h
    · simp [hb] at h
      subst h
      exact ⟨rfl, hb⟩

private theorem schemes_curves_prop_lem_250 {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {o : Option (Fin n)} {j : Fin n} (hg : o = some j)
    (h : o.bind (fun ideal_zmod_eventually_lem => if P ideal_zmod_eventually_lem then none else some ideal_zmod_eventually_lem) = none) : P j := by
  subst hg
  by_contra hb
  simp [hb] at h

private theorem schemes_curves_eq_of_ideal_scheme_lem_160 {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : ∀ W : X.affineOpens, I.ideal W = ⊤) : I = ⊤ := by
  have h_eq_hyp_9734 : I.ideal = (⊤ : X.IdealSheafData).ideal := by
    funext W
    have htop : (⊤ : X.IdealSheafData).ideal W = ⊤ := rfl
    rw [h W, htop]
  exact Scheme.IdealSheafData.ext h_eq_hyp_9734

private theorem supp_iff_of_ideal_scheme_lem_22 {X : Scheme.{u}} (I : X.IdealSheafData)
    {x : ↥X} {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    x ∈ I.support ↔ ∀ f ∈ I.ideal ⟨U, hU⟩, x ∉ X.basicOpen f := by
  have h0 : x ∈ I.support ↔
      x ∈ X.zeroLocus (↑(I.ideal ⟨U, hU⟩) : Set Γ(X, U)) :=
    Scheme.IdealSheafData.mem_support_iff_of_mem hx
  rw [h0, Scheme.mem_zeroLocus_iff]
  exact Iff.rfl

private theorem ideal_iff_of_scheme_lem_6 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (f : Γ(X, U)) (x : ↥U) :
    (x : ↥X) ∈ X.basicOpen f ↔ f ∉ (hU.primeIdealOf x).asIdeal := by
  have h2 : (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
      (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) = (x : ↥X) :=
    AlgebraicGeometry.IsAffineOpen.fromSpec_primeIdealOf hU x
  have h1 : AlgebraicGeometry.IsAffineOpen.fromSpec hU ⁻¹ᵁ X.basicOpen f
      = PrimeSpectrum.basicOpen f :=
    AlgebraicGeometry.IsAffineOpen.fromSpec_preimage_basicOpen hU f
  constructor
  · intro hx
    have hmem : AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x
        ∈ AlgebraicGeometry.IsAffineOpen.fromSpec hU ⁻¹ᵁ X.basicOpen f := by
      show (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
        (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) ∈ X.basicOpen f
      rw [h2]
      exact hx
    rw [h1] at hmem
    exact (PrimeSpectrum.mem_basicOpen f _).mp hmem
  · intro hx
    have hmem : AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x ∈ PrimeSpectrum.basicOpen f :=
      (PrimeSpectrum.mem_basicOpen f _).mpr hx
    rw [← h1] at hmem
    have h3 : (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
        (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) ∈ X.basicOpen f := hmem
    rw [h2] at h3
    exact h3

private theorem supp_mem_of_ideal_scheme_lem_18 {X : Scheme.{u}} (I : X.IdealSheafData) {x : ↥X}
    {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) (g : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {g}) (hg : x ∉ X.basicOpen g) : x ∈ I.support := by
  rw [supp_iff_of_ideal_scheme_lem_22 I hU hx]
  intro f hf
  rw [hI, Ideal.mem_span_singleton] at hf
  obtain ⟨a, rfl⟩ := hf
  have hle : X.basicOpen (g * a) ≤ X.basicOpen g := by
    rw [Scheme.basicOpen_mul]
    exact inf_le_left
  exact fun hc => hg (hle hc)

private theorem ideal_mem_of_supp_lem_4 {X : Scheme.{u}} (I : X.IdealSheafData) {x : ↥X}
    {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) (g : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {g}) (hs : x ∈ I.support) :
    g ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h := (supp_iff_of_ideal_scheme_lem_22 I hU hx).mp hs g
    (by rw [hI]; exact Ideal.mem_span_singleton_self g)
  by_contra hc
  exact h ((ideal_iff_of_scheme_lem_6 hU g ⟨x, hx⟩).mpr hc)

private theorem supp_mem_of_ideal_scheme_lem_20 {W : Scheme.{u}} (Z : W.IdealSheafData)
    (z : ↥Z.subscheme) : Z.subschemeι.base z ∈ Z.support := by
  have h : Z.subschemeι.base z ∈ Set.range Z.subschemeι.base := ⟨z, rfl⟩
  rwa [Scheme.IdealSheafData.range_subschemeι] at h

private theorem schemes_curves_eq_of_ideal_scheme_lem_646 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (I : X.IdealSheafData) (f : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {f}) {V : X.Opens} (h_step_hyp_15584 : V ≤ X.basicOpen f) :
    idealSchemeIdealDef_4 I V = ⊤ := by
  have h_subset_hyp_30 : X.basicOpen f ≤ U := X.basicOpen_le f
  have hVU : V ≤ U := h_step_hyp_15584.trans h_subset_hyp_30
  rw [schemes_curves_eq_of_ideal_scheme_lem_962]
  refine schemes_curves_eq_of_ideal_scheme_lem_160 _ ?_
  intro h_step_hyp_62816
  have e : (h_step_hyp_62816 : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ U := fun x _ => hVU x.2
  have e' : (h_step_hyp_62816 : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ X.basicOpen f := fun x _ => h_step_hyp_15584 x.2
  rw [Scheme.IdealSheafData.ideal_eq_lem_124 I V.ι ⟨U, hU⟩ h_step_hyp_62816 e {f} hI,
    Set.image_singleton, Ideal.span_singleton_eq_top]
  have hfac : V.ι.appLE U (h_step_hyp_62816 : (V.toScheme).Opens) e
      = X.presheaf.map (homOfLE h_subset_hyp_30).op ≫
        V.ι.appLE (X.basicOpen f) (h_step_hyp_62816 : (V.toScheme).Opens) e' := by
    rw [Scheme.Hom.map_appLE]
  have hcp : ((X.presheaf.map (homOfLE h_subset_hyp_30).op ≫
        V.ι.appLE (X.basicOpen f) (h_step_hyp_62816 : (V.toScheme).Opens) e').hom) f
      = (V.ι.appLE (X.basicOpen f) (h_step_hyp_62816 : (V.toScheme).Opens) e').hom
          ((X.presheaf.map (homOfLE h_subset_hyp_30).op).hom f) := rfl
  rw [hfac, hcp]
  exact IsUnit.map _ (X.toRingedSpace.isUnit_res_basicOpen f)

private def cardDef_56 (m : ℕ) (S : Finset (Fin m)) (t : Fin m) : Option (Fin (m - S.card)) :=
  if h : t ∈ S then none else some (Classical.choose (card_eq_lem_482 m S h))

private theorem schemes_curves_mem_lem_348 (m : ℕ) (S : Finset (Fin m)) (t : Fin m) :
    cardDef_56 m S t =
      if h : t ∈ S then none else some (Classical.choose (card_eq_lem_482 m S h)) :=
  rfl

private theorem schemes_curves_iff_of_card_lem (m : ℕ) (S : Finset (Fin m)) {t : Fin m}
    {j : Fin (m - S.card)} : cardDef_56 m S t = some j ↔ cardDef_80 m S j = t := by
  constructor
  · intro h
    by_cases ht : t ∈ S
    · rw [schemes_curves_mem_lem_348, dif_pos ht] at h
      simp at h
    · rw [schemes_curves_mem_lem_348, dif_neg ht] at h
      have hj : Classical.choose (card_eq_lem_482 m S ht) = j := Option.some.inj h
      have hspec := Classical.choose_spec (card_eq_lem_482 m S ht)
      rw [hj] at hspec
      exact hspec
  · intro h
    have ht : t ∉ S := by
      rw [← h]
      exact schemes_curves_prop_of_card_lem_2 m S j
    rw [schemes_curves_mem_lem_348, dif_neg ht]
    have hspec := Classical.choose_spec (card_eq_lem_482 m S ht)
    have heq : Classical.choose (card_eq_lem_482 m S ht) = j :=
      (cardDef_80 m S).injective (by rw [hspec, h])
    rw [heq]

private theorem schemes_curves_eq_of_card_lem_2 (m : ℕ) (S : Finset (Fin m)) (o : Option (Fin m))
    (j : Fin (m - S.card)) (h : o.bind (cardDef_56 m S) = some j) :
    o = some (cardDef_80 m S j) := by
  cases o with
  | none => simp at h
  | some t =>
    have h' : cardDef_56 m S t = some j := h
    rw [(schemes_curves_iff_of_card_lem m S).mp h']

private theorem schemes_curves_eq_lem_134 (m : ℕ) (S : Finset (Fin m)) (o : Option (Fin m))
    (hnot : ∀ t, o = some t → t ∉ S) (h : o.bind (cardDef_56 m S) = none) : o = none := by
  cases o with
  | none => rfl
  | some t =>
    exfalso
    have h' : cardDef_56 m S t = none := h
    rw [schemes_curves_mem_lem_348, dif_neg (hnot t rfl)] at h'
    simp at h'

section Pullback

variable {Y Y' : Scheme.{u}} {k : Type u} [Field k] {p : Y ⟶ Spec (CommRingCat.of k)}
  {V : Y.Opens} {n : ℕ}

theorem schemes_curves_eq_lem_724 (c : SchemesCurvesNs632 p V n) (f : Y' ⟶ Y)
    [IsOpenImmersion f] :
    (morphismRestrict f V ≫ c.map) ≫ schemesCurvesDef_378 k n = (f ⁻¹ᵁ V).ι ≫ (f ≫ p) := by
  rw [Category.assoc, c.val_fld_5964, ← Category.assoc, morphismRestrict_ι, Category.assoc]

theorem schemes_curves_prop_lem_172 (c : SchemesCurvesNs632 p V n) (f : Y' ⟶ Y) [IsOpenImmersion f] :
    Etale (morphismRestrict f V ≫ c.map) := by
  have h0 : IsOpenImmersion (morphismRestrict f V ≫ V.ι) := by
    rw [morphismRestrict_ι]
    infer_instance
  have h1 : IsOpenImmersion (morphismRestrict f V) :=
    IsOpenImmersion.of_comp (morphismRestrict f V) V.ι
  have h2 : Etale c.map := c.val_fld_5402
  have h3 : Etale (morphismRestrict f V) := inferInstance
  infer_instance

def SchemesCurvesNs632.schemesCurvesDef_232 (c : SchemesCurvesNs632 p V n) (f : Y' ⟶ Y) [IsOpenImmersion f] :
    SchemesCurvesNs632 (f ≫ p) (f ⁻¹ᵁ V) n :=
  ⟨morphismRestrict f V ≫ c.map, schemes_curves_eq_lem_724 c f,
    schemes_curves_prop_lem_172 c f⟩

theorem SchemesCurvesNs632.schemes_curves_eq_lem_1772 (c : SchemesCurvesNs632 p V n) (f : Y' ⟶ Y)
    [IsOpenImmersion f] :
    (c.schemesCurvesDef_232 f).map = morphismRestrict f V ≫ c.map :=
  rfl

private theorem schemes_curves_eq_of_ideal_lem_328 (c : SchemesCurvesNs632 p V n)
    (f : Y' ⟶ Y) [IsOpenImmersion f] (D : Y.IdealSheafData) (S : Finset (Fin n))
    (h : idealSchemeIdealDef_4 D V = c.mvpolyPolyIdealDef_54 S) :
    idealSchemeIdealDef_4 (D.comap f) (f ⁻¹ᵁ V) = (c.schemesCurvesDef_232 f).mvpolyPolyIdealDef_54 S := by
  have h1 : (c.schemesCurvesDef_232 f).mvpolyPolyIdealDef_54 S
      = (c.mvpolyPolyIdealDef_54 S).comap (morphismRestrict f V) := by
    rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210,
      SchemesCurvesNs632.schemes_curves_eq_lem_1772, Scheme.IdealSheafData.comap_comp]
  rw [h1, ← h, schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]

end Pullback

theorem schemes_curves_eq_of_ideal_scheme_lem_556 {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) (V : Y.Opens)
    (D : Y.IdealSheafData) (h : idealSchemeIdealDef_4 D V = ⊤) :
    idealSchemeIdealDef_4 (D.comap f) (f ⁻¹ᵁ V) = ⊤ := by
  have h1 : idealSchemeIdealDef_4 (D.comap f) (f ⁻¹ᵁ V)
      = (idealSchemeIdealDef_4 D V).comap (morphismRestrict f V) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962, ← Scheme.IdealSheafData.comap_comp,
      ← morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]
  rw [h1, h, Scheme.IdealSheafData.comap_top]

theorem schemes_curves_subset_of_cont_closed_lem {α : Type*} {β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {A O : Set α} {g : α → β} {C : Set β} (hA : IsIrreducible A)
    (hO : IsOpen O) (h_step_hyp_18290 : (A ∩ O).Nonempty) (hg : Continuous g) (hC : IsClosed C)
    (h : g '' (A ∩ O) ⊆ C) : g '' A ⊆ C := by
  have hsub : A ⊆ closure (A ∩ O) := by
    intro x hx
    rw [mem_closure_iff]
    intro u hu hxu
    obtain ⟨z, hz⟩ := hA.2 u O hu hO ⟨x, hx, hxu⟩ h_step_hyp_18290
    exact ⟨z, hz.2.1, hz.1, hz.2.2⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : g x ∈ g '' closure (A ∩ O) := ⟨x, hsub hx, rfl⟩
  exact closure_minimal h hC (image_closure_subset_closure_image hg h1)

section Normalize

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

theorem schemes_curves_exists_of_ideal_lem_32 (F : List X.IdealSheafData) (y : ↥X) (U : X.Opens)
    (hU : IsAffineOpen U) (hyU : y ∈ U) {n : ℕ} (c : SchemesCurvesNs632 p U n) (γ : ℕ → Option (Fin n))
    (hdesc : ∀ i, ∀ hi : i < F.length,
      (γ i = none → idealSchemeIdealDef_4 (F[i]'hi) U = ⊤) ∧
        ∀ j, γ i = some j → idealSchemeIdealDef_4 (F[i]'hi) U = c.mvpolyPolyIdealDef_54 {j})
    (hinj : ∀ i i', i < F.length → i' < F.length → ∀ j, γ i = some j → γ i' = some j → i = i') :
    ∃ (U' : X.Opens) (hU' : IsAffineOpen U') (hy' : y ∈ U') (n' : ℕ)
      (c' : SchemesCurvesNs632 p U' n') (γ' : ℕ → Option (Fin n')),
      (∀ i, ∀ hi : i < F.length,
        (γ' i = none → idealSchemeIdealDef_4 (F[i]'hi) U' = ⊤) ∧
          ∀ j, γ' i = some j → idealSchemeIdealDef_4 (F[i]'hi) U' = c'.mvpolyPolyIdealDef_54 {j}) ∧
      (∀ i i', i < F.length → i' < F.length → ∀ j, γ' i = some j → γ' i' = some j → i = i') ∧
      (∀ i, i < F.length → ∀ j, γ' i = some j →
        c'.artinGaloisDef_50 j ∈ (hU'.primeIdealOf ⟨y, hy'⟩).asIdeal) := by
  classical
  set ArtinGaloisNs2700 : Finset (Fin n) :=
    Finset.univ.filter (fun j => c.artinGaloisDef_50 j ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) with h_step_hyp_1580
  have h_step_hyp_61488 : ∀ j : Fin n, j ∈ ArtinGaloisNs2700 ↔ c.artinGaloisDef_50 j ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    intro j
    rw [h_step_hyp_1580]
    simp
  set t : Γ(X, U) := ∏ j ∈ ArtinGaloisNs2700, c.artinGaloisDef_50 j with h_step_hyp_45322
  have ht : t ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    have hmem : ∀ j ∈ ArtinGaloisNs2700, c.artinGaloisDef_50 j ∈ Ideal.primeCompl (hU.primeIdealOf ⟨y, hyU⟩).asIdeal :=
      fun j hj => (h_step_hyp_61488 j).mp hj
    have mvpoly_poly_tot_deg_le_lem_206 := Submonoid.prod_mem (Ideal.primeCompl (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) hmem
    rw [← h_step_hyp_45322] at mvpoly_poly_tot_deg_le_lem_206
    exact mvpoly_poly_tot_deg_le_lem_206
  have hUt : IsAffineOpen (X.basicOpen t) := hU.basicOpen t
  have hle : X.basicOpen t ≤ U := X.basicOpen_le t
  have hy' : y ∈ X.basicOpen t := (ideal_iff_of_scheme_lem_6 hU t ⟨y, hyU⟩).mpr ht
  have h_le_hyp_7202 : ∀ j ∈ ArtinGaloisNs2700, X.basicOpen t ≤ X.basicOpen (c.artinGaloisDef_50 j) := by
    intro j hj
    have hsplit : t = c.artinGaloisDef_50 j * ∏ i ∈ ArtinGaloisNs2700.erase j, c.artinGaloisDef_50 i := by
      rw [h_step_hyp_45322]
      exact (Finset.mul_prod_erase ArtinGaloisNs2700 (fun i => c.artinGaloisDef_50 i) hj).symm
    rw [hsplit, Scheme.basicOpen_mul]
    exact inf_le_left
  refine ⟨X.basicOpen t, hUt, hy', n, c.core_arithmetic_prop_of_inj_lem hle,
    fun i => (γ i).bind (fun ideal_zmod_eventually_lem => if ideal_zmod_eventually_lem ∈ ArtinGaloisNs2700 then none else some ideal_zmod_eventually_lem), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hA, hB⟩ := hdesc i hi
    constructor
    · intro hnone
      have h_mem_hyp_3240 : (γ i).bind (fun ideal_zmod_eventually_lem => if ideal_zmod_eventually_lem ∈ ArtinGaloisNs2700 then none else some ideal_zmod_eventually_lem) = none := hnone
      by_cases hg : γ i = none
      · exact schemes_curves_eq_of_ideal_scheme_lem_806 _ hle (hA hg)
      · obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := Option.ne_none_iff_exists'.mp hg
        have hb : ideal_zmod_eventually_lem ∈ ArtinGaloisNs2700 := schemes_curves_prop_lem_250 (fun mvpolyPolyDef_950 => mvpolyPolyDef_950 ∈ ArtinGaloisNs2700) hj0 h_mem_hyp_3240
        have h_ideal_norm_ideal_le_hyp_10 : (F[i]'hi).ideal ⟨U, hU⟩ = Ideal.span {c.artinGaloisDef_50 ideal_zmod_eventually_lem} := by
          rw [c.ideal_eq_lem_158 hU _ _ (hB ideal_zmod_eventually_lem hj0), Finset.coe_singleton,
            Set.image_singleton]
        exact schemes_curves_eq_of_ideal_scheme_lem_646 hU _ (c.artinGaloisDef_50 ideal_zmod_eventually_lem) h_ideal_norm_ideal_le_hyp_10 (h_le_hyp_7202 ideal_zmod_eventually_lem hb)
    · intro j hj
      have hj' : (γ i).bind (fun ideal_zmod_eventually_lem => if ideal_zmod_eventually_lem ∈ ArtinGaloisNs2700 then none else some ideal_zmod_eventually_lem) = some j := hj
      obtain ⟨hg, hb⟩ := schemes_curves_eq_lem_3460 (fun mvpolyPolyDef_950 => mvpolyPolyDef_950 ∈ ArtinGaloisNs2700) hj'
      exact schemes_curves_eq_of_ideal_lem_314 hle c _ _ (hB j hg)
  · intro i i' hi hi' j hj hj'
    have h_ne_hyp_46 : (γ i).bind (fun ideal_zmod_eventually_lem => if ideal_zmod_eventually_lem ∈ ArtinGaloisNs2700 then none else some ideal_zmod_eventually_lem) = some j := hj
    have h_step_hyp_15650 : (γ i').bind (fun ideal_zmod_eventually_lem => if ideal_zmod_eventually_lem ∈ ArtinGaloisNs2700 then none else some ideal_zmod_eventually_lem) = some j := hj'
    exact hinj i i' hi hi' j (schemes_curves_eq_lem_3460 (fun mvpolyPolyDef_950 => mvpolyPolyDef_950 ∈ ArtinGaloisNs2700) h_ne_hyp_46).1
      (schemes_curves_eq_lem_3460 (fun mvpolyPolyDef_950 => mvpolyPolyDef_950 ∈ ArtinGaloisNs2700) h_step_hyp_15650).1
  · intro i hi j hj
    obtain ⟨_, hB⟩ := hdesc i hi
    have hj' : (γ i).bind (fun ideal_zmod_eventually_lem => if ideal_zmod_eventually_lem ∈ ArtinGaloisNs2700 then none else some ideal_zmod_eventually_lem) = some j := hj
    obtain ⟨hg, hb⟩ := schemes_curves_eq_lem_3460 (fun mvpolyPolyDef_950 => mvpolyPolyDef_950 ∈ ArtinGaloisNs2700) hj'
    have h_step_hyp_8946 : c.artinGaloisDef_50 j ∈ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
      by_contra hcon
      exact hb ((h_step_hyp_61488 j).mpr hcon)
    have h_ideal_eq_hyp_10 : (F[i]'hi).ideal ⟨U, hU⟩ = Ideal.span {c.artinGaloisDef_50 j} := by
      rw [c.ideal_eq_lem_158 hU _ _ (hB j hg), Finset.coe_singleton, Set.image_singleton]
    have h_step_hyp_11426 : y ∉ X.basicOpen (c.artinGaloisDef_50 j) := fun hc =>
      (ideal_iff_of_scheme_lem_6 hU (c.artinGaloisDef_50 j) ⟨y, hyU⟩).mp hc h_step_hyp_8946
    have h_mem_hyp_3438 : y ∈ (F[i]'hi).support :=
      supp_mem_of_ideal_scheme_lem_18 _ hU hyU (c.artinGaloisDef_50 j) h_ideal_eq_hyp_10 h_step_hyp_11426
    have h_step_hyp_36336 : (F[i]'hi).ideal ⟨X.basicOpen t, hUt⟩
        = Ideal.span {(c.core_arithmetic_prop_of_inj_lem hle).artinGaloisDef_50 j} := by
      rw [(c.core_arithmetic_prop_of_inj_lem hle).ideal_eq_lem_158 hUt _ _
        (schemes_curves_eq_of_ideal_lem_314 hle c _ _ (hB j hg)), Finset.coe_singleton,
        Set.image_singleton]
    exact ideal_mem_of_supp_lem_4 _ hUt hy' _ h_step_hyp_36336 h_mem_hyp_3438

end Normalize

section h_step_hyp_45818

variable {W : Scheme.{u}} {k : Type u} [Field k]

theorem scheme_exists_of_ideal_supp_lem (q : W ⟶ Spec (CommRingCat.of k))
    (E : List W.IdealSheafData) (Z : W.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 q Z E)
    (T : Z.subscheme.Opens)
    (hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents ↥T.toScheme,
      ¬ ((T.ι ≫ Z.subschemeι).base '' C ⊆ (D.support : Set ↥W)))
    (y : ↥T.toScheme) :
    ∃ (U : T.toScheme.Opens) (_ : IsAffineOpen U) (_ : y ∈ U) (n : ℕ)
      (c : SchemesCurvesNs632 (T.ι ≫ (Z.subschemeι ≫ q)) U n) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ hi : i < E.length,
        (γ i = none → idealSchemeIdealDef_4 ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = ⊤) ∧
          ∀ j, γ i = some j →
            idealSchemeIdealDef_4 ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = c.mvpolyPolyIdealDef_54 {j}) ∧
      (∀ i i', i < E.length → i' < E.length → ∀ j, γ i = some j → γ i' = some j → i = i') := by
  classical
  have hbase : ∀ z : ↥T.toScheme,
      (T.ι ≫ Z.subschemeι).base z = Z.subschemeι.base (T.ι.base z) := fun _ => rfl
  have hcont : Continuous fun z : ↥T.toScheme => (T.ι ≫ Z.subschemeι).base z :=
    (T.ι ≫ Z.subschemeι).base.hom.continuous
  have hw : Z.subschemeι.base (T.ι.base y) ∈ Z.support := supp_mem_of_ideal_scheme_lem_20 Z _
  obtain ⟨U, h_mem_hyp_2694, m, c, a, S, hainj, h_step_hyp_14020, h_step_hyp_12040, hZU⟩ := IsConvexMeasureExistsPred82.convex_measure_exists_lem_112 hw
  obtain ⟨U₀, h_step_hyp_4696, h_mem_hyp_1676, h_step_hyp_37370⟩ := exists_isAffineOpen_mem_and_subset h_mem_hyp_2694
  have h_step_hyp_49356 : idealSchemeIdealDef_4 Z U₀ = (c.core_arithmetic_prop_of_inj_lem h_step_hyp_37370).mvpolyPolyIdealDef_54 S :=
    schemes_curves_eq_of_ideal_lem_314 h_step_hyp_37370 c Z S hZU
  have h_step_hyp_10466 : ∀ (i : ℕ) (hi : i < E.length), a i = none →
      idealSchemeIdealDef_4 (E[i]'hi) U₀ = ⊤ := fun i hi h =>
    schemes_curves_eq_of_ideal_scheme_lem_806 _ h_step_hyp_37370 (h_step_hyp_14020 i hi h)
  have h_step_hyp_53472 : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      idealSchemeIdealDef_4 (E[i]'hi) U₀ = (c.core_arithmetic_prop_of_inj_lem h_step_hyp_37370).mvpolyPolyIdealDef_54 {t} := fun i hi t h =>
    schemes_curves_eq_of_ideal_lem_314 h_step_hyp_37370 c _ _ (h_step_hyp_12040 i hi t h)
  have h_step_hyp_20510 : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t → t ∉ S := by
    intro i hi t hat htS
    have h_le_hyp_8260 : (E[i]'hi).ideal ⟨U₀, h_step_hyp_4696⟩ ≤ Z.ideal ⟨U₀, h_step_hyp_4696⟩ := by
      rw [(c.core_arithmetic_prop_of_inj_lem h_step_hyp_37370).ideal_eq_lem_158 h_step_hyp_4696 _ _ (h_step_hyp_53472 i hi t hat),
        (c.core_arithmetic_prop_of_inj_lem h_step_hyp_37370).ideal_eq_lem_158 h_step_hyp_4696 _ _ h_step_hyp_49356,
        Finset.coe_singleton, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨t, Finset.mem_coe.mpr htS, rfl⟩
    refine hcomp (E[i]'hi) (List.getElem_mem hi) (irreducibleComponent y)
      (irreducibleComponent_mem_irreducibleComponents y) ?_
    refine schemes_curves_subset_of_cont_closed_lem isIrreducible_irreducibleComponent
      (U₀.2.preimage hcont) ⟨y, mem_irreducibleComponent, ?_⟩ hcont
      (E[i]'hi).support.2 ?_
    · show (T.ι ≫ Z.subschemeι).base y ∈ (U₀ : Set ↥W)
      rw [hbase y]
      exact h_mem_hyp_1676
    · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
      have h_mem_hyp_72 : (T.ι ≫ Z.subschemeι).base z ∈ U₀ := hz
      have h_eq_hyp_194 : (T.ι ≫ Z.subschemeι).base z ∈ Z.support := by
        rw [hbase z]
        exact supp_mem_of_ideal_scheme_lem_20 Z _
      exact (supp_iff_of_ideal_scheme_lem_22 _ h_step_hyp_4696 h_mem_hyp_72).mpr
        (fun f hf => (supp_iff_of_ideal_scheme_lem_22 Z h_step_hyp_4696 h_mem_hyp_72).mp h_eq_hyp_194 f (h_le_hyp_8260 hf))
  have hyV : y ∈ T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀) := h_mem_hyp_1676
  obtain ⟨U₁, h_step_hyp_22910, h_step_hyp_15328, h_step_hyp_33760⟩ := exists_isAffineOpen_mem_and_subset hyV
  set d := (c.core_arithmetic_prop_of_inj_lem h_step_hyp_37370).cardIdealDef h_step_hyp_4696 Z S h_step_hyp_49356 with hd
  set d' := d.schemesCurvesDef_232 T.ι with hd'
  refine ⟨U₁, h_step_hyp_22910, h_step_hyp_15328, m - S.card, d'.core_arithmetic_prop_of_inj_lem h_step_hyp_33760,
    fun i => (a i).bind (cardDef_56 m S), ?_, ?_⟩
  · intro i hi
    constructor
    · intro hnone
      have h_mem_hyp_3240 : (a i).bind (cardDef_56 m S) = none := hnone
      have ha : a i = none :=
        schemes_curves_eq_lem_134 m S (a i) (fun t ht => h_step_hyp_20510 i hi t ht) h_mem_hyp_3240
      have h1 := h_step_hyp_10466 i hi ha
      have h2 : idealSchemeIdealDef_4 ((E[i]'hi).comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U₀) = ⊤ :=
        schemes_curves_eq_of_ideal_scheme_lem_526 Z U₀ _ h1
      have h3 : idealSchemeIdealDef_4 (((E[i]'hi).comap Z.subschemeι).comap T.ι)
          (T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀)) = ⊤ :=
        schemes_curves_eq_of_ideal_scheme_lem_556 T.ι _ _ h2
      have h4 := schemes_curves_eq_of_ideal_scheme_lem_806 _ h_step_hyp_33760 h3
      rw [Scheme.IdealSheafData.comap_comp]
      exact h4
    · intro j hj
      have hj' : (a i).bind (cardDef_56 m S) = some j := hj
      have ha : a i = some (cardDef_80 m S j) := schemes_curves_eq_of_card_lem_2 m S (a i) j hj'
      have h1 := h_step_hyp_53472 i hi _ ha
      have h2 : idealSchemeIdealDef_4 ((E[i]'hi).comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U₀)
          = d.mvpolyPolyIdealDef_54 {j} :=
        (c.core_arithmetic_prop_of_inj_lem h_step_hyp_37370).schemes_curves_eq_of_ideal_card_lem_6 h_step_hyp_4696 Z S h_step_hyp_49356 j _ h1
      have h3 : idealSchemeIdealDef_4 (((E[i]'hi).comap Z.subschemeι).comap T.ι)
          (T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀)) = d'.mvpolyPolyIdealDef_54 {j} :=
        schemes_curves_eq_of_ideal_lem_328 d T.ι _ _ h2
      have h4 := schemes_curves_eq_of_ideal_lem_314 h_step_hyp_33760 d' _ _ h3
      rw [Scheme.IdealSheafData.comap_comp]
      exact h4
  · intro i i' hi hi' j hj hj'
    have h_ne_hyp_46 : (a i).bind (cardDef_56 m S) = some j := hj
    have h_step_hyp_15650 : (a i').bind (cardDef_56 m S) = some j := hj'
    exact hainj i hi i' hi' (cardDef_80 m S j) (schemes_curves_eq_of_card_lem_2 m S (a i) j h_ne_hyp_46)
      (schemes_curves_eq_of_card_lem_2 m S (a i') j h_step_hyp_15650)

theorem scheme_exists_of_ideal_closed_lem (q : W ⟶ Spec (CommRingCat.of k)) [Smooth q]
    (E : List W.IdealSheafData) (h_step_hyp_50936 : SchemesCurvesNs108 q E) (Z : W.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 q Z E) (T : Z.subscheme.Opens)
    (h_closed_hyp_76 : IsClosed (T : Set ↥Z.subscheme))
    (hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents ↥T.toScheme,
      ¬ ((T.ι ≫ Z.subschemeι).base '' C ⊆ (D.support : Set ↥W)))
    (y : ↥T.toScheme) :
    ∃ (U : T.toScheme.Opens) (hU : IsAffineOpen U) (hy : y ∈ U) (n : ℕ)
      (c : SchemesCurvesNs632 (T.ι ≫ (Z.subschemeι ≫ q)) U n) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ hi : i < E.length,
        (γ i = none → idealSchemeIdealDef_4 ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = ⊤) ∧
          ∀ j, γ i = some j →
            idealSchemeIdealDef_4 ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = c.mvpolyPolyIdealDef_54 {j}) ∧
      (∀ i i', i < E.length → i' < E.length → ∀ j, γ i = some j → γ i' = some j → i = i') ∧
      (∀ i, i < E.length → ∀ j, γ i = some j → c.artinGaloisDef_50 j ∈ (hU.primeIdealOf ⟨y, hy⟩).asIdeal) := by
  classical
  obtain ⟨U, hU, hy, n, c, γ, hdesc, hinj⟩ :=
    scheme_exists_of_ideal_supp_lem q E Z IsConvexMeasureExistsPred82 T hcomp y
  have hlen : (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)).length
      = E.length := by
    simp
  have h_step_hyp_20890 : ∀ i, ∀ hi : i < (E.map fun D : W.IdealSheafData =>
        D.comap (T.ι ≫ Z.subschemeι)).length,
      (γ i = none → idealSchemeIdealDef_4 ((E.map fun D : W.IdealSheafData =>
          D.comap (T.ι ≫ Z.subschemeι))[i]'hi) U = ⊤) ∧
        ∀ j, γ i = some j → idealSchemeIdealDef_4 ((E.map fun D : W.IdealSheafData =>
          D.comap (T.ι ≫ Z.subschemeι))[i]'hi) U = c.mvpolyPolyIdealDef_54 {j} := by
    intro i hi
    have hi' : i < E.length := by rwa [hlen] at hi
    obtain ⟨hA, hB⟩ := hdesc i hi'
    simp only [List.getElem_map]
    exact ⟨hA, hB⟩
  have h_inj_hyp_128 : ∀ i i', i < (E.map fun D : W.IdealSheafData =>
      D.comap (T.ι ≫ Z.subschemeι)).length →
      i' < (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)).length →
      ∀ j, γ i = some j → γ i' = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    rw [hlen] at hi hi'
    exact hinj i i' hi hi' j h1 h2
  obtain ⟨U', hU', hy', n', c', γ', h1, h2, h3⟩ :=
    schemes_curves_exists_of_ideal_lem_32
      (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)) y U hU hy c γ
      h_step_hyp_20890 h_inj_hyp_128
  refine ⟨U', hU', hy', n', c', γ', ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < (E.map fun D : W.IdealSheafData =>
        D.comap (T.ι ≫ Z.subschemeι)).length := by
      rw [hlen]; exact hi
    obtain ⟨hA, hB⟩ := h1 i hi'
    simp only [List.getElem_map] at hA hB
    exact ⟨hA, hB⟩
  · intro i i' hi hi' j hj hj'
    exact h2 i i' (by rw [hlen]; exact hi) (by rw [hlen]; exact hi') j hj hj'
  · intro i hi j hj
    exact h3 i (by rw [hlen]; exact hi) j hj

end h_step_hyp_45818

end SchemesCurvesNs936
