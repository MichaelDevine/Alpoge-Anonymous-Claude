import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_scheme_lem_480 {X Y Z : Scheme.{u}} (e : X ≅ Y) (g : Y ⟶ Z) :
    Set.range (e.hom ≫ g).base = Set.range g.base := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨e.hom.base x, rfl⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨e.inv.base y, ?_⟩
    show g.base (e.hom.base (e.inv.base y)) = g.base y
    rw [Scheme.inv_hom_apply]

private theorem schemes_curves_eq_of_ideal_scheme_lem_846 {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem supp_mem_of_ideal_lem_6 {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) (x : ↥X)
    (hx : x ∈ J.support) : x ∈ I.support :=
  Scheme.IdealSheafData.support_antitone h hx

private theorem schemes_curves_exists_of_ideal_supp_lem_10 {X : Scheme.{u}} (I : X.IdealSheafData) (x : ↥X)
    (hx : x ∈ I.support) : ∃ z, I.subschemeι.base z = x := by
  have h := Scheme.IdealSheafData.range_subschemeι I
  have hmem : x ∈ Set.range ⇑I.subschemeι := by
    rw [h]
    exact hx
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, hz⟩

private theorem schemes_curves_exists_of_scheme_lem_2 {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (x : ↥X)
    (hx : f.base x ∈ Set.range g.base) : ∃ z, (Limits.pullback.fst f g).base z = x := by
  have h := Scheme.Pullback.range_fst f g
  rw [Set.ext_iff] at h
  exact (h x).mpr hx

private theorem schemes_curves_eq_of_scheme_lem_8 {X' X S : Scheme.{u}} {g : X' ⟶ X} {s : S ⟶ X}
    {Q : Scheme.{u}} {p : Q ⟶ S} {q : Q ⟶ X'} (h : IsPullback p q s g) (x : ↥S)
    (hx : s.base x ∈ Set.range g.base) : ∃ y : ↥Q, p.base y = x := by
  have h1 : Set.range p.base = Set.range (Limits.pullback.fst s g).base := by
    rw [← h.isoPullback_hom_fst]
    exact schemes_curves_eq_of_scheme_lem_480 h.isoPullback _
  obtain ⟨z, hz⟩ := schemes_curves_exists_of_scheme_lem_2 s g x hx
  have hmem : x ∈ Set.range p.base := by
    rw [h1]
    exact ⟨z, hz⟩
  exact hmem

def IsIdealSchemeEqPred8 : Prop :=
  ∀ (X Y S T : Scheme.{u}) (π : Y ⟶ X) (Z : X.IdealSheafData), SchemesCurvesNs742 π Z →
    ∀ f g : S ⟶ X, Z.comap f = Z.comap g →
      ∀ ρ : T ⟶ S, SchemesCurvesNs742 ρ (Z.comap f) →
        ∀ f' g' : T ⟶ Y, f' ≫ π = ρ ≫ f → g' ≫ π = ρ ≫ g →
          ∀ a : S.IdealSheafData, a.subschemeι ≫ f = a.subschemeι ≫ g →
            ∀ c : T.IdealSheafData,
              idealIdealSchemeDef_24 ρ (Z.comap f) * c = a.comap ρ →
              c.subschemeι ≫ f' = c.subschemeι ≫ g'

variable {V P : Scheme.{u}}

structure SchemesCurvesNs452 (C : SchemesCurvesNs174 V) (B₁ B₂ : SchemesCurvesNs174 P) (L : ℕ)
    (σ₁ : ∀ i : ℕ, i ≤ L → (C.IsAbsEqPred4 i ⟶ B₁.IsAbsEqPred4 i))
    (σ₂ : ∀ i : ℕ, i ≤ L → (C.IsAbsEqPred4 i ⟶ B₂.IsAbsEqPred4 i))
    (a : ∀ i : ℕ, (C.IsAbsEqPred4 i).IdealSheafData) (i : ℕ) where
  iso : B₁.IsAbsEqPred4 i ≅ B₂.IsAbsEqPred4 i
  compat : ∀ hi : i ≤ L,
    (a i).subschemeι ≫ σ₁ i hi = (a i).subschemeι ≫ σ₂ i hi ≫ iso.inv

structure SchemesCurvesNs484 (f g : V ⟶ P) (C : SchemesCurvesNs174 V) (B₁ B₂ : SchemesCurvesNs174 P) (L : ℕ)
    (σ₁ : ∀ i : ℕ, i ≤ L → (C.IsAbsEqPred4 i ⟶ B₁.IsAbsEqPred4 i))
    (σ₂ : ∀ i : ℕ, i ≤ L → (C.IsAbsEqPred4 i ⟶ B₂.IsAbsEqPred4 i))
    (a : ∀ i : ℕ, (C.IsAbsEqPred4 i).IdealSheafData) : Prop where
  val_fld_4164 :
    (a 0).subschemeι ≫ C.isoZero.hom ≫ f = (a 0).subschemeι ≫ C.isoZero.hom ≫ g
  prop_fld_928 : ∀ i : ℕ, i < L → SchemesCurvesNs742 (B₁.schemesCurvesDef_78 i) (B₁.center i)
  prop_fld_1342 : ∀ i : ℕ, i < L → SchemesCurvesNs742 (B₂.schemesCurvesDef_78 i) (B₂.center i)
  prop_fld_962 : ∀ i : ℕ, i < L → SchemesCurvesNs742 (C.schemesCurvesDef_78 i) (C.center i)
  prop_fld_1732 : ∀ i : ℕ, i < L →
    idealIdealSchemeDef_24 (C.schemesCurvesDef_78 i) (C.center i) * a (i + 1) = (a i).comap (C.schemesCurvesDef_78 i)
  prop_fld_2208 : ∀ i : ℕ, i < L → a i ≤ C.center i
  prop_fld_2362 : ∀ i : ℕ, ∀ hi : i < L, C.center i = (B₁.center i).comap (σ₁ i hi.le)
  prop_fld_1814 : ∀ i : ℕ, ∀ hi : i < L, C.center i = (B₂.center i).comap (σ₂ i hi.le)
  prop_fld_786 : ∀ i : ℕ, i < L → ∀ x ∈ (B₁.center i).support,
    (B₁.schemesCurvesDef_52 i).base x ∈ Set.range f.base
  prop_fld_468 : ∀ i : ℕ, i < L → ∀ x ∈ (B₂.center i).support,
    (B₂.schemesCurvesDef_52 i).base x ∈ Set.range g.base
  ideal_supp_scheme_le_lem_2 : IsIdealSchemeEqPred8.{u}
  prop_fld_1550 : ∀ i : ℕ, i < L → ∀ J : (B₁.IsAbsEqPred4 i).IdealSheafData,
    (B₁.center i).support ≤ J.support → J ≤ B₁.center i
  prop_fld_1296 : ∀ i : ℕ, i < L → ∀ J : (B₂.IsAbsEqPred4 i).IdealSheafData,
    (B₂.center i).support ≤ J.support → J ≤ B₂.center i
  pullback₁ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (σ₁ (i + 1) hi) (C.schemesCurvesDef_78 i) (B₁.schemesCurvesDef_78 i) (σ₁ i hi.le)
  pullback₂ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (σ₂ (i + 1) hi) (C.schemesCurvesDef_78 i) (B₂.schemesCurvesDef_78 i) (σ₂ i hi.le)
  zero₁ : σ₁ 0 (Nat.zero_le _) ≫ B₁.isoZero.hom = C.isoZero.hom ≫ f
  zero₂ : σ₂ 0 (Nat.zero_le _) ≫ B₂.isoZero.hom = C.isoZero.hom ≫ g

variable {f g : V ⟶ P} {C : SchemesCurvesNs174 V} {B₁ B₂ : SchemesCurvesNs174 P} {L : ℕ}
  {σ₁ : ∀ i : ℕ, i ≤ L → (C.IsAbsEqPred4 i ⟶ B₁.IsAbsEqPred4 i)}
  {σ₂ : ∀ i : ℕ, i ≤ L → (C.IsAbsEqPred4 i ⟶ B₂.IsAbsEqPred4 i)}
  {a : ∀ i : ℕ, (C.IsAbsEqPred4 i).IdealSheafData}

theorem SchemesCurvesNs484.schemes_curves_eq_of_supp_lem (hd : SchemesCurvesNs484 f g C B₁ B₂ L σ₁ σ₂ a)
    (i : ℕ) (hi : i < L) (x : ↥(B₁.IsAbsEqPred4 i)) (hx : x ∈ (B₁.center i).support) :
    ∃ y : ↥(C.IsAbsEqPred4 i), (σ₁ i hi.le).base y = x := by
  have hsq : IsPullback (σ₁ i hi.le) (C.schemesCurvesDef_52 i) (B₁.schemesCurvesDef_52 i) f :=
    schemes_curves_le_of_scheme_lem_22 f C B₁ L σ₁ hd.zero₁ hd.pullback₁ i hi.le
  exact schemes_curves_eq_of_scheme_lem_8 hsq x (hd.prop_fld_786 i hi x hx)

theorem SchemesCurvesNs484.schemes_curves_eq_of_supp_lem_4 (hd : SchemesCurvesNs484 f g C B₁ B₂ L σ₁ σ₂ a)
    (i : ℕ) (hi : i < L) (x : ↥(B₂.IsAbsEqPred4 i)) (hx : x ∈ (B₂.center i).support) :
    ∃ y : ↥(C.IsAbsEqPred4 i), (σ₂ i hi.le).base y = x := by
  have hsq : IsPullback (σ₂ i hi.le) (C.schemesCurvesDef_52 i) (B₂.schemesCurvesDef_52 i) g :=
    schemes_curves_le_of_scheme_lem_22 g C B₂ L σ₂ hd.zero₂ hd.pullback₂ i hi.le
  exact schemes_curves_eq_of_scheme_lem_8 hsq x (hd.prop_fld_468 i hi x hx)

theorem schemes_curves_le_lem_250 (hd : SchemesCurvesNs484 f g C B₁ B₂ L σ₁ σ₂ a) :
    ∀ hi : (0 : ℕ) ≤ L,
      (a 0).subschemeι ≫ σ₁ 0 hi =
        (a 0).subschemeι ≫ σ₂ 0 hi ≫ (B₁.isoZero ≪≫ B₂.isoZero.symm).inv := by
  intro hi
  have h1 : σ₁ 0 hi ≫ B₁.isoZero.hom = C.isoZero.hom ≫ f := hd.zero₁
  have h2 : σ₂ 0 hi ≫ B₂.isoZero.hom = C.isoZero.hom ≫ g := hd.zero₂
  have h0 := hd.val_fld_4164
  rw [← cancel_mono B₁.isoZero.hom]
  simp only [Category.assoc, Iso.trans_inv, Iso.symm_inv, Iso.inv_hom_id, Category.comp_id]
  rw [h1, h2]
  exact h0

def schemesCurvesDef_248 (hd : SchemesCurvesNs484 f g C B₁ B₂ L σ₁ σ₂ a) :
    SchemesCurvesNs452 C B₁ B₂ L σ₁ σ₂ a 0 where
  iso := B₁.isoZero ≪≫ B₂.isoZero.symm
  compat := schemes_curves_le_lem_250 hd

theorem schemes_curves_eq_lem_4014 (hd : SchemesCurvesNs484 f g C B₁ B₂ L σ₁ σ₂ a) :
    (schemesCurvesDef_248 hd).iso.hom ≫ B₂.isoZero.hom = B₁.isoZero.hom := by
  show (B₁.isoZero ≪≫ B₂.isoZero.symm).hom ≫ B₂.isoZero.hom = B₁.isoZero.hom
  simp

theorem SchemesCurvesNs452.schemes_curves_eq_lem_2198 (hd : SchemesCurvesNs484 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : SchemesCurvesNs452 C B₁ B₂ L σ₁ σ₂ a i) :
    (B₂.center i).comap st.iso.hom = B₁.center i := by
  have h_eq_hyp_322 : ∀ y : ↥(C.IsAbsEqPred4 i), y ∈ (C.center i).support →
      (σ₁ i hi.le).base y = st.iso.inv.base ((σ₂ i hi.le).base y) := by
    intro y hy
    have hy2 : y ∈ (a i).support := supp_mem_of_ideal_lem_6 (hd.prop_fld_2208 i hi) y hy
    obtain ⟨z, hz⟩ := schemes_curves_exists_of_ideal_supp_lem_10 (a i) y hy2
    have e1 : ((a i).subschemeι ≫ σ₁ i hi.le).base z
        = ((a i).subschemeι ≫ σ₂ i hi.le ≫ st.iso.inv).base z := by
      rw [st.compat hi.le]
    have e2 : (σ₁ i hi.le).base ((a i).subschemeι.base z)
        = st.iso.inv.base ((σ₂ i hi.le).base ((a i).subschemeι.base z)) := e1
    rw [hz] at e2
    exact e2
  have h1 : (B₁.center i).support ≤ ((B₂.center i).comap st.iso.hom).support := by
    intro x hx
    obtain ⟨y, hy⟩ := hd.schemes_curves_eq_of_supp_lem i hi x hx
    have hyc : y ∈ (C.center i).support := by
      rw [hd.prop_fld_2362 i hi, Scheme.IdealSheafData.supp_mem_of_ideal_lem_30, hy]
      exact hx
    have hy2 : (σ₂ i hi.le).base y ∈ (B₂.center i).support := by
      have := hyc
      rw [hd.prop_fld_1814 i hi, Scheme.IdealSheafData.supp_mem_of_ideal_lem_30] at this
      exact this
    rw [Scheme.IdealSheafData.supp_mem_of_ideal_lem_30]
    have hx' : x = st.iso.inv.base ((σ₂ i hi.le).base y) := by
      rw [← hy]
      exact h_eq_hyp_322 y hyc
    rw [hx', Scheme.inv_hom_apply]
    exact hy2
  have h2 : (B₂.center i).support ≤ ((B₁.center i).comap st.iso.inv).support := by
    intro x hx
    obtain ⟨y, hy⟩ := hd.schemes_curves_eq_of_supp_lem_4 i hi x hx
    have hyc : y ∈ (C.center i).support := by
      rw [hd.prop_fld_1814 i hi, Scheme.IdealSheafData.supp_mem_of_ideal_lem_30, hy]
      exact hx
    have hy1 : (σ₁ i hi.le).base y ∈ (B₁.center i).support := by
      have := hyc
      rw [hd.prop_fld_2362 i hi, Scheme.IdealSheafData.supp_mem_of_ideal_lem_30] at this
      exact this
    rw [Scheme.IdealSheafData.supp_mem_of_ideal_lem_30, ← hy, ← h_eq_hyp_322 y hyc]
    exact hy1
  have h_val_hyp_138 : (B₂.center i).comap st.iso.hom ≤ B₁.center i :=
    hd.prop_fld_1550 i hi _ h1
  have h_sum_hyp_116 : (B₁.center i).comap st.iso.inv ≤ B₂.center i :=
    hd.prop_fld_1296 i hi _ h2
  have h_eq_hyp_6772 : B₁.center i ≤ (B₂.center i).comap st.iso.hom := by
    have hmono : ((B₁.center i).comap st.iso.inv).comap st.iso.hom
        ≤ (B₂.center i).comap st.iso.hom :=
      Scheme.IdealSheafData.comap_mono st.iso.hom h_sum_hyp_116
    rwa [← Scheme.IdealSheafData.comap_comp, st.iso.hom_inv_id,
      Scheme.IdealSheafData.comap_id] at hmono
  exact le_antisymm h_val_hyp_138 h_eq_hyp_6772

theorem SchemesCurvesNs452.schemes_curves_eq_lem_3580 (hd : SchemesCurvesNs484 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : SchemesCurvesNs452 C B₁ B₂ L σ₁ σ₂ a i) :
    ∃ e : B₁.IsAbsEqPred4 (i + 1) ≅ B₂.IsAbsEqPred4 (i + 1),
      e.hom ≫ B₂.schemesCurvesDef_78 i ≫ st.iso.inv = B₁.schemesCurvesDef_78 i := by
  have h2 : SchemesCurvesNs742 (B₂.schemesCurvesDef_78 i ≫ st.iso.symm.hom)
      ((B₂.center i).comap st.iso.symm.inv) :=
    (hd.prop_fld_1342 i hi).schemes_curves_prop_of_ideal_scheme_lem_250 st.iso.symm
  rw [Iso.symm_hom, Iso.symm_inv, SchemesCurvesNs452.schemes_curves_eq_lem_2198 hd hi st] at h2
  exact (hd.prop_fld_928 i hi).schemes_curves_eq_lem_1428 h2

theorem SchemesCurvesNs452.schemes_curves_eq_lem_2132 {i : ℕ} (st : SchemesCurvesNs452 C B₁ B₂ L σ₁ σ₂ a i)
    (e : B₁.IsAbsEqPred4 (i + 1) ≅ B₂.IsAbsEqPred4 (i + 1))
    (he : e.hom ≫ B₂.schemesCurvesDef_78 i ≫ st.iso.inv = B₁.schemesCurvesDef_78 i) :
    e.hom ≫ B₂.schemesCurvesDef_78 i = B₁.schemesCurvesDef_78 i ≫ st.iso.hom := by
  rw [← he]
  simp

def SchemesCurvesNs452.schemesCurvesDef_696 (hd : SchemesCurvesNs484 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : SchemesCurvesNs452 C B₁ B₂ L σ₁ σ₂ a i) :
    B₁.IsAbsEqPred4 (i + 1) ≅ B₂.IsAbsEqPred4 (i + 1) :=
  (SchemesCurvesNs452.schemes_curves_eq_lem_3580 hd hi st).choose

theorem SchemesCurvesNs452.schemes_curves_eq_lem_2688 (hd : SchemesCurvesNs484 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : SchemesCurvesNs452 C B₁ B₂ L σ₁ σ₂ a i) :
    (SchemesCurvesNs452.schemesCurvesDef_696 hd hi st).hom ≫ B₂.schemesCurvesDef_78 i ≫ st.iso.inv = B₁.schemesCurvesDef_78 i :=
  (SchemesCurvesNs452.schemes_curves_eq_lem_3580 hd hi st).choose_spec

theorem SchemesCurvesNs452.schemes_curves_le_lem_24 (hd : SchemesCurvesNs484 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : SchemesCurvesNs452 C B₁ B₂ L σ₁ σ₂ a i) :
    ∀ hj : i + 1 ≤ L,
      (a (i + 1)).subschemeι ≫ σ₁ (i + 1) hj =
        (a (i + 1)).subschemeι ≫ σ₂ (i + 1) hj ≫ (SchemesCurvesNs452.schemesCurvesDef_696 hd hi st).inv := by
  intro hj
  have h_step_hyp_12486 : C.center i = (B₁.center i).comap (σ₁ i hi.le) := hd.prop_fld_2362 i hi
  have hinv : (B₁.center i).comap st.iso.inv = B₂.center i := by
    have h := SchemesCurvesNs452.schemes_curves_eq_lem_2198 hd hi st
    rw [← h, schemes_curves_eq_of_ideal_scheme_lem_846]
  have h_eq_hyp_3804 : (B₁.center i).comap (σ₂ i hi.le ≫ st.iso.inv) = C.center i := by
    rw [Scheme.IdealSheafData.comap_comp, hinv, ← hd.prop_fld_1814 i hi]
  have h_step_hyp_1654 : (B₁.center i).comap (σ₁ i hi.le)
      = (B₁.center i).comap (σ₂ i hi.le ≫ st.iso.inv) := by
    rw [← h_step_hyp_12486, h_eq_hyp_3804]
  have hρ : SchemesCurvesNs742 (C.schemesCurvesDef_78 i) ((B₁.center i).comap (σ₁ i hi.le)) := by
    rw [← h_step_hyp_12486]
    exact hd.prop_fld_962 i hi
  have hf' : σ₁ (i + 1) hj ≫ B₁.schemesCurvesDef_78 i = C.schemesCurvesDef_78 i ≫ σ₁ i hi.le :=
    (hd.pullback₁ i hi).w
  have hspec := SchemesCurvesNs452.schemes_curves_eq_lem_2688 hd hi st
  have core_arithmetic_exists_lem_718 : σ₂ (i + 1) hj ≫ B₂.schemesCurvesDef_78 i = C.schemesCurvesDef_78 i ≫ σ₂ i hi.le :=
    (hd.pullback₂ i hi).w
  have hg' : (σ₂ (i + 1) hj ≫ (SchemesCurvesNs452.schemesCurvesDef_696 hd hi st).inv) ≫ B₁.schemesCurvesDef_78 i
      = C.schemesCurvesDef_78 i ≫ σ₂ i hi.le ≫ st.iso.inv := by
    calc (σ₂ (i + 1) hj ≫ (SchemesCurvesNs452.schemesCurvesDef_696 hd hi st).inv) ≫ B₁.schemesCurvesDef_78 i
        = σ₂ (i + 1) hj ≫ (SchemesCurvesNs452.schemesCurvesDef_696 hd hi st).inv ≫ B₁.schemesCurvesDef_78 i := by
          rw [Category.assoc]
      _ = σ₂ (i + 1) hj ≫ B₂.schemesCurvesDef_78 i ≫ st.iso.inv := by
          rw [← hspec]
          simp
      _ = (σ₂ (i + 1) hj ≫ B₂.schemesCurvesDef_78 i) ≫ st.iso.inv := by rw [Category.assoc]
      _ = C.schemesCurvesDef_78 i ≫ σ₂ i hi.le ≫ st.iso.inv := by rw [core_arithmetic_exists_lem_718, Category.assoc]
  have hc : idealIdealSchemeDef_24 (C.schemesCurvesDef_78 i) ((B₁.center i).comap (σ₁ i hi.le)) * a (i + 1)
      = (a i).comap (C.schemesCurvesDef_78 i) := by
    rw [← h_step_hyp_12486]
    exact hd.prop_fld_1732 i hi
  exact hd.ideal_supp_scheme_le_lem_2 (B₁.IsAbsEqPred4 i) (B₁.IsAbsEqPred4 (i + 1)) (C.IsAbsEqPred4 i) (C.IsAbsEqPred4 (i + 1)) (B₁.schemesCurvesDef_78 i)
    (B₁.center i) (hd.prop_fld_928 i hi) (σ₁ i hi.le) (σ₂ i hi.le ≫ st.iso.inv) h_step_hyp_1654
    (C.schemesCurvesDef_78 i) hρ (σ₁ (i + 1) hj)
    (σ₂ (i + 1) hj ≫ (SchemesCurvesNs452.schemesCurvesDef_696 hd hi st).inv) hf' hg' (a i) (st.compat hi.le)
    (a (i + 1)) hc

def SchemesCurvesNs452.computable_eq_lem_30 (hd : SchemesCurvesNs484 f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : SchemesCurvesNs452 C B₁ B₂ L σ₁ σ₂ a i) :
    SchemesCurvesNs452 C B₁ B₂ L σ₁ σ₂ a (i + 1) where
  iso := SchemesCurvesNs452.schemesCurvesDef_696 hd hi st
  compat := SchemesCurvesNs452.schemes_curves_le_lem_24 hd hi st

private def IsSuppAbsLePred2 (hd : SchemesCurvesNs484 f g C B₁ B₂ L σ₁ σ₂ a) :
    ∀ i : ℕ, i ≤ L → SchemesCurvesNs452 C B₁ B₂ L σ₁ σ₂ a i
  | 0, _ => schemesCurvesDef_248 hd
  | (i + 1), h =>
      SchemesCurvesNs452.computable_eq_lem_30 hd (Nat.lt_of_succ_le h) (IsSuppAbsLePred2 hd i (Nat.le_of_succ_le h))

theorem SchemesCurvesNs174.schemes_curves_prop_of_ideal_supp_lem_4 (B B' : SchemesCurvesNs174 P)
    {φ ψ : V ⟶ P} {D : SchemesCurvesNs174 V}
    (hlift : IsIdealSchemeEqPred8.{u})
    (h₁ : SchemesCurvesNs138 φ D B) (h₂ : SchemesCurvesNs138 ψ D B')
    (h_step_hyp_21980 : ∀ i : ℕ, i < B.length → ∀ x ∈ (B.center i).support,
      (B.schemesCurvesDef_52 i).base x ∈ Set.range φ.base)
    (h_step_hyp_36718 : ∀ i : ℕ, i < B'.length → ∀ x ∈ (B'.center i).support,
      (B'.schemesCurvesDef_52 i).base x ∈ Set.range ψ.base)
    (h_le_hyp_12580 : ∀ i : ℕ, i < B.length → ∀ J : (B.IsAbsEqPred4 i).IdealSheafData,
      (B.center i).support ≤ J.support → J ≤ B.center i)
    (h_step_hyp_17202 : ∀ i : ℕ, i < B'.length → ∀ J : (B'.IsAbsEqPred4 i).IdealSheafData,
      (B'.center i).support ≤ J.support → J ≤ B'.center i)
    (b : ∀ i : ℕ, (D.IsAbsEqPred4 i).IdealSheafData)
    (witt_subspace_eq_zero_lem_174 : (b 0).subschemeι ≫ D.isoZero.hom ≫ φ = (b 0).subschemeι ≫ D.isoZero.hom ≫ ψ)
    (hsucc : ∀ i : ℕ, i < D.length →
      idealIdealSchemeDef_24 (D.schemesCurvesDef_78 i) (D.center i) * b (i + 1) = (b i).comap (D.schemesCurvesDef_78 i))
    (hle : ∀ i : ℕ, i < D.length → b i ≤ D.center i) :
    B.SchemesCurvesNs26 B' := by
  unfold SchemesCurvesNs138 at h₁ h₂
  obtain ⟨h_eq_hyp_296, s₁, matrix_linear_eq_lem_13028, h_step_hyp_7074, hc1⟩ := h₁
  obtain ⟨h_eq_hyp_3682, s₂, hz2, h_step_hyp_33740, norm_le_lem_26⟩ := h₂
  have hd : SchemesCurvesNs484 φ ψ D B B' D.length s₁ s₂ b :=
    { val_fld_4164 := witt_subspace_eq_zero_lem_174
      prop_fld_928 := fun i hi => B.schemes_curves_prop_lem_1402 i (by rw [← h_eq_hyp_296]; exact hi)
      prop_fld_1342 := fun i hi => B'.schemes_curves_prop_lem_1402 i (by rw [← h_eq_hyp_3682]; exact hi)
      prop_fld_962 := fun i hi => D.schemes_curves_prop_lem_1402 i hi
      prop_fld_1732 := hsucc
      prop_fld_2208 := hle
      prop_fld_2362 := fun i hi => hc1 i hi
      prop_fld_1814 := fun i hi => norm_le_lem_26 i hi
      prop_fld_786 := fun i hi => h_step_hyp_21980 i (by rw [← h_eq_hyp_296]; exact hi)
      prop_fld_468 := fun i hi => h_step_hyp_36718 i (by rw [← h_eq_hyp_3682]; exact hi)
      ideal_supp_scheme_le_lem_2 := hlift
      prop_fld_1550 := fun i hi => h_le_hyp_12580 i (by rw [← h_eq_hyp_296]; exact hi)
      prop_fld_1296 := fun i hi => h_step_hyp_17202 i (by rw [← h_eq_hyp_3682]; exact hi)
      pullback₁ := h_step_hyp_7074
      pullback₂ := h_step_hyp_33740
      zero₁ := matrix_linear_eq_lem_13028
      zero₂ := hz2 }
  unfold SchemesCurvesNs174.SchemesCurvesNs26
  refine ⟨h_eq_hyp_296.symm.trans h_eq_hyp_3682,
    fun i hi => (IsSuppAbsLePred2 hd i (le_of_le_of_eq hi h_eq_hyp_296.symm)).iso, ?_, ?_, ?_⟩
  · exact schemes_curves_eq_lem_4014 hd
  · intro i hi
    have zmodZmodDef_138 : i < D.length := by rw [h_eq_hyp_296]; exact hi
    exact SchemesCurvesNs452.schemes_curves_eq_lem_2132 (IsSuppAbsLePred2 hd i zmodZmodDef_138.le)
      (SchemesCurvesNs452.schemesCurvesDef_696 hd zmodZmodDef_138 (IsSuppAbsLePred2 hd i zmodZmodDef_138.le))
      (SchemesCurvesNs452.schemes_curves_eq_lem_2688 hd zmodZmodDef_138 (IsSuppAbsLePred2 hd i zmodZmodDef_138.le))
  · intro i hi
    have zmodZmodDef_138 : i < D.length := by rw [h_eq_hyp_296]; exact hi
    exact SchemesCurvesNs452.schemes_curves_eq_lem_2198 hd zmodZmodDef_138 (IsSuppAbsLePred2 hd i zmodZmodDef_138.le)

end SchemesCurvesNs936

end
