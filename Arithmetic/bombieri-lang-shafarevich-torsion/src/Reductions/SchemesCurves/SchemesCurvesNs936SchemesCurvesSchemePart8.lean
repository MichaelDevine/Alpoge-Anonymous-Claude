import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs16IdealSubmoduleMem
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

variable {W Y : Scheme.{u}}

private theorem schemes_curves_prop_of_scheme_lem_276 {X₁ X₂ X₃ X₄ : Scheme.{u}} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃}
    {f : X₂ ⟶ X₄} {h : X₃ ⟶ X₄} (sq : IsPullback p q f h)
    (hh : AlgebraicGeometry.Flat h) : AlgebraicGeometry.Flat p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) sq.flip hh

private theorem surj_prop_of_scheme_lem_20 {X₁ X₂ X₃ X₄ : Scheme.{u}} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃}
    {f : X₂ ⟶ X₄} {h : X₃ ⟶ X₄} (sq : IsPullback p q f h)
    (hh : AlgebraicGeometry.Surjective h) : AlgebraicGeometry.Surjective p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Surjective) sq.flip hh

theorem schemes_curves_prop_of_surj_lem_18 (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] (t : SchemesCurvesNs174 W) (s : SchemesCurvesNs174 Y) (L : ℕ)
    (γ : ∀ i : ℕ, i ≤ L → (t.IsAbsEqPred4 i ⟶ s.IsAbsEqPred4 i))
    (witt_subspace_eq_zero_lem_174 : γ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (hsq : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (γ (i + 1) hi) (t.schemesCurvesDef_78 i) (s.schemesCurvesDef_78 i) (γ i hi.le)) :
    ∀ i : ℕ, ∀ hi : i ≤ L,
      AlgebraicGeometry.Flat (γ i hi) ∧ AlgebraicGeometry.Surjective (γ i hi) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have tendsto_norm_eq_lem_4 : IsPullback (γ 0 hi) t.isoZero.hom s.isoZero.hom g :=
      (IsPullback.of_horiz_isIso (CommSq.mk witt_subspace_eq_zero_lem_174.symm)).flip
    exact ⟨schemes_curves_prop_of_scheme_lem_276 tendsto_norm_eq_lem_4 inferInstance, surj_prop_of_scheme_lem_20 tendsto_norm_eq_lem_4 inferInstance⟩
  | succ n ih =>
    intro hi
    have hn : n < L := hi
    obtain ⟨hf, hs⟩ := ih hn.le
    exact ⟨schemes_curves_prop_of_scheme_lem_276 (hsq n hn) hf, surj_prop_of_scheme_lem_20 (hsq n hn) hs⟩

structure SchemesCurvesNs604 (t₁ t₂ : SchemesCurvesNs174 W) (s₁ s₂ : SchemesCurvesNs174 Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.IsAbsEqPred4 i ⟶ s₁.IsAbsEqPred4 i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.IsAbsEqPred4 i ⟶ s₂.IsAbsEqPred4 i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.IsAbsEqPred4 i ≅ t₂.IsAbsEqPred4 i)) (i : ℕ) where
  iso : s₁.IsAbsEqPred4 i ≅ s₂.IsAbsEqPred4 i
  compat : ∀ hi : i ≤ L, γ₁ i hi ≫ iso.hom = (φ i hi).hom ≫ γ₂ i hi

structure SchemesCurvesStruct2 (g : W ⟶ Y) (t₁ t₂ : SchemesCurvesNs174 W) (s₁ s₂ : SchemesCurvesNs174 Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.IsAbsEqPred4 i ⟶ s₁.IsAbsEqPred4 i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.IsAbsEqPred4 i ⟶ s₂.IsAbsEqPred4 i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.IsAbsEqPred4 i ≅ t₂.IsAbsEqPred4 i)) : Prop where
  prop_fld_1520 : ∀ i : ℕ, i < L → SchemesCurvesNs742 (s₁.schemesCurvesDef_78 i) (s₁.center i)
  prop_fld_740 : ∀ i : ℕ, i < L → SchemesCurvesNs742 (s₂.schemesCurvesDef_78 i) (s₂.center i)
  prop_fld_676 : ∀ i : ℕ, ∀ hi : i < L, t₁.center i = (s₁.center i).comap (γ₁ i hi.le)
  prop_fld_714 : ∀ i : ℕ, ∀ hi : i < L, t₂.center i = (s₂.center i).comap (γ₂ i hi.le)
  prop_fld_1596 : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Flat (γ₁ i hi)
  prop_fld_296 : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₁ (i + 1) hi) (t₁.schemesCurvesDef_78 i) (s₁.schemesCurvesDef_78 i) (γ₁ i hi.le)
  prop_fld_1802 : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₂ (i + 1) hi) (t₂.schemesCurvesDef_78 i) (s₂.schemesCurvesDef_78 i) (γ₂ i hi.le)
  val_fld_4898 : γ₁ 0 (Nat.zero_le _) ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g
  val_fld_36 : γ₂ 0 (Nat.zero_le _) ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g
  prop_fld_448 : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Surjective (γ₁ i hi)
  prop_fld_1810 : ∀ i : ℕ, i < L → SchemesCurvesNs742 (t₁.schemesCurvesDef_78 i) (t₁.center i)
  prop_fld_1240 : ∀ i : ℕ, ∀ hi : i < L, (t₂.center i).comap (φ i hi.le).hom = t₁.center i
  val_fld_1316 : (φ 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom
  prop_fld_1468 : ∀ i : ℕ, ∀ hi : i < L,
    (φ (i + 1) hi).hom ≫ t₂.schemesCurvesDef_78 i = t₁.schemesCurvesDef_78 i ≫ (φ i hi.le).hom

theorem schemes_curves_le_lem_434 {g : W ⟶ Y} {t₁ t₂ : SchemesCurvesNs174 W} {s₁ s₂ : SchemesCurvesNs174 Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.IsAbsEqPred4 i ⟶ s₁.IsAbsEqPred4 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.IsAbsEqPred4 i ⟶ s₂.IsAbsEqPred4 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.IsAbsEqPred4 i ≅ t₂.IsAbsEqPred4 i)}
    (hd : SchemesCurvesStruct2 g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) :
    ∀ hi : (0 : ℕ) ≤ L,
      γ₁ 0 hi ≫ (s₁.isoZero ≪≫ s₂.isoZero.symm).hom = (φ 0 hi).hom ≫ γ₂ 0 hi := by
  intro hi
  have h1 : γ₁ 0 hi ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g := hd.val_fld_4898
  have h2 : γ₂ 0 hi ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g := hd.val_fld_36
  have h3 : (φ 0 hi).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom := hd.val_fld_1316
  have key : (γ₁ 0 hi ≫ (s₁.isoZero ≪≫ s₂.isoZero.symm).hom) ≫ s₂.isoZero.hom
      = ((φ 0 hi).hom ≫ γ₂ 0 hi) ≫ s₂.isoZero.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h1, h2, ← Category.assoc, h3]
  exact (cancel_mono s₂.isoZero.hom).mp key

def schemesCurvesDef_802 {g : W ⟶ Y} {t₁ t₂ : SchemesCurvesNs174 W} {s₁ s₂ : SchemesCurvesNs174 Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.IsAbsEqPred4 i ⟶ s₁.IsAbsEqPred4 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.IsAbsEqPred4 i ⟶ s₂.IsAbsEqPred4 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.IsAbsEqPred4 i ≅ t₂.IsAbsEqPred4 i)}
    (hd : SchemesCurvesStruct2 g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) :
    SchemesCurvesNs604 t₁ t₂ s₁ s₂ L γ₁ γ₂ φ 0 where
  iso := s₁.isoZero ≪≫ s₂.isoZero.symm
  compat := schemes_curves_le_lem_434 hd

theorem SchemesCurvesNs604.schemes_curves_eq_lem_2198 {g : W ⟶ Y} {t₁ t₂ : SchemesCurvesNs174 W} {s₁ s₂ : SchemesCurvesNs174 Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.IsAbsEqPred4 i ⟶ s₁.IsAbsEqPred4 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.IsAbsEqPred4 i ⟶ s₂.IsAbsEqPred4 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.IsAbsEqPred4 i ≅ t₂.IsAbsEqPred4 i)}
    (hd : SchemesCurvesStruct2 g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : SchemesCurvesNs604 t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    (s₂.center i).comap st.iso.hom = s₁.center i := by
  have := hd.prop_fld_1596 i hi.le
  have := hd.prop_fld_448 i hi.le
  refine SchemesCurvesNs16.schemes_curves_eq_of_ideal_surj_lem_2 (γ₁ i hi.le) _ _ ?_
  rw [← Scheme.IdealSheafData.comap_comp, st.compat hi.le, Scheme.IdealSheafData.comap_comp,
    ← hd.prop_fld_714 i hi, hd.prop_fld_1240 i hi]
  exact hd.prop_fld_676 i hi

theorem SchemesCurvesNs604.schemes_curves_eq_lem_3580 {g : W ⟶ Y} {t₁ t₂ : SchemesCurvesNs174 W} {s₁ s₂ : SchemesCurvesNs174 Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.IsAbsEqPred4 i ⟶ s₁.IsAbsEqPred4 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.IsAbsEqPred4 i ⟶ s₂.IsAbsEqPred4 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.IsAbsEqPred4 i ≅ t₂.IsAbsEqPred4 i)}
    (hd : SchemesCurvesStruct2 g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : SchemesCurvesNs604 t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    ∃ e : s₁.IsAbsEqPred4 (i + 1) ≅ s₂.IsAbsEqPred4 (i + 1),
      e.hom ≫ s₂.schemesCurvesDef_78 i ≫ st.iso.inv = s₁.schemesCurvesDef_78 i := by
  have h2 := (hd.prop_fld_740 i hi).schemes_curves_prop_of_ideal_scheme_lem_250 st.iso.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rw [SchemesCurvesNs604.schemes_curves_eq_lem_2198 hd hi st] at h2
  exact (hd.prop_fld_1520 i hi).schemes_curves_eq_lem_1428 h2

theorem SchemesCurvesNs604.schemes_curves_eq_lem_2132 {t₁ t₂ : SchemesCurvesNs174 W} {s₁ s₂ : SchemesCurvesNs174 Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.IsAbsEqPred4 i ⟶ s₁.IsAbsEqPred4 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.IsAbsEqPred4 i ⟶ s₂.IsAbsEqPred4 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.IsAbsEqPred4 i ≅ t₂.IsAbsEqPred4 i)}
    {i : ℕ} (st : SchemesCurvesNs604 t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i)
    (e : s₁.IsAbsEqPred4 (i + 1) ≅ s₂.IsAbsEqPred4 (i + 1))
    (he : e.hom ≫ s₂.schemesCurvesDef_78 i ≫ st.iso.inv = s₁.schemesCurvesDef_78 i) :
    e.hom ≫ s₂.schemesCurvesDef_78 i = s₁.schemesCurvesDef_78 i ≫ st.iso.hom := by
  rw [← he]
  simp

private def IsSchemeSchemeLePred {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) (i : ℕ) (hi : i ≤ 0) : A i ≅ B i :=
  Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j)) (Nat.le_zero.mp hi)) x

private theorem schemes_curves_eq_of_scheme_lem_424 {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) {hi : (0 : ℕ) ≤ 0} :
    IsSchemeSchemeLePred x 0 hi = x := rfl

private def schemeDef_262 {A B : ℕ → Scheme.{u}} (N : ℕ) (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i))
    (x : A (N + 1) ≅ B (N + 1)) (i : ℕ) (hi : i ≤ N + 1) : A i ≅ B i :=
  if h : i ≤ N then e i h
  else Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j))
    (Nat.le_antisymm hi (Nat.not_le.mp h))) x

private theorem schemes_curves_eq_of_scheme_lem_372 {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {i : ℕ} {hi : i ≤ N + 1}
    (h : i ≤ N) : schemeDef_262 N e x i hi = e i h := dif_pos h

private theorem schemes_curves_eq_of_scheme_lem_238 {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {hi : N + 1 ≤ N + 1} :
    schemeDef_262 N e x (N + 1) hi = x := dif_neg (Nat.not_succ_le_self N)

private theorem schemes_curves_le_lem_26 {g : W ⟶ Y} {t₁ t₂ : SchemesCurvesNs174 W} {s₁ s₂ : SchemesCurvesNs174 Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.IsAbsEqPred4 i ⟶ s₁.IsAbsEqPred4 i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.IsAbsEqPred4 i ⟶ s₂.IsAbsEqPred4 i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.IsAbsEqPred4 i ≅ t₂.IsAbsEqPred4 i)}
    (hd : SchemesCurvesStruct2 g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) (N : ℕ) :
    ∀ hN : N ≤ L, ∃ e : ∀ i : ℕ, i ≤ N → (s₁.IsAbsEqPred4 i ≅ s₂.IsAbsEqPred4 i),
      ((e 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom) ∧
      (∀ i : ℕ, ∀ hi : i < N,
        (e (i + 1) hi).hom ≫ s₂.schemesCurvesDef_78 i = s₁.schemesCurvesDef_78 i ≫ (e i hi.le).hom) ∧
      (∀ i : ℕ, ∀ hi : i ≤ N,
        γ₁ i (hi.trans hN) ≫ (e i hi).hom
          = (φ i (hi.trans hN)).hom ≫ γ₂ i (hi.trans hN)) := by
  induction N with
  | zero =>
    intro hN
    refine ⟨IsSchemeSchemeLePred (A := fun i : ℕ => s₁.IsAbsEqPred4 i) (B := fun i : ℕ => s₂.IsAbsEqPred4 i)
      (s₁.isoZero ≪≫ s₂.isoZero.symm), ?_, ?_, ?_⟩
    · rw [schemes_curves_eq_of_scheme_lem_424]
      simp
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rw [schemes_curves_eq_of_scheme_lem_424]
      exact schemes_curves_le_lem_434 hd (hi.trans hN)
  | succ N ih =>
    intro hN
    have h_ne_zero_hyp_354 : N < L := hN
    obtain ⟨e, h0, h_step_hyp_47202, hc⟩ := ih h_ne_zero_hyp_354.le
    have h_step_hyp_46526 : γ₁ N h_ne_zero_hyp_354.le ≫ (e N (Nat.le_refl N)).hom
        = (φ N h_ne_zero_hyp_354.le).hom ≫ γ₂ N h_ne_zero_hyp_354.le := hc N (Nat.le_refl N)
    let st : SchemesCurvesNs604 t₁ t₂ s₁ s₂ L γ₁ γ₂ φ N :=
      { iso := e N (Nat.le_refl N)
        compat := fun _ => h_step_hyp_46526 }
    obtain ⟨x, hx⟩ := SchemesCurvesNs604.schemes_curves_eq_lem_3580 hd h_ne_zero_hyp_354 st
    have h_eq_hyp_5754 : x.hom ≫ s₂.schemesCurvesDef_78 N = s₁.schemesCurvesDef_78 N ≫ (e N (Nat.le_refl N)).hom :=
      SchemesCurvesNs604.schemes_curves_eq_lem_2132 st x hx
    refine ⟨schemeDef_262 (A := fun i : ℕ => s₁.IsAbsEqPred4 i) (B := fun i : ℕ => s₂.IsAbsEqPred4 i) N e x,
      ?_, ?_, ?_⟩
    · rw [schemes_curves_eq_of_scheme_lem_372 N e x (Nat.zero_le N)]
      exact h0
    · intro i hi
      rcases Nat.lt_or_ge i N with h | h
      · rw [schemes_curves_eq_of_scheme_lem_372 N e x (Nat.succ_le_of_lt h), schemes_curves_eq_of_scheme_lem_372 N e x h.le]
        exact h_step_hyp_47202 i h
      · obtain rfl : i = N := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) h
        rw [schemes_curves_eq_of_scheme_lem_238, schemes_curves_eq_of_scheme_lem_372 _ _ _ (Nat.le_refl _)]
        exact h_eq_hyp_5754
    · intro i hi
      rcases Nat.lt_or_ge i (N + 1) with h | h
      · have convexMeasureDef_912 : i ≤ N := Nat.lt_succ_iff.mp h
        rw [schemes_curves_eq_of_scheme_lem_372 N e x convexMeasureDef_912]
        exact hc i convexMeasureDef_912
      · obtain rfl : i = N + 1 := Nat.le_antisymm hi h
        rw [schemes_curves_eq_of_scheme_lem_238]
        have ha : (γ₁ (N + 1) h_ne_zero_hyp_354 ≫ x.hom) ≫ s₂.schemesCurvesDef_78 N
            = t₁.schemesCurvesDef_78 N ≫ (φ N h_ne_zero_hyp_354.le).hom ≫ γ₂ N h_ne_zero_hyp_354.le := by
          rw [Category.assoc, h_eq_hyp_5754, ← Category.assoc, (hd.prop_fld_296 N h_ne_zero_hyp_354).w,
            Category.assoc, h_step_hyp_46526]
        have hb : ((φ (N + 1) h_ne_zero_hyp_354).hom ≫ γ₂ (N + 1) h_ne_zero_hyp_354) ≫ s₂.schemesCurvesDef_78 N
            = t₁.schemesCurvesDef_78 N ≫ (φ N h_ne_zero_hyp_354.le).hom ≫ γ₂ N h_ne_zero_hyp_354.le := by
          rw [Category.assoc, (hd.prop_fld_1802 N h_ne_zero_hyp_354).w, ← Category.assoc,
            hd.prop_fld_1468 N h_ne_zero_hyp_354, Category.assoc]
        have core_arithmetic_eq_of_sum_lem_78 : (s₂.center N).comap
            (t₁.schemesCurvesDef_78 N ≫ (φ N h_ne_zero_hyp_354.le).hom ≫ γ₂ N h_ne_zero_hyp_354.le)
            = (t₁.center N).comap (t₁.schemesCurvesDef_78 N) := by
          rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
            ← hd.prop_fld_714 N h_ne_zero_hyp_354, hd.prop_fld_1240 N h_ne_zero_hyp_354]
        have h_step_hyp_53988 : SchemesCurvesNs714 ((s₂.center N).comap
            (t₁.schemesCurvesDef_78 N ≫ (φ N h_ne_zero_hyp_354.le).hom ≫ γ₂ N h_ne_zero_hyp_354.le)) := by
          rw [core_arithmetic_eq_of_sum_lem_78]
          exact (hd.prop_fld_1810 N h_ne_zero_hyp_354).1
        exact (hd.prop_fld_740 N h_ne_zero_hyp_354).inj_eq_of_mvpoly_poly_lem h_step_hyp_53988 ha hb

theorem SchemesCurvesNs138.core_arithmetic_prop_lem_28 {g : W ⟶ Y} [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] {t₁ t₂ : SchemesCurvesNs174 W} {s₁ s₂ : SchemesCurvesNs174 Y}
    (h₁ : SchemesCurvesNs138 g t₁ s₁) (h₂ : SchemesCurvesNs138 g t₂ s₂)
    (he : t₁.SchemesCurvesNs26 t₂) : s₁.SchemesCurvesNs26 s₂ := by
  obtain ⟨h_eq_hyp_6676, σ₁, h_step_hyp_50954, h_step_hyp_7882, h_step_hyp_3298⟩ := h₁
  obtain ⟨h_eq_hyp_2596, σ₂, h_step_hyp_38538, h_step_hyp_48798, h_step_hyp_56710⟩ := h₂
  obtain ⟨h_step_hyp_12048, φ, h_ne_zero_hyp_34, h_step_hyp_26648, hφc⟩ := he
  have matrix_eq_lem_1888 := schemes_curves_prop_of_surj_lem_18 g t₁ s₁ t₁.length σ₁ h_step_hyp_50954 h_step_hyp_7882
  have hd : SchemesCurvesStruct2 g t₁ t₂ s₁ s₂ t₁.length σ₁
      (fun i hi => σ₂ i (le_of_le_of_eq hi h_step_hyp_12048)) φ := by
    refine ⟨fun i hi => s₁.schemes_curves_prop_lem_1402 i (by omega),
      fun i hi => s₂.schemes_curves_prop_lem_1402 i (by omega),
      h_step_hyp_3298, fun i hi => h_step_hyp_56710 i (by omega),
      fun i hi => (matrix_eq_lem_1888 i hi).1, h_step_hyp_7882, fun i hi => h_step_hyp_48798 i (by omega),
      h_step_hyp_50954, h_step_hyp_38538, fun i hi => (matrix_eq_lem_1888 i hi).2,
      fun i hi => t₁.schemes_curves_prop_lem_1402 i hi, hφc, h_ne_zero_hyp_34, h_step_hyp_26648⟩
  obtain ⟨e, h0, h_step_hyp_47202, hc⟩ := schemes_curves_le_lem_26 hd t₁.length (Nat.le_refl _)
  refine ⟨by omega, fun i hi => e i (by omega), h0, ?_, ?_⟩
  · intro i hi
    exact h_step_hyp_47202 i (by omega)
  · intro i hi
    have h_mem_hyp_4128 : i < t₁.length := by omega
    exact SchemesCurvesNs604.schemes_curves_eq_lem_2198 hd h_mem_hyp_4128
      { iso := e i h_mem_hyp_4128.le, compat := fun _ => hc i h_mem_hyp_4128.le }

end SchemesCurvesNs936

end
