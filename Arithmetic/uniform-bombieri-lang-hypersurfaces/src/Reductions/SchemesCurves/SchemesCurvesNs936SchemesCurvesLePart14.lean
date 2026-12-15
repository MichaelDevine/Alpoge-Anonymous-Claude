import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves874
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

namespace SchemesCurvesNs174

private theorem schemes_curves_le_of_scheme_lem_16 {X' X : Scheme.{u}} (t : SchemesCurvesNs174 X')
    (s : SchemesCurvesNs174 X) (hlen : t.length = s.length)
    (prop_fld_860 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (a : ℕ) :
    t.IsSchemesCurvesNePred a ≤ s.IsSchemesCurvesNePred a := by
  refine t.schemes_curves_le_lem_310 (s.schemes_curves_ne_lem_46 a) ?_
  rcases s.schemes_curves_ne_lem_26 a with hd | hd
  · by_cases hlt : s.IsSchemesCurvesNePred a < s.length
    · exact Or.inl fun hc => hd ((prop_fld_860 _ hlt).mp hc)
    · exact Or.inr (by omega)
  · exact Or.inr (by omega)

theorem schemes_curves_eq_of_scheme_lem_732 {X' X : Scheme.{u}} (t : SchemesCurvesNs174 X') (s : SchemesCurvesNs174 X)
    (hlen : t.length = s.length)
    (prop_fld_860 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (a : ℕ) :
    t.IsSchemesCurvesNePred a = s.IsSchemesCurvesNePred a :=
  le_antisymm (schemes_curves_le_of_scheme_lem_16 t s hlen prop_fld_860 a)
    (schemes_curves_le_of_scheme_lem_16 s t hlen.symm (fun i hi => (prop_fld_860 i (by omega)).symm) a)

theorem schemes_curves_eq_of_scheme_lem_262 {X' X : Scheme.{u}} (t : SchemesCurvesNs174 X') (s : SchemesCurvesNs174 X)
    (hlen : t.length = s.length)
    (prop_fld_860 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (j : ℕ) :
    t.schemesCurvesDef_652 j = s.schemesCurvesDef_652 j := by
  induction j with
  | zero =>
      rw [schemes_curves_eq_lem_1084, schemes_curves_eq_lem_1084]
      exact schemes_curves_eq_of_scheme_lem_732 t s hlen prop_fld_860 0
  | succ j ih =>
      rw [schemes_curves_eq_lem_1786, schemes_curves_eq_lem_1786, ih]
      exact schemes_curves_eq_of_scheme_lem_732 t s hlen prop_fld_860 _

private theorem schemes_curves_le_of_scheme_lem_112 {X' X : Scheme.{u}} (t : SchemesCurvesNs174 X')
    (s : SchemesCurvesNs174 X) (hlen : t.length = s.length)
    (prop_fld_860 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) :
    t.IsSchemesCurvesLePred46 ≤ s.IsSchemesCurvesLePred46 := by
  by_contra hc
  push Not at hc
  have h1 : t.schemesCurvesDef_652 s.IsSchemesCurvesLePred46 < t.length := t.schemes_curves_lt_lem_88 hc
  have h2 : s.schemesCurvesDef_652 s.IsSchemesCurvesLePred46 = s.length := s.schemes_curves_eq_lem_1168
  have h3 := schemes_curves_eq_of_scheme_lem_262 t s hlen prop_fld_860 s.IsSchemesCurvesLePred46
  omega

theorem schemes_curves_eq_of_scheme_lem_640 {X' X : Scheme.{u}} (t : SchemesCurvesNs174 X') (s : SchemesCurvesNs174 X)
    (hlen : t.length = s.length)
    (prop_fld_860 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) :
    t.IsSchemesCurvesLePred46 = s.IsSchemesCurvesLePred46 :=
  le_antisymm (schemes_curves_le_of_scheme_lem_112 t s hlen prop_fld_860)
    (schemes_curves_le_of_scheme_lem_112 s t hlen.symm (fun i hi => (prop_fld_860 i (by omega)).symm))

private theorem schemes_curves_eq_of_scheme_lem_116 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) {a b : ℕ} (h : a ≤ b)
    (h' : a = b) : s.ideal_prime_eq_zero_lem h = eqToHom (congrArg s.IsAbsEqPred4 h'.symm) := by
  subst h'
  rw [s.schemes_curves_eq_lem_2952 h, eqToHom_refl]

private theorem schemes_curves_eq_of_scheme_lem_326 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
    eqToHom (congrArg s.IsAbsEqPred4 hb) ≫ s.ideal_prime_eq_zero_lem h' = s.ideal_prime_eq_zero_lem h ≫ eqToHom (congrArg s.IsAbsEqPred4 ha) := by
  subst ha
  subst hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem schemes_curves_eq_of_scheme_lem_850 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) {a b : ℕ} (h : a = b) :
    eqToHom (congrArg s.IsAbsEqPred4 h) ≫ s.schemesCurvesDef_52 b = s.schemesCurvesDef_52 a := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

private theorem schemes_curves_eq_of_scheme_lem_810 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) {a b : ℕ} (h : a = b) :
    (s.center b).comap (eqToHom (congrArg s.IsAbsEqPred4 h)) = s.center a := by
  subst h
  simp

theorem schemes_curves_prop_of_scheme_lem_20 {X : Scheme.{u}} (t : SchemesCurvesNs174 X)
    (h : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) : t.schemesCurvesDef_272.SchemesCurvesNs26 t := by
  have hnext : ∀ a : ℕ, t.IsSchemesCurvesNePred a = a := by
    intro a
    refine le_antisymm (t.schemes_curves_le_lem_310 le_rfl ?_) (t.schemes_curves_ne_lem_46 a)
    by_cases ha : a < t.length
    · exact Or.inl (h a ha)
    · exact Or.inr (by omega)
  have h_step_hyp_38038 : ∀ j : ℕ, t.schemesCurvesDef_652 j = j := by
    intro j
    induction j with
    | zero => rw [t.schemes_curves_eq_lem_1084, hnext]
    | succ j ih => rw [t.schemes_curves_eq_lem_1786, hnext, ih]
  have h_step_hyp_988 : t.schemesCurvesDef_272.length = t.length := by
    have h2 := t.schemes_curves_eq_lem_1168
    rw [h_step_hyp_38038] at h2
    exact h2
  have h1 : (eqToIso (congrArg t.IsAbsEqPred4 (h_step_hyp_38038 0))).hom ≫ t.isoZero.hom = t.schemesCurvesDef_272.isoZero.hom := by
    rw [t.schemes_curves_le_lem_228, t.schemes_curves_eq_lem_644, t.schemes_curves_eq_lem_2214,
      t.schemes_curves_eq_of_scheme_lem_116 _ (h_step_hyp_38038 0).symm]
    rfl
  have h2 : ∀ i : ℕ, i < t.schemesCurvesDef_272.length →
      (eqToIso (congrArg t.IsAbsEqPred4 (h_step_hyp_38038 (i + 1)))).hom ≫ t.schemesCurvesDef_78 i
        = t.schemesCurvesDef_272.schemesCurvesDef_78 i ≫ (eqToIso (congrArg t.IsAbsEqPred4 (h_step_hyp_38038 i))).hom := by
    intro i _
    rw [t.schemes_curves_eq_lem_1712, t.schemes_curves_eq_lem_2434]
    exact t.schemes_curves_eq_of_scheme_lem_326 (h_step_hyp_38038 i) (h_step_hyp_38038 (i + 1)) _ _
  have h3 : ∀ i : ℕ, i < t.schemesCurvesDef_272.length →
      (t.center i).comap (eqToIso (congrArg t.IsAbsEqPred4 (h_step_hyp_38038 i))).hom = t.schemesCurvesDef_272.center i := by
    intro i _
    exact t.schemes_curves_eq_of_scheme_lem_810 (h_step_hyp_38038 i)
  unfold SchemesCurvesNs174.SchemesCurvesNs26
  exact ⟨h_step_hyp_988, fun i _ => eqToIso (congrArg t.IsAbsEqPred4 (h_step_hyp_38038 i)), h1, h2, h3⟩

theorem schemes_curves_prop_of_scheme_lem_326 {X : Scheme.{u}} (t : SchemesCurvesNs174 X) :
    t.schemesCurvesDef_272.schemesCurvesDef_272.SchemesCurvesNs26 t.schemesCurvesDef_272 :=
  t.schemesCurvesDef_272.schemes_curves_prop_of_scheme_lem_20 (fun _ hi => t.schemes_curves_ne_lem_44 hi)

end SchemesCurvesNs174

private theorem schemes_curves_prop_of_scheme_lem_24 {P Y X Z X' Z' : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (hX : X = X') (IsConvexMeasureExistsPred82 : Z = Z') {f' : X' ⟶ Z'}
    (hf : eqToHom hX ≫ f' = f ≫ eqToHom IsConvexMeasureExistsPred82) :
    IsPullback (fst ≫ eqToHom hX) snd f' (g ≫ eqToHom IsConvexMeasureExistsPred82) := by
  subst hX
  subst IsConvexMeasureExistsPred82
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf ⊢
  rw [hf]
  exact h

private theorem schemes_curves_eq_of_scheme_lem_142 {X' X : Scheme.{u}} (t : SchemesCurvesNs174 X')
    (s : SchemesCurvesNs174 X) {a b : ℕ} (hab : a = b) (f : t.IsAbsEqPred4 a ⟶ s.IsAbsEqPred4 a)
    (hf : t.center a = (s.center a).comap f) :
    t.center a = (s.center b).comap (f ≫ eqToHom (congrArg s.IsAbsEqPred4 hab)) := by
  subst hab
  simp only [eqToHom_refl, Category.comp_id]
  exact hf

theorem SchemesCurvesNs138.schemesCurvesDef_272 {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g] {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (h : SchemesCurvesNs138 g t s) :
    SchemesCurvesNs138 g t.schemesCurvesDef_272 s.schemesCurvesDef_272 := by
  have hiff : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤) :=
    fun i hi => h.schemes_curves_iff_of_surj_scheme_lem i hi
  have hlen : t.length = s.length := h.schemes_curves_eq_of_supp_scheme_lem
  have h_step_hyp_38038 : ∀ j : ℕ, t.schemesCurvesDef_652 j = s.schemesCurvesDef_652 j := SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_262 t s hlen hiff
  have h_step_hyp_988 : t.IsSchemesCurvesLePred46 = s.IsSchemesCurvesLePred46 := SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_640 t s hlen hiff
  unfold SchemesCurvesNs138 at h ⊢
  obtain ⟨-, σ, witt_subspace_eq_zero_lem_174, core_arithmetic_exists_lem_630, prop_fld_860⟩ := h
  have h_step_hyp_11072 := schemes_curves_le_of_scheme_lem_22 g t s t.length σ witt_subspace_eq_zero_lem_174 core_arithmetic_exists_lem_630
  have h_step_hyp_8128 := schemes_curves_le_of_scheme_lem_84 t s t.length σ core_arithmetic_exists_lem_630
  have h1 : (σ (t.schemesCurvesDef_652 0) (t.schemes_curves_le_lem_28 (Nat.zero_le _)) ≫
        eqToHom (congrArg s.IsAbsEqPred4 (h_step_hyp_38038 0))) ≫ s.schemesCurvesDef_272.isoZero.hom
      = t.schemesCurvesDef_272.isoZero.hom ≫ g := by
    rw [s.schemes_curves_le_lem_228, t.schemes_curves_le_lem_228, s.schemes_curves_eq_lem_644, t.schemes_curves_eq_lem_644,
      Category.assoc, SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_850 s (h_step_hyp_38038 0)]
    exact (h_step_hyp_11072 (t.schemesCurvesDef_652 0) (t.schemes_curves_le_lem_28 (Nat.zero_le _))).w
  have h2 : ∀ j : ℕ, ∀ hj : j < t.schemesCurvesDef_272.length,
      IsPullback
        (σ (t.schemesCurvesDef_652 (j + 1)) (t.schemes_curves_le_lem_28 hj) ≫
          eqToHom (congrArg s.IsAbsEqPred4 (h_step_hyp_38038 (j + 1))))
        (t.schemesCurvesDef_272.schemesCurvesDef_78 j) (s.schemesCurvesDef_272.schemesCurvesDef_78 j)
        (σ (t.schemesCurvesDef_652 j) (t.schemes_curves_le_lem_28 (le_of_lt hj)) ≫
          eqToHom (congrArg s.IsAbsEqPred4 (h_step_hyp_38038 j))) := by
    intro j hj
    rw [t.schemes_curves_eq_lem_1712, s.schemes_curves_eq_lem_1712]
    exact schemes_curves_prop_of_scheme_lem_24
      (h_step_hyp_8128 (t.schemesCurvesDef_652 j) (t.schemesCurvesDef_652 (j + 1)) (t.mono_le_lem_74 (Nat.le_succ j))
        (t.schemes_curves_le_lem_28 hj))
      (congrArg s.IsAbsEqPred4 (h_step_hyp_38038 (j + 1))) (congrArg s.IsAbsEqPred4 (h_step_hyp_38038 j))
      (SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_326 s (h_step_hyp_38038 j) (h_step_hyp_38038 (j + 1))
        (t.mono_le_lem_74 (Nat.le_succ j)) (s.mono_le_lem_74 (Nat.le_succ j)))
  have h3 : ∀ j : ℕ, ∀ hj : j < t.schemesCurvesDef_272.length,
      t.schemesCurvesDef_272.center j = (s.schemesCurvesDef_272.center j).comap
        (σ (t.schemesCurvesDef_652 j) (t.schemes_curves_le_lem_28 (le_of_lt hj)) ≫
          eqToHom (congrArg s.IsAbsEqPred4 (h_step_hyp_38038 j))) := by
    intro j hj
    exact schemes_curves_eq_of_scheme_lem_142 t s (h_step_hyp_38038 j)
      (σ (t.schemesCurvesDef_652 j) (t.schemes_curves_le_lem_28 (le_of_lt hj)))
      (prop_fld_860 (t.schemesCurvesDef_652 j) (t.schemes_curves_lt_lem_88 hj))
  exact ⟨h_step_hyp_988, fun j hj => σ (t.schemesCurvesDef_652 j) (t.schemes_curves_le_lem_28 hj) ≫
    eqToHom (congrArg s.IsAbsEqPred4 (h_step_hyp_38038 j)), h1, h2, h3⟩

private theorem schemes_curves_prop_of_scheme_lem_254 {X : Scheme.{u}} {B B' : SchemesCurvesNs174 X}
    (h : B.SchemesCurvesNs26 B') : SchemesCurvesNs138 (𝟙 X) B B' := by
  unfold SchemesCurvesNs174.SchemesCurvesNs26 at h
  unfold SchemesCurvesNs138
  obtain ⟨hlen, e, witt_subspace_eq_zero_lem_174, core_arithmetic_exists_lem_630, prop_fld_860⟩ := h
  refine ⟨hlen, fun i hi => (e i hi).hom, ?_, ?_, ?_⟩
  · rw [Category.comp_id]
    exact witt_subspace_eq_zero_lem_174
  · intro i hi
    exact IsPullback.of_horiz_isIso ⟨core_arithmetic_exists_lem_630 i hi⟩
  · intro i hi
    exact (prop_fld_860 i hi).symm

theorem SchemesCurvesNs174.SchemesCurvesNs26.schemesCurvesDef_272 {X : Scheme.{u}} {t₁ t₂ : SchemesCurvesNs174 X}
    (h : t₁.SchemesCurvesNs26 t₂) : t₁.schemesCurvesDef_272.SchemesCurvesNs26 t₂.schemesCurvesDef_272 :=
  ((schemes_curves_prop_of_scheme_lem_254 h).schemesCurvesDef_272).convex_measure_mem_lem_14
    (schemes_curves_prop_of_scheme_lem_254 (SchemesCurvesNs174.closed_scheme_lt_lem t₂.schemesCurvesDef_272))

end SchemesCurvesNs936
