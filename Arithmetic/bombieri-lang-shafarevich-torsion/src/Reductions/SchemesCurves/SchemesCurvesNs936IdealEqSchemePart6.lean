import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves874
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart10
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem ideal_eq_of_scheme_lem_80 {S X : Scheme.{u}} (σ : S ⟶ X) :
    idealSchemeIdealDef_14 σ (⊤ : S.IdealSheafData) = ⊤ := by
  have hemp : IsEmpty ↥(⊤ : S.IdealSheafData).subscheme := inferInstance
  have hqc : QuasiCompact ((⊤ : S.IdealSheafData).subschemeι ≫ σ) := by
    constructor
    intro U _ _
    convert isCompact_empty
    exact Set.eq_empty_of_isEmpty _
  rw [schemes_curves_eq_of_ideal_scheme_lem_714, ← Scheme.IdealSheafData.support_eq_bot_iff]
  have hs := Scheme.Hom.support_ker ((⊤ : S.IdealSheafData).subschemeι ≫ σ)
  rw [Set.range_eq_empty, closure_empty] at hs
  refine SetLike.coe_injective ?_
  rw [hs]
  simp

private theorem schemes_curves_iff_of_ideal_closed_lem {S X : Scheme.{u}} (σ : S ⟶ X) [IsClosedImmersion σ]
    (I : S.IdealSheafData) : idealSchemeIdealDef_14 σ I = ⊤ ↔ I = ⊤ := by
  constructor
  · intro hI
    have h2 : (idealSchemeIdealDef_14 σ I).comap σ = I := schemes_curves_eq_of_ideal_closed_lem_10 σ I
    rw [hI] at h2
    rw [← h2]
    simp
  · rintro rfl
    exact ideal_eq_of_scheme_lem_80 σ

private theorem schemes_curves_eq_of_scheme_lem_850 {Sc : Scheme.{u}} (t : SchemesCurvesNs174 Sc) {a a' : ℕ} (ha : a = a') :
    eqToHom (congrArg t.IsAbsEqPred4 ha) ≫ t.schemesCurvesDef_52 a' = t.schemesCurvesDef_52 a := by
  subst ha
  simp

private theorem schemes_curves_eq_of_scheme_lem_138 {Sc A C : Scheme.{u}} (t : SchemesCurvesNs174 Sc) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b')
    (g : C ⟶ t.IsAbsEqPred4 b) (f : A ⟶ t.IsAbsEqPred4 a) (u : C ⟶ A)
    (H : g ≫ t.ideal_prime_eq_zero_lem hab = u ≫ f) :
    (g ≫ eqToHom (congrArg t.IsAbsEqPred4 hb)) ≫ t.ideal_prime_eq_zero_lem hab'
      = u ≫ (f ≫ eqToHom (congrArg t.IsAbsEqPred4 ha)) := by
  subst ha
  subst hb
  simpa using H

private theorem closed_prop_of_scheme_lem_24 {Sc A : Scheme.{u}} (t : SchemesCurvesNs174 Sc) {a a' : ℕ}
    (ha : a = a') (f : A ⟶ t.IsAbsEqPred4 a) (hf : IsClosedImmersion f) :
    IsClosedImmersion (f ≫ eqToHom (congrArg t.IsAbsEqPred4 ha)) := by
  subst ha
  simpa using hf

private theorem schemes_curves_eq_of_ideal_scheme_lem_856 {Sc A : Scheme.{u}} (t : SchemesCurvesNs174 Sc)
    (I : A.IdealSheafData) {a a' : ℕ} (ha : a = a') (f : A ⟶ t.IsAbsEqPred4 a)
    (hf : t.center a = idealSchemeIdealDef_14 f I) :
    t.center a' = idealSchemeIdealDef_14 (f ≫ eqToHom (congrArg t.IsAbsEqPred4 ha)) I := by
  subst ha
  simpa using hf

private theorem schemes_curves_eq_of_scheme_lem_786 {Sc A C : Scheme.{u}} (t : SchemesCurvesNs174 Sc)
    {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b')
    (g : C ⟶ t.IsAbsEqPred4 b) (f : A ⟶ t.IsAbsEqPred4 a)
    (H : g.ker = idealIdealSchemeDef_4 (t.ideal_prime_eq_zero_lem hab) (t.center a) f.ker) :
    (g ≫ eqToHom (congrArg t.IsAbsEqPred4 hb)).ker
      = idealIdealSchemeDef_4 (t.ideal_prime_eq_zero_lem hab') (t.center a') (f ≫ eqToHom (congrArg t.IsAbsEqPred4 ha)).ker := by
  subst ha
  subst hb
  simpa using H

theorem schemes_curves_prop_of_closed_scheme_lem_62 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (B : SchemesCurvesNs174 S) (t : SchemesCurvesNs174 X)
    (hN : ∀ i : ℕ, i ≤ t.length → IsLocallyNoetherian (t.IsAbsEqPred4 i))
    (h : SchemesCurvesNs960 j B t) :
    SchemesCurvesNs960 j B.schemesCurvesDef_272 t.schemesCurvesDef_272 := by
  obtain ⟨hlen, σ, hci, h0, hsq, prop_fld_860, det_exists_lem_30⟩ := h
  have matrixLinearDef_1304 : ∀ i : ℕ, i < B.length → (B.center i = ⊤ ↔ t.center i = ⊤) := by
    intro i hi
    have := hci i hi.le
    rw [prop_fld_860 i hi]
    exact (schemes_curves_iff_of_ideal_closed_lem (σ i hi.le) (B.center i)).symm
  have h_step_hyp_39818 : B.schemesCurvesDef_652 = t.schemesCurvesDef_652 :=
    SchemesCurvesNs174.schemes_curves_eq_lem_2914 B t hlen matrixLinearDef_1304
  have h_step_hyp_988 : B.IsSchemesCurvesLePred46 = t.IsSchemesCurvesLePred46 :=
    SchemesCurvesNs174.schemes_curves_eq_lem_3258 B t hlen matrixLinearDef_1304
  have h_step_hyp_38038 : ∀ i : ℕ, B.schemesCurvesDef_652 i = t.schemesCurvesDef_652 i := fun i => congrFun h_step_hyp_39818 i
  have h_step_hyp_8128 : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ B.length),
      σ b hb ≫ t.ideal_prime_eq_zero_lem hab = B.ideal_prime_eq_zero_lem hab ≫ σ a (le_trans hab hb) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
        intro hb
        rw [t.schemes_curves_eq_lem_2952, B.schemes_curves_eq_lem_2952, Category.comp_id, Category.id_comp]
    | succ b hab ih =>
        intro hb
        have hbl : b < B.length := hb
        have e1 : t.schemesCurvesDef_78 b ≫ t.ideal_prime_eq_zero_lem hab = t.ideal_prime_eq_zero_lem (le_trans hab (Nat.le_succ b)) := by
          rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434]
          exact t.schemes_curves_eq_lem_2442 hab (Nat.le_succ b)
        have e2 : B.schemesCurvesDef_78 b ≫ B.ideal_prime_eq_zero_lem hab = B.ideal_prime_eq_zero_lem (le_trans hab (Nat.le_succ b)) := by
          rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434]
          exact B.schemes_curves_eq_lem_2442 hab (Nat.le_succ b)
        rw [← e1, ← Category.assoc, hsq b hbl, Category.assoc, ih hbl.le, ← Category.assoc, e2]
  have h_step_hyp_11072 : ∀ (i : ℕ) (hi : i ≤ B.length),
      σ i hi ≫ t.schemesCurvesDef_52 i = B.schemesCurvesDef_52 i ≫ j := by
    intro i hi
    have hd := h_step_hyp_8128 0 i (Nat.zero_le i) hi
    rw [SchemesCurvesNs174.schemes_curves_eq_lem_2214, SchemesCurvesNs174.schemes_curves_eq_lem_2214, ← Category.assoc (σ i hi), hd]
    simp only [Category.assoc, h0]
  have key : ∀ (a c : ℕ) (hac : a + 1 ≤ c), (∀ d : ℕ, a + 1 ≤ d → d < c → t.center d = ⊤) →
      ∀ (hc : c ≤ B.length) (ha : a < B.length),
      (σ c hc).ker
        = idealIdealSchemeDef_4 (t.ideal_prime_eq_zero_lem (Nat.le_of_succ_le hac)) (t.center a) (σ a ha.le).ker := by
    intro a c hac
    induction c, hac using Nat.le_induction with
    | base =>
        intro _ hc ha
        have hk := det_exists_lem_30 a ha
        rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434] at hk
        exact hk
    | succ c hac ih =>
        intro htop hc ha
        have polynomial_rings_eq_lem_148 : c < B.length := hc
        have hc' : c ≤ B.length := le_of_lt polynomial_rings_eq_lem_148
        have h_step_hyp_34944 : ∀ d : ℕ, a + 1 ≤ d → d < c → t.center d = ⊤ :=
          fun d core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62 => htop d core_arithmetic_eq_lem_3242 (Nat.lt_succ_of_lt has_deriv_eq_lem_62)
        have h_step_hyp_4648 : t.center c = ⊤ := htop c hac (Nat.lt_succ_self c)
        have : IsLocallyNoetherian (t.IsAbsEqPred4 c) := hN c (by omega)
        have : IsLocallyNoetherian (t.IsAbsEqPred4 (c + 1)) := hN (c + 1) (by omega)
        have h_eq_hyp_5826 := ih h_step_hyp_34944 hc' ha
        have hk := det_exists_lem_30 c polynomial_rings_eq_lem_148
        rw [h_step_hyp_4648, schemes_curves_eq_of_ideal_scheme_lem_174 (t.schemesCurvesDef_78 c) ((σ c polynomial_rings_eq_lem_148.le).ker), h_eq_hyp_5826] at hk
        have hiso : IsIso (t.schemesCurvesDef_78 c) := by
          have hB := t.schemes_curves_prop_lem_1402 c (by omega)
          rw [h_step_hyp_4648] at hB
          exact hB.schemes_curves_prop_of_ideal_scheme_lem_276
        have hbl : SchemesCurvesNs742 (t.ideal_prime_eq_zero_lem (Nat.le_of_succ_le hac)) (t.center a) := by
          have : IsIso (t.ideal_prime_eq_zero_lem hac) := t.schemes_curves_prop_lem_898 hac (by omega) h_step_hyp_34944
          have hB : SchemesCurvesNs742 (t.schemesCurvesDef_78 a) (t.center a) := t.schemes_curves_prop_lem_1402 a (by omega)
          have hcomp := hB.schemes_curves_prop_of_scheme_lem_324 (asIso (t.ideal_prime_eq_zero_lem hac))
          have heq2 : (asIso (t.ideal_prime_eq_zero_lem hac)).hom ≫ t.schemesCurvesDef_78 a
              = t.ideal_prime_eq_zero_lem (Nat.le_of_succ_le hac) := by
            rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434]
            exact t.schemes_curves_eq_lem_2442 (Nat.le_succ a) hac
          rw [heq2] at hcomp
          exact hcomp
        have heq : t.schemesCurvesDef_78 c ≫ t.ideal_prime_eq_zero_lem (Nat.le_of_succ_le hac)
            = t.ideal_prime_eq_zero_lem (Nat.le_of_succ_le (le_trans hac (Nat.le_succ c))) := by
          rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434]
          exact t.schemes_curves_eq_lem_2442 (Nat.le_of_succ_le hac) (Nat.le_succ c)
        rw [hk, ← schemes_curves_eq_of_ideal_scheme_lem_708 (t.schemesCurvesDef_78 c) (t.ideal_prime_eq_zero_lem (Nat.le_of_succ_le hac))
          (t.center a) ((σ a ha.le).ker) hbl, heq]
  have h1 : ∀ (i : ℕ) (hi : i ≤ B.IsSchemesCurvesLePred46),
      IsClosedImmersion (σ (B.schemesCurvesDef_652 i) (B.schemes_curves_le_lem_28 hi) ≫
        eqToHom (congrArg t.IsAbsEqPred4 (h_step_hyp_38038 i))) := by
    intro i hi
    exact closed_prop_of_scheme_lem_24 t (h_step_hyp_38038 i) _ (hci _ _)
  have h2 : (σ (B.schemesCurvesDef_652 0) (B.schemes_curves_le_lem_28 (Nat.zero_le B.IsSchemesCurvesLePred46)) ≫
      eqToHom (congrArg t.IsAbsEqPred4 (h_step_hyp_38038 0))) ≫ t.schemesCurvesDef_272.isoZero.hom
      = B.schemesCurvesDef_272.isoZero.hom ≫ j := by
    simp only [SchemesCurvesNs174.schemes_curves_le_lem_228, SchemesCurvesNs174.schemes_curves_eq_lem_644]
    rw [Category.assoc, schemes_curves_eq_of_scheme_lem_850 t (h_step_hyp_38038 0)]
    exact h_step_hyp_11072 (B.schemesCurvesDef_652 0) (B.schemes_curves_le_lem_28 (Nat.zero_le B.IsSchemesCurvesLePred46))
  have h3 : ∀ (i : ℕ) (hi : i < B.IsSchemesCurvesLePred46),
      (σ (B.schemesCurvesDef_652 (i + 1)) (B.schemes_curves_le_lem_28 hi) ≫
          eqToHom (congrArg t.IsAbsEqPred4 (h_step_hyp_38038 (i + 1)))) ≫ t.schemesCurvesDef_272.schemesCurvesDef_78 i
        = B.schemesCurvesDef_272.schemesCurvesDef_78 i ≫
          (σ (B.schemesCurvesDef_652 i) (B.schemes_curves_le_lem_28 (le_of_lt hi)) ≫
            eqToHom (congrArg t.IsAbsEqPred4 (h_step_hyp_38038 i))) := by
    intro i hi
    simp only [SchemesCurvesNs174.schemes_curves_eq_lem_1712]
    exact schemes_curves_eq_of_scheme_lem_138 t (h_step_hyp_38038 i) (h_step_hyp_38038 (i + 1))
      (B.mono_le_lem_74 (Nat.le_succ i) : B.schemesCurvesDef_652 i ≤ B.schemesCurvesDef_652 (i + 1))
      (t.mono_le_lem_74 (Nat.le_succ i) : t.schemesCurvesDef_652 i ≤ t.schemesCurvesDef_652 (i + 1)) _ _ _
      (h_step_hyp_8128 (B.schemesCurvesDef_652 i) (B.schemesCurvesDef_652 (i + 1))
        (B.mono_le_lem_74 (Nat.le_succ i) : B.schemesCurvesDef_652 i ≤ B.schemesCurvesDef_652 (i + 1))
        (B.schemes_curves_le_lem_28 hi))
  have h4 : ∀ (i : ℕ) (hi : i < B.IsSchemesCurvesLePred46),
      t.schemesCurvesDef_272.center i = idealSchemeIdealDef_14 (σ (B.schemesCurvesDef_652 i) (B.schemes_curves_le_lem_28 (le_of_lt hi)) ≫
        eqToHom (congrArg t.IsAbsEqPred4 (h_step_hyp_38038 i))) (B.schemesCurvesDef_272.center i) := by
    intro i hi
    simp only [SchemesCurvesNs174.schemes_curves_eq_lem_2184]
    exact schemes_curves_eq_of_ideal_scheme_lem_856 t (B.center (B.schemesCurvesDef_652 i)) (h_step_hyp_38038 i) _
      (prop_fld_860 (B.schemesCurvesDef_652 i) (B.schemes_curves_lt_lem_88 hi))
  have h5 : ∀ (i : ℕ) (hi : i < B.IsSchemesCurvesLePred46),
      (σ (B.schemesCurvesDef_652 (i + 1)) (B.schemes_curves_le_lem_28 hi) ≫
          eqToHom (congrArg t.IsAbsEqPred4 (h_step_hyp_38038 (i + 1)))).ker
        = idealIdealSchemeDef_4 (t.schemesCurvesDef_272.schemesCurvesDef_78 i) (t.schemesCurvesDef_272.center i)
          (σ (B.schemesCurvesDef_652 i) (B.schemes_curves_le_lem_28 (le_of_lt hi)) ≫
            eqToHom (congrArg t.IsAbsEqPred4 (h_step_hyp_38038 i))).ker := by
    intro i hi
    have h_step_hyp_1866 : ∀ d : ℕ, B.schemesCurvesDef_652 i + 1 ≤ d → d < B.schemesCurvesDef_652 (i + 1) → t.center d = ⊤ := by
      intro d core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62
      have h_val_hyp_70 : d < B.length := lt_of_lt_of_le has_deriv_eq_lem_62 (B.schemes_curves_le_lem_28 hi)
      exact (matrixLinearDef_1304 d h_val_hyp_70).1 (B.schemes_curves_eq_lem_1884 (Nat.lt_of_succ_le core_arithmetic_eq_lem_3242) has_deriv_eq_lem_62)
    simp only [SchemesCurvesNs174.schemes_curves_eq_lem_1712, SchemesCurvesNs174.schemes_curves_eq_lem_2184]
    exact schemes_curves_eq_of_scheme_lem_786 t (h_step_hyp_38038 i) (h_step_hyp_38038 (i + 1))
      (B.mono_le_lem_74 (Nat.le_succ i))
      (t.mono_le_lem_74 (Nat.le_succ i)) _ _
      (key (B.schemesCurvesDef_652 i) (B.schemesCurvesDef_652 (i + 1)) (B.schemes_curves_le_lem_294 i) h_step_hyp_1866
        (B.schemes_curves_le_lem_28 hi) (B.schemes_curves_lt_lem_88 hi))
  exact ⟨h_step_hyp_988, fun i hi => σ (B.schemesCurvesDef_652 i) (B.schemes_curves_le_lem_28 hi) ≫
    eqToHom (congrArg t.IsAbsEqPred4 (h_step_hyp_38038 i)), h1, h2, h3, h4, h5⟩

end SchemesCurvesNs936
