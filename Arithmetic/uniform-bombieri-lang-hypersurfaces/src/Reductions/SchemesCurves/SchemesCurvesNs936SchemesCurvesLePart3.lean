import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_le_lem_46 (L L' : ℕ) (r : ℕ → ℕ)
    (h1 : ∀ i, i < L' → r i < L)
    (h2 : ∀ i j, j ≤ L' → i < j → r i < r j)
    (h3 : r L' = L)
    (hsurj : ∀ i, i < L → ∃ j, j < L' ∧ r j = i) :
    ∀ i, i ≤ L' → r i = i := by
  have hA : ∀ i, i ≤ L' → i ≤ r i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have core_arithmetic_exists_lem_630 := h2 n (n + 1) hn (Nat.lt_succ_self n)
      have h_le_hyp_6356 := ih (Nat.le_of_succ_le hn)
      omega
  have key : ∀ i, (∀ j, j < i → j ≤ L' → r j ≤ j) → i ≤ L' → r i ≤ i := by
    intro i ih hi
    by_contra hcon
    have hlt : i < r i := by omega
    have hle : r i ≤ L := by
      rcases Nat.lt_or_ge i L' with hc | hc
      · exact le_of_lt (h1 i hc)
      · have h_zmod_eq_hyp_14 : i = L' := le_antisymm hi hc
        subst h_zmod_eq_hyp_14
        exact le_of_eq h3
    obtain ⟨j, h_lt_hyp_4, hrj⟩ := hsurj i (by omega)
    have h_le_hyp_950 : j ≤ r j := hA j (le_of_lt h_lt_hyp_4)
    rcases Nat.lt_or_ge j i with hji | hji
    · have hij := ih j hji (le_of_lt h_lt_hyp_4)
      omega
    · have h_zmod_eq_hyp_14 : j = i := by omega
      subst h_zmod_eq_hyp_14
      omega
  have hB' : ∀ n i, i ≤ n → i ≤ L' → r i ≤ i := by
    intro n
    induction n with
    | zero =>
      intro i hi h_le_hyp_14560
      exact key i (fun j hj _ => by omega) h_le_hyp_14560
    | succ n ih =>
      intro i hi h_le_hyp_14560
      exact key i (fun j _ h_lt_hyp_4 => ih j (by omega) h_lt_hyp_4) h_le_hyp_14560
  intro i hi
  exact le_antisymm (hB' i i le_rfl hi) (hA i hi)

private theorem schemes_curves_prop_of_scheme_lem_380 {X X' : Scheme.{u}} (s : SchemesCurvesNs174 X)
    (φ : X' ⟶ X) (i j j' : ℕ) (hj : j = i) (hj' : j' = i + 1) (hjj' : j ≤ j')
    (hij : i ≤ j) (hij' : i + 1 ≤ j') :
    IsPullback (pullback.snd φ (s.schemesCurvesDef_52 j') ≫ s.ideal_prime_eq_zero_lem hij')
      (s.schemeDef_2 φ hjj') (s.schemesCurvesDef_78 i)
      (pullback.snd φ (s.schemesCurvesDef_52 j) ≫ s.ideal_prime_eq_zero_lem hij) := by
  subst hj
  subst hj'
  simp only [SchemesCurvesNs174.schemes_curves_eq_lem_3418, Category.comp_id]
  exact s.schemes_curves_prop_of_scheme_lem_504 φ _

private theorem schemes_curves_eq_of_scheme_lem_1190 {X W V : Scheme.{u}} (s : SchemesCurvesNs174 X) {i j : ℕ}
    (hij : i ≤ j) (hji : j = i) (f : W ⟶ V) (g : V ⟶ s.IsAbsEqPred4 j) :
    (s.center j).comap (f ≫ g) = (s.center i).comap (f ≫ g ≫ s.ideal_prime_eq_zero_lem hij) := by
  subst hji
  rw [SchemesCurvesNs174.schemes_curves_eq_lem_3418, Category.comp_id]

private theorem supp_nonempty_of_ideal_scheme_lem {Y : Scheme.{u}} (I : Y.IdealSheafData) (h : I ≠ ⊤) :
    ((I.support : Set ↥Y)).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro he
  apply h
  have hbot : I.support = ⊥ := SetLike.ext' (by rw [he]; rfl)
  exact (Scheme.IdealSheafData.support_eq_bot_iff I).mp hbot

theorem supp_lt_of_scheme_lem {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : SchemesCurvesNs174 X)
    (coeff_ne_zero_of_val_lem : ∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.IsAbsEqPred4 i))).Nonempty)
    (h_step_hyp_5486 : ∀ i : ℕ, i < s.length → ∀ x ∈ ((s.center i).support : Set ↥(s.IsAbsEqPred4 i)),
      (s.schemesCurvesDef_52 i).base x ∈ Set.range (⇑φ.base)) :
    ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.schemesCurvesDef_52 i))).support :
        Set ↥(pullback φ (s.schemesCurvesDef_52 i)))).Nonempty := by
  intro i hi
  obtain ⟨x, hx⟩ := coeff_ne_zero_of_val_lem i hi
  obtain ⟨y, hy⟩ := h_step_hyp_5486 i hi x hx
  obtain ⟨z, matrix_linear_eq_lem_13028, hz2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := φ) (g := s.schemesCurvesDef_52 i) y x hy
  refine ⟨z, ?_⟩
  have hmem : (pullback.snd φ (s.schemesCurvesDef_52 i)) z ∈ ((s.center i).support : Set ↥(s.IsAbsEqPred4 i)) := by
    rw [hz2]; exact hx
  rw [Scheme.IdealSheafData.support_comap]
  exact hmem

theorem SchemesCurvesNs566.schemes_curves_eq_of_supp_scheme_lem {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : SchemesCurvesNs174 X'}
    {s : SchemesCurvesNs174 X} (h : SchemesCurvesNs566 φ s' s)
    (h_mem_hyp_1416 : ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.schemesCurvesDef_52 i))).support :
        Set ↥(pullback φ (s.schemesCurvesDef_52 i)))).Nonempty) :
    s'.length = s.length := by
  obtain ⟨r, _, h1, h2, h3, h4, _, _, _⟩ := h
  have hsurj : ∀ i, i < s.length → ∃ j, j < s'.length ∧ r j = i := by
    intro i hi
    obtain ⟨x, hx⟩ := h_mem_hyp_1416 i hi
    exact (h4 i hi).mp ⟨x, hx⟩
  have coreArithmeticDef_2274 := schemes_curves_le_lem_46 s.length s'.length r h1 h2 h3 hsurj
  have hfin := coreArithmeticDef_2274 s'.length le_rfl
  omega

theorem SchemesCurvesNs566.schemes_curves_eq_lem_1760 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : SchemesCurvesNs174 X'}
    {s : SchemesCurvesNs174 X} (h : SchemesCurvesNs566 φ s' s)
    (h_mem_hyp_1416 : ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.schemesCurvesDef_52 i))).support :
        Set ↥(pullback φ (s.schemesCurvesDef_52 i)))).Nonempty) :
    SchemesCurvesNs138 φ s' s := by
  obtain ⟨r, e, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := h
  have hsurj : ∀ i, i < s.length → ∃ j, j < s'.length ∧ r j = i := by
    intro i hi
    obtain ⟨x, hx⟩ := h_mem_hyp_1416 i hi
    exact (h4 i hi).mp ⟨x, hx⟩
  have coreArithmeticDef_2274 : ∀ i, i ≤ s'.length → r i = i :=
    schemes_curves_le_lem_46 s.length s'.length r h1 h2 h3 hsurj
  have hlen : s'.length = s.length := by
    have hfin := coreArithmeticDef_2274 s'.length le_rfl
    omega
  refine ⟨hlen, fun i hi => (e i hi).hom ≫ pullback.snd φ (s.schemesCurvesDef_52 (r i)) ≫
      s.ideal_prime_eq_zero_lem (le_of_eq (coreArithmeticDef_2274 i hi).symm), ?_, ?_, ?_⟩
  · have h0 := h5 0 (Nat.zero_le s'.length)
    simp only [Category.assoc]
    rw [← s.schemes_curves_eq_lem_120, s.schemes_curves_eq_lem_1100, ← pullback.condition,
      ← Category.assoc, h0, s'.schemes_curves_eq_lem_120]
  · intro i hi
    have h_le_hyp_15256 : i ≤ s'.length := le_of_lt hi
    have hi1 : i + 1 ≤ s'.length := hi
    have h_card_le_hyp_374 : r i ≤ r (i + 1) := le_of_lt (h2 i (i + 1) hi1 (Nat.lt_succ_self i))
    have card_abs_le_lem_130 : IsPullback (e (i + 1) hi).hom (s'.schemesCurvesDef_78 i) (s.schemeDef_2 φ h_card_le_hyp_374)
        (e i h_le_hyp_15256).hom := by
      refine IsPullback.of_horiz_isIso ⟨?_⟩
      exact (core_arithmetic_eq_lem_23628 i hi h_card_le_hyp_374).symm
    have norm_sum_le_lem_24 : IsPullback
        (pullback.snd φ (s.schemesCurvesDef_52 (r (i + 1))) ≫ s.ideal_prime_eq_zero_lem (le_of_eq (coreArithmeticDef_2274 (i + 1) hi1).symm))
        (s.schemeDef_2 φ h_card_le_hyp_374) (s.schemesCurvesDef_78 i)
        (pullback.snd φ (s.schemesCurvesDef_52 (r i)) ≫ s.ideal_prime_eq_zero_lem (le_of_eq (coreArithmeticDef_2274 i h_le_hyp_15256).symm)) :=
      schemes_curves_prop_of_scheme_lem_380 s φ i (r i) (r (i + 1)) (coreArithmeticDef_2274 i h_le_hyp_15256) (coreArithmeticDef_2274 (i + 1) hi1) h_card_le_hyp_374
        (le_of_eq (coreArithmeticDef_2274 i h_le_hyp_15256).symm) (le_of_eq (coreArithmeticDef_2274 (i + 1) hi1).symm)
    exact card_abs_le_lem_130.paste_horiz norm_sum_le_lem_24
  · intro i hi
    have h_le_hyp_15256 : i ≤ s'.length := le_of_lt hi
    rw [h7 i hi]
    exact schemes_curves_eq_of_scheme_lem_1190 s (le_of_eq (coreArithmeticDef_2274 i h_le_hyp_15256).symm) (coreArithmeticDef_2274 i h_le_hyp_15256) (e i h_le_hyp_15256).hom
      (pullback.snd φ (s.schemesCurvesDef_52 (r i)))

theorem SchemesCurvesNs566.schemes_curves_eq_of_surj_scheme_lem_4 {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Surjective φ] {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (h : SchemesCurvesNs566 φ s' s) (hc : ∀ i : ℕ, i < s.length → s.center i ≠ ⊤) :
    s'.length = s.length := by
  refine h.schemes_curves_eq_of_supp_scheme_lem ?_
  refine supp_lt_of_scheme_lem φ s
    (fun i hi => supp_nonempty_of_ideal_scheme_lem (s.center i) (hc i hi)) ?_
  intro i _ x _
  exact φ.surjective _

theorem SchemesCurvesNs566.schemes_curves_prop_of_surj_scheme_lem_10 {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Surjective φ] {s' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (h : SchemesCurvesNs566 φ s' s) (hc : ∀ i : ℕ, i < s.length → s.center i ≠ ⊤) :
    SchemesCurvesNs138 φ s' s := by
  refine h.schemes_curves_eq_lem_1760 ?_
  refine supp_lt_of_scheme_lem φ s
    (fun i hi => supp_nonempty_of_ideal_scheme_lem (s.center i) (hc i hi)) ?_
  intro i _ x _
  exact φ.surjective _

end SchemesCurvesNs936
