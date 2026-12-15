import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdealPart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

structure SchemesCurvesNs538 {S X : Scheme.{u}} (j : S ⟶ X) (IsAbsExistsPred92 : SchemesCurvesNs174 S) (B : SchemesCurvesNs174 X) where
  prop_fld_1148 : IsAbsExistsPred92.length = B.length
  σ : ∀ i : ℕ, i ≤ B.length → (IsAbsExistsPred92.IsAbsEqPred4 i ⟶ B.IsAbsEqPred4 i)
  closed_le_fld : ∀ (i : ℕ) (hi : i ≤ B.length), IsClosedImmersion (σ i hi)
  zero : σ 0 (Nat.zero_le B.length) ≫ B.isoZero.hom = IsAbsExistsPred92.isoZero.hom ≫ j
  square : ∀ (i : ℕ) (hi : i < B.length),
    σ (i + 1) hi ≫ B.schemesCurvesDef_78 i = IsAbsExistsPred92.schemesCurvesDef_78 i ≫ σ i hi.le
  center : ∀ (i : ℕ) (hi : i < B.length),
    B.center i = idealSchemeIdealDef_14 (σ i hi.le) (IsAbsExistsPred92.center i)

private theorem schemes_curves_eq_of_scheme_lem_132 {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) :
    (g ≫ w).ker = idealSchemeIdealDef_14 w g.ker :=
  Scheme.Hom.ker_comp g w

private theorem schemes_curves_eq_of_ideal_scheme_lem_1134 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    (idealSchemeIdealDef_14 f J).comap f = J := by
  rw [show idealSchemeIdealDef_14 f J = J.map f from schemes_curves_eq_of_ideal_scheme_lem_308 ..]
  exact schemes_curves_eq_of_ideal_closed_lem_22 f J

private theorem schemes_curves_eq_of_scheme_lem_700 {X : Scheme.{u}} (B B' : SchemesCurvesNs174 X) (i : ℕ)
    (hi : i < B.length) (hi' : i < B'.length) (f : B.IsAbsEqPred4 i ≅ B'.IsAbsEqPred4 i)
    (hf : (B'.center i).comap f.hom = B.center i) :
    ∃ g : B.IsAbsEqPred4 (i + 1) ≅ B'.IsAbsEqPred4 (i + 1),
      g.hom ≫ B'.schemesCurvesDef_78 i = B.schemesCurvesDef_78 i ≫ f.hom := by
  have hB := B.schemes_curves_prop_lem_1402 i hi
  have hB' := B'.schemes_curves_prop_lem_1402 i hi'
  have artinGaloisDef_92 : SchemesCurvesNs714 ((B.center i).comap (B.schemesCurvesDef_78 i)) := hB.1
  have h_step_hyp_11942 : SchemesCurvesNs714 ((B'.center i).comap (B'.schemesCurvesDef_78 i)) := hB'.1
  have hinv : (B.center i).comap f.inv = B'.center i := by
    rw [← hf, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  have c1 : SchemesCurvesNs714 ((B'.center i).comap (B.schemesCurvesDef_78 i ≫ f.hom)) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hf]
    exact artinGaloisDef_92
  have c2 : SchemesCurvesNs714 ((B.center i).comap (B'.schemesCurvesDef_78 i ≫ f.inv)) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hinv]
    exact h_step_hyp_11942
  obtain ⟨a, ha⟩ := (hB'.2 _ (B.schemesCurvesDef_78 i ≫ f.hom) c1).exists
  obtain ⟨b, hb⟩ := (hB.2 _ (B'.schemesCurvesDef_78 i ≫ f.inv) c2).exists
  have hab : a ≫ b = 𝟙 _ := by
    refine (hB.2 _ (B.schemesCurvesDef_78 i) artinGaloisDef_92).unique ?_ ?_
    · rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    · rw [Category.id_comp]
  have hba : b ≫ a = 𝟙 _ := by
    refine (hB'.2 _ (B'.schemesCurvesDef_78 i) h_step_hyp_11942).unique ?_ ?_
    · rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    · rw [Category.id_comp]
  exact ⟨⟨a, b, hab, hba⟩, ha⟩

private theorem schemes_curves_eq_of_scheme_lem_442 {S X : Scheme.{u}} {j : S ⟶ X}
    {IsAbsExistsPred92 : SchemesCurvesNs174 S} {B B' : SchemesCurvesNs174 X}
    (d : SchemesCurvesNs538 j IsAbsExistsPred92 B) (d' : SchemesCurvesNs538 j IsAbsExistsPred92 B')
    (i : ℕ) (hi : i < B.length) (hi' : i < B'.length)
    (f : B.IsAbsEqPred4 i ≅ B'.IsAbsEqPred4 i) (hf : d.σ i hi.le ≫ f.hom = d'.σ i hi'.le) :
    (B'.center i).comap f.hom = B.center i := by
  rw [d'.center i hi', ← hf, schemes_curves_eq_of_ideal_scheme_lem_812, schemes_curves_eq_of_ideal_scheme_lem_1134, d.center i hi]

namespace SchemesCurvesNs538

theorem schemes_curves_nonempty_of_mvpoly_poly_lem {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {IsAbsExistsPred92 : SchemesCurvesNs174 S} {B : SchemesCurvesNs174 X} (h : SchemesCurvesNs960 j IsAbsExistsPred92 B) :
    Nonempty (SchemesCurvesNs538 j IsAbsExistsPred92 B) := by
  obtain ⟨hlen, σ, hci, h0, core_arithmetic_exists_lem_630, h_step_hyp_60468, det_exists_lem_30⟩ := h
  refine ⟨⟨hlen, fun i hi => σ i (by omega), fun i hi => hci i _, ?_, ?_, ?_⟩⟩
  · exact h0
  · intro i hi
    exact core_arithmetic_exists_lem_630 i (by omega)
  · intro i hi
    exact h_step_hyp_60468 i (by omega)

theorem schemes_curves_eq_of_scheme_lem_348 {S X : Scheme.{u}} {j : S ⟶ X}
    {IsAbsExistsPred92 : SchemesCurvesNs174 S} {B B' : SchemesCurvesNs174 X}
    (d : SchemesCurvesNs538 j IsAbsExistsPred92 B) (d' : SchemesCurvesNs538 j IsAbsExistsPred92 B') :
    B.length = B'.length :=
  d.prop_fld_1148 ▸ d'.prop_fld_1148

theorem absDef_28 {S X : Scheme.{u}} {j : S ⟶ X} [IsClosedImmersion j]
    {IsAbsExistsPred92 : SchemesCurvesNs174 S} {B B' : SchemesCurvesNs174 X}
    (d : SchemesCurvesNs538 j IsAbsExistsPred92 B) (d' : SchemesCurvesNs538 j IsAbsExistsPred92 B') :
    B.SchemesCurvesNs26 B' := by
  have h_finrank_le_hyp_46 : B.length = B'.length := schemes_curves_eq_of_scheme_lem_348 d d'
  have val_fld_5846 : IsAbsExistsPred92.length = B.length := d.prop_fld_1148
  have key : ∀ n : ℕ, n ≤ B.length →
      ∃ e : ∀ i : ℕ, i ≤ n → (B.IsAbsEqPred4 i ≅ B'.IsAbsEqPred4 i),
        (∀ (i : ℕ) (hi : i ≤ n) (h1 : i ≤ B.length) (h2 : i ≤ B'.length),
            d.σ i h1 ≫ (e i hi).hom = d'.σ i h2) ∧
        ((e 0 (Nat.zero_le n)).hom ≫ B'.isoZero.hom = B.isoZero.hom) ∧
        (∀ (i : ℕ) (hi : i + 1 ≤ n),
            (e (i + 1) hi).hom ≫ B'.schemesCurvesDef_78 i
              = B.schemesCurvesDef_78 i ≫ (e i (Nat.le_of_succ_le hi)).hom) := by
    intro n
    induction n with
    | zero =>
        intro _
        refine ⟨fun i hi => eqToIso (congrArg B.IsAbsEqPred4 (Nat.le_zero.mp hi)) ≪≫
          (B.isoZero ≪≫ B'.isoZero.symm) ≪≫
          eqToIso (congrArg B'.IsAbsEqPred4 (Nat.le_zero.mp hi).symm), ?_, ?_, ?_⟩
        · intro i hi h1 h2
          obtain rfl : i = 0 := Nat.le_zero.mp hi
          have hz : d.σ 0 h1 ≫ B.isoZero.hom = d'.σ 0 h2 ≫ B'.isoZero.hom :=
            d.zero.trans d'.zero.symm
          have hgoal : d.σ 0 h1 ≫ B.isoZero.hom ≫ B'.isoZero.inv = d'.σ 0 h2 := by
            rw [← Category.assoc, hz, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          simpa using hgoal
        · simp
        · intro i hi
          exact absurd hi (Nat.not_succ_le_zero i)
    | succ n ih =>
        intro hn1
        obtain ⟨e, hσ, h0, hsq⟩ := ih (by omega)
        have hnB : n < B.length := by omega
        have h_lt_hyp_256 : n < B'.length := by omega
        have hnS : n < IsAbsExistsPred92.length := by omega
        have prop_fld_860 : (B'.center n).comap (e n le_rfl).hom = B.center n :=
          schemes_curves_eq_of_scheme_lem_442 d d' n hnB h_lt_hyp_256 (e n le_rfl)
            (hσ n le_rfl hnB.le h_lt_hyp_256.le)
        obtain ⟨g, hg⟩ := schemes_curves_eq_of_scheme_lem_700 B B' n hnB h_lt_hyp_256 (e n le_rfl) prop_fld_860
        refine ⟨fun i hi => if core_arithmetic_prop_lem_2620 : i ≤ n then e i core_arithmetic_prop_lem_2620 else
            eqToIso (congrArg B.IsAbsEqPred4 (by omega : i = n + 1)) ≪≫ g ≪≫
              eqToIso (congrArg B'.IsAbsEqPred4 (by omega : n + 1 = i)), ?_, ?_, ?_⟩
        · intro i hi h1 h2
          by_cases core_arithmetic_prop_lem_2620 : i ≤ n
          · simp only [dif_pos core_arithmetic_prop_lem_2620]
            exact hσ i core_arithmetic_prop_lem_2620 h1 h2
          · have h_eq_hyp_2712 : i = n + 1 := by omega
            subst h_eq_hyp_2712
            simp only [dif_neg core_arithmetic_prop_lem_2620, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            have h_eq_hyp_2214 : (B'.center n).comap (d'.σ n h_lt_hyp_256.le) = IsAbsExistsPred92.center n := by
              have := d'.closed_le_fld            n h_lt_hyp_256.le
              rw [d'.center n h_lt_hyp_256, show idealSchemeIdealDef_14 (d'.σ n h_lt_hyp_256.le) (IsAbsExistsPred92.center n)
                  = (IsAbsExistsPred92.center n).map (d'.σ n h_lt_hyp_256.le) from schemes_curves_eq_of_ideal_scheme_lem_308 ..,
                schemes_curves_eq_of_ideal_closed_lem_22]
            have h_step_hyp_53988 : SchemesCurvesNs714
                ((B'.center n).comap (IsAbsExistsPred92.schemesCurvesDef_78 n ≫ d'.σ n h_lt_hyp_256.le)) := by
              rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, h_eq_hyp_2214]
              exact (IsAbsExistsPred92.schemes_curves_prop_lem_1402        n hnS).1
            have core_arithmetic_exists_lem_630 : (d.σ (n + 1) hnB ≫ g.hom) ≫ B'.schemesCurvesDef_78 n
                = IsAbsExistsPred92.schemesCurvesDef_78 n ≫ d'.σ  n h_lt_hyp_256.le := by
              rw [Category.assoc, hg, ←     Category.assoc, d.square n hnB, Category.assoc,
                hσ n le_rfl hnB.le h_lt_hyp_256.le]
            exact ((B'.schemes_curves_prop_lem_1402              n h_lt_hyp_256).2 _
              (IsAbsExistsPred92.schemesCurvesDef_78 n ≫ d'.σ n h_lt_hyp_256.le) h_step_hyp_53988).unique core_arithmetic_exists_lem_630 (d'.square n h_lt_hyp_256)
        · have h_eq_hyp_7932 : (0 : ℕ) ≤ n := Nat.zero_le n
          simp only [dif_pos h_eq_hyp_7932]
          exact h0
        · intro i hi
          by_cases core_arithmetic_prop_lem_2620 : i + 1 ≤ n
          · have h_le_hyp_178 : i ≤ n := Nat.le_of_succ_le core_arithmetic_prop_lem_2620
            simp only [dif_pos core_arithmetic_prop_lem_2620, dif_pos h_le_hyp_178]
            exact hsq i core_arithmetic_prop_lem_2620
          · have h_step_hyp_47736 : i = n := by omega
            have h_le_hyp_15256 : i ≤ n := le_of_eq h_step_hyp_47736
            subst h_step_hyp_47736
            simp only [dif_neg core_arithmetic_prop_lem_2620, dif_pos h_le_hyp_15256, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            exact hg
  obtain ⟨e, hσ, h0, hsq⟩ := key B.length le_rfl
  refine ⟨h_finrank_le_hyp_46, e, h0, ?_, ?_⟩
  · intro i hi
    exact hsq i hi
  · intro i hi
    exact schemes_curves_eq_of_scheme_lem_442 d d' i hi (by omega) (e i hi.le)
      (hσ i hi.le hi.le (by omega))

end SchemesCurvesNs538

theorem SchemesCurvesNs960.schemes_curves_prop_of_closed_scheme_lem_32 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {IsAbsExistsPred92 : SchemesCurvesNs174 S} {B B' : SchemesCurvesNs174 X}
    (h : SchemesCurvesNs960 j IsAbsExistsPred92 B) (h' : SchemesCurvesNs960 j IsAbsExistsPred92 B') :
    B.SchemesCurvesNs26 B' := by
  obtain ⟨d⟩ := SchemesCurvesNs538.schemes_curves_nonempty_of_mvpoly_poly_lem j h
  obtain ⟨d'⟩ := SchemesCurvesNs538.schemes_curves_nonempty_of_mvpoly_poly_lem j h'
  exact d.absDef_28 d'

end SchemesCurvesNs936
