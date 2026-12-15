import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_scheme_lem_608 {X : Scheme.{u}} (u : SchemesCurvesNs174 X) {a : ℕ}
    (h : a ≤ a) : u.ideal_prime_eq_zero_lem h = 𝟙 (u.IsAbsEqPred4 a) := by
  have h0 : (CategoryTheory.homOfLE h).op = 𝟙 (Opposite.op a) := rfl
  rw [u.schemes_curves_eq_lem_2892, h0, CategoryTheory.Functor.map_id]

theorem SchemesCurvesNs174.schemes_curves_le_of_scheme_lem_126 {X : Scheme.{u}} (s t : SchemesCurvesNs174 X) (L : ℕ)
    (e : ∀ i : ℕ, i ≤ L → (s.IsAbsEqPred4 i ≅ t.IsAbsEqPred4 i))
    (core_arithmetic_exists_lem_630 : ∀ i : ℕ, ∀ hi : i < L,
      (e (i + 1) hi).hom ≫ t.schemesCurvesDef_78 i = s.schemesCurvesDef_78 i ≫ (e i hi.le).hom) :
    ∀ a b : ℕ, ∀ hab : a ≤ b, ∀ hb : b ≤ L,
      (e b hb).hom ≫ t.ideal_prime_eq_zero_lem hab = s.ideal_prime_eq_zero_lem hab ≫ (e a (hab.trans hb)).hom := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      have ht : t.ideal_prime_eq_zero_lem (le_refl a) = 𝟙 (t.IsAbsEqPred4 a) := schemes_curves_eq_of_scheme_lem_608 t (le_refl a)
      have hs : s.ideal_prime_eq_zero_lem (le_refl a) = 𝟙 (s.IsAbsEqPred4 a) := schemes_curves_eq_of_scheme_lem_608 s (le_refl a)
      rw [ht, hs, Category.comp_id, Category.id_comp]
  | succ n hn ih =>
      intro hb
      have hn' : n ≤ L := Nat.le_of_succ_le hb
      have h1 : n ≤ n + 1 := Nat.le_succ n
      rw [← t.schemes_curves_eq_lem_2442 hn h1, ← s.schemes_curves_eq_lem_2442 hn h1, ← t.schemes_curves_eq_lem_2434 n,
        ← s.schemes_curves_eq_lem_2434 n, ← Category.assoc, core_arithmetic_exists_lem_630 n hb, Category.assoc, ih hn']
      simp

theorem SchemesCurvesNs174.schemes_curves_le_of_scheme_lem_30 {X : Scheme.{u}} (s t : SchemesCurvesNs174 X) (L : ℕ)
    (e : ∀ i : ℕ, i ≤ L → (s.IsAbsEqPred4 i ≅ t.IsAbsEqPred4 i))
    (core_arithmetic_exists_lem_630 : ∀ i : ℕ, ∀ hi : i < L,
      (e (i + 1) hi).hom ≫ t.schemesCurvesDef_78 i = s.schemesCurvesDef_78 i ≫ (e i hi.le).hom)
    (witt_subspace_eq_zero_lem_174 : (e 0 (Nat.zero_le _)).hom ≫ t.isoZero.hom = s.isoZero.hom) :
    ∀ b : ℕ, ∀ hb : b ≤ L, (e b hb).hom ≫ t.schemesCurvesDef_52 b = s.schemesCurvesDef_52 b := by
  intro b hb
  have hd := SchemesCurvesNs936.SchemesCurvesNs174.schemes_curves_le_of_scheme_lem_126 s t L e core_arithmetic_exists_lem_630 0 b (Nat.zero_le b) hb
  have h0 : (e 0 ((Nat.zero_le b).trans hb)).hom ≫ t.isoZero.hom = s.isoZero.hom := witt_subspace_eq_zero_lem_174
  rw [SchemesCurvesNs936.SchemesCurvesNs174.schemes_curves_eq_lem_2214, SchemesCurvesNs936.SchemesCurvesNs174.schemes_curves_eq_lem_2214, ← Category.assoc,
    hd, Category.assoc, h0]

theorem schemes_curves_le_of_scheme_lem_84 {X' X : Scheme.{u}}
    (t : SchemesCurvesNs174 X') (s : SchemesCurvesNs174 X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.IsAbsEqPred4 i ⟶ s.IsAbsEqPred4 i))
    (core_arithmetic_exists_lem_630 : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.schemesCurvesDef_78 i) (s.schemesCurvesDef_78 i) (σ i hi.le)) :
    ∀ a b : ℕ, ∀ hab : a ≤ b, ∀ hb : b ≤ L,
      IsPullback (σ b hb) (t.ideal_prime_eq_zero_lem hab) (s.ideal_prime_eq_zero_lem hab) (σ a (hab.trans hb)) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      rw [schemes_curves_eq_of_scheme_lem_608, schemes_curves_eq_of_scheme_lem_608]
      exact (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  | succ b hab ih =>
      intro hb
      have hlt : b < L := hb
      have key := (core_arithmetic_exists_lem_630 b hlt).paste_vert (ih hlt.le)
      have e₁ : t.schemesCurvesDef_78 b ≫ t.ideal_prime_eq_zero_lem hab = t.ideal_prime_eq_zero_lem (hab.trans (Nat.le_succ b)) := by
        rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434, SchemesCurvesNs174.schemes_curves_eq_lem_2442]
      have e₂ : s.schemesCurvesDef_78 b ≫ s.ideal_prime_eq_zero_lem hab = s.ideal_prime_eq_zero_lem (hab.trans (Nat.le_succ b)) := by
        rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434, SchemesCurvesNs174.schemes_curves_eq_lem_2442]
      rw [e₁, e₂] at key
      exact key

theorem schemes_curves_le_of_scheme_lem_22 {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : SchemesCurvesNs174 X') (s : SchemesCurvesNs174 X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.IsAbsEqPred4 i ⟶ s.IsAbsEqPred4 i))
    (witt_subspace_eq_zero_lem_174 : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (core_arithmetic_exists_lem_630 : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.schemesCurvesDef_78 i) (s.schemesCurvesDef_78 i) (σ i hi.le)) :
    ∀ b : ℕ, ∀ hb : b ≤ L,
      IsPullback (σ b hb) (t.schemesCurvesDef_52 b) (s.schemesCurvesDef_52 b) g := by
  intro b hb
  have hA := schemes_curves_le_of_scheme_lem_84 t s L σ core_arithmetic_exists_lem_630 0 b (Nat.zero_le b) hb
  have hsq : CommSq t.isoZero.hom (σ 0 ((Nat.zero_le b).trans hb)) g s.isoZero.hom :=
    ⟨witt_subspace_eq_zero_lem_174.symm⟩
  have hB : IsPullback (σ 0 ((Nat.zero_le b).trans hb)) t.isoZero.hom s.isoZero.hom g :=
    (IsPullback.of_horiz_isIso hsq).flip
  rw [t.schemes_curves_eq_lem_2214 b, s.schemes_curves_eq_lem_2214 b]
  exact hA.paste_vert hB

theorem surj_le_of_scheme_lem {X' X : Scheme.{u}} (g : X' ⟶ X)
    [AlgebraicGeometry.Surjective g]
    (t : SchemesCurvesNs174 X') (s : SchemesCurvesNs174 X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.IsAbsEqPred4 i ⟶ s.IsAbsEqPred4 i))
    (witt_subspace_eq_zero_lem_174 : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (core_arithmetic_exists_lem_630 : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.schemesCurvesDef_78 i) (s.schemesCurvesDef_78 i) (σ i hi.le)) :
    ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Surjective (σ i hi) := by
  intro i hi
  have hsq : IsPullback (σ i hi) (t.schemesCurvesDef_52 i) (s.schemesCurvesDef_52 i) g :=
    schemes_curves_le_of_scheme_lem_22 g t s L σ witt_subspace_eq_zero_lem_174 core_arithmetic_exists_lem_630 i hi
  have hg : AlgebraicGeometry.Surjective g := inferInstance
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) hsq.flip hg

namespace SchemesCurvesNs138

theorem comp {X'' X' X : Scheme.{u}} {ψ : X'' ⟶ X'} {φ : X' ⟶ X}
    {u : SchemesCurvesNs174 X''} {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (hu : SchemesCurvesNs138 ψ u t) (ht : SchemesCurvesNs138 φ t s) :
    SchemesCurvesNs138 (ψ ≫ φ) u s := by
  obtain ⟨val_fld_1682, σ, matrix_linear_eq_lem_13028, hp1, hc1⟩ := hu
  obtain ⟨polynomial_rings_mem_of_mvpoly_poly_lem_170, τ, hz2, hp2, norm_le_lem_26⟩ := ht
  have hle : ∀ i : ℕ, i ≤ u.length → i ≤ t.length := fun i hi => by omega
  have hlt : ∀ i : ℕ, i < u.length → i < t.length := fun i hi => by omega
  refine ⟨val_fld_1682.trans polynomial_rings_mem_of_mvpoly_poly_lem_170, fun i hi => σ i hi ≫ τ i (hle i hi), ?_, ?_, ?_⟩
  · rw [Category.assoc, hz2, ← Category.assoc, matrix_linear_eq_lem_13028, Category.assoc]
  · intro i hi
    exact (hp1 i hi).paste_horiz (hp2 i (hlt i hi))
  · intro i hi
    rw [hc1 i hi, norm_le_lem_26 i (hlt i hi)]
    simp [Scheme.IdealSheafData.comap_comp]

theorem schemes_curves_prop_of_scheme_lem_502 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (h : SchemesCurvesNs138 g t s) (he : t.SchemesCurvesNs26 t') :
    SchemesCurvesNs138 g t' s := by
  have hlen : t.length = s.length := h.1
  obtain ⟨σ, witt_subspace_eq_zero_lem_174, hpb, prop_fld_860⟩ := h.2
  have hlen' : t.length = t'.length := he.1
  obtain ⟨e, h_step_hyp_28298, h_step_hyp_7466, h_step_hyp_45374⟩ := he.2
  have hconv : ∀ i : ℕ, i ≤ t'.length → i ≤ t.length := fun i hi => by omega
  refine ⟨hlen'.symm.trans hlen,
    fun i hi => (e i (hconv i hi)).inv ≫ σ i (hconv i hi), ?_, ?_, ?_⟩
  · have key : ((e 0 (hconv 0 (Nat.zero_le t'.length))).inv ≫
        σ 0 (hconv 0 (Nat.zero_le t'.length))) ≫ s.isoZero.hom = t'.isoZero.hom ≫ g := by
      rw [Category.assoc, witt_subspace_eq_zero_lem_174, Iso.inv_comp_eq, ← Category.assoc, h_step_hyp_28298]
    exact key
  · intro i hi
    have hi' : i < t.length := by omega
    have hsq : CommSq (e (i + 1) hi').inv (t'.schemesCurvesDef_78 i) (t.schemesCurvesDef_78 i) (e i hi'.le).inv := by
      refine ⟨?_⟩
      rw [Iso.inv_comp_eq, ← Category.assoc, h_step_hyp_7466 i hi', Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    exact (IsPullback.of_horiz_isIso hsq).paste_horiz (hpb i hi')
  · intro i hi
    have hi' : i < t.length := by omega
    have key : t'.center i = (s.center i).comap ((e i hi'.le).inv ≫ σ i hi'.le) := by
      rw [Scheme.IdealSheafData.comap_comp, ← prop_fld_860 i hi', ← h_step_hyp_45374 i hi',
        ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
    exact key

theorem schemes_curves_prop_of_scheme_lem_594 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : SchemesCurvesNs174 X'} {s s' : SchemesCurvesNs174 X}
    (h : SchemesCurvesNs138 g t s) (he : s.SchemesCurvesNs26 s') :
    SchemesCurvesNs138 g t s' := by
  obtain ⟨val_fld_1682, σ, matrix_linear_eq_lem_13028, hp1, hc1⟩ := h
  obtain ⟨polynomial_rings_mem_of_mvpoly_poly_lem_170, e, hz2, hp2, norm_le_lem_26⟩ := he
  have hle : ∀ i : ℕ, i ≤ t.length → i ≤ s.length := fun i hi => by omega
  have hlt : ∀ i : ℕ, i < t.length → i < s.length := fun i hi => by omega
  refine ⟨val_fld_1682.trans polynomial_rings_mem_of_mvpoly_poly_lem_170, fun i hi => σ i hi ≫ (e i (hle i hi)).hom, ?_, ?_, ?_⟩
  · rw [Category.assoc, hz2]
    exact matrix_linear_eq_lem_13028
  · intro i hi
    refine (hp1 i hi).paste_horiz ?_
    exact IsPullback.of_horiz_isIso ⟨hp2 i (hlt i hi)⟩
  · intro i hi
    have h2 := norm_le_lem_26 i (hlt i hi)
    rw [hc1 i hi, ← h2]
    simp [Scheme.IdealSheafData.comap_comp]

private theorem schemes_curves_eq_of_scheme_lem_382 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) :
    s.schemesCurvesDef_52 0 = s.isoZero.hom := by
  rw [SchemesCurvesNs174.schemes_curves_eq_lem_2214, schemes_curves_eq_of_scheme_lem_608 s (le_refl 0), Category.id_comp]

private theorem schemes_curves_eq_of_scheme_lem_748 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) (i : ℕ) :
    s.schemesCurvesDef_78 i ≫ s.schemesCurvesDef_52 i = s.schemesCurvesDef_52 (i + 1) := by
  rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434, SchemesCurvesNs174.schemes_curves_eq_lem_1100]

theorem convex_measure_mem_lem_14 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (h : SchemesCurvesNs138 g t s) (h' : SchemesCurvesNs138 g t' s) :
    t.SchemesCurvesNs26 t' := by
  obtain ⟨hl, σ, hz, hp, hc⟩ := h
  obtain ⟨hl', τ, hz', hp', hc'⟩ := h'
  have hlen : t.length ≤ t'.length := le_of_eq (hl.trans hl'.symm)
  have hA : ∀ i : ℕ, ∀ hi : i ≤ t.length,
      IsPullback (σ i hi) (t.schemesCurvesDef_52 i) (s.schemesCurvesDef_52 i) g :=
    schemes_curves_le_of_scheme_lem_22 g t s t.length σ hz hp
  have hB : ∀ i : ℕ, ∀ hi : i ≤ t'.length,
      IsPullback (τ i hi) (t'.schemesCurvesDef_52 i) (s.schemesCurvesDef_52 i) g :=
    schemes_curves_le_of_scheme_lem_22 g t' s t'.length τ hz' hp'
  have key : ∀ i : ℕ, ∀ hi : i ≤ t.length, ∃ e : t.IsAbsEqPred4 i ≅ t'.IsAbsEqPred4 i,
      e.hom ≫ τ i (hi.trans hlen) = σ i hi ∧ e.hom ≫ t'.schemesCurvesDef_52 i = t.schemesCurvesDef_52 i :=
    fun i hi =>
      ⟨(hA i hi).isoIsPullback _ _ (hB i (hi.trans hlen)),
        (hA i hi).isoIsPullback_hom_fst _ _ (hB i (hi.trans hlen)),
        (hA i hi).isoIsPullback_hom_snd _ _ (hB i (hi.trans hlen))⟩
  choose e he1 matrix_linear_eq_lem_6442 using key
  refine ⟨hl.trans hl'.symm, e, ?_, ?_, ?_⟩
  · have h0 := matrix_linear_eq_lem_6442 0 (Nat.zero_le t.length)
    rwa [schemes_curves_eq_of_scheme_lem_382 t', schemes_curves_eq_of_scheme_lem_382 t] at h0
  · intro i hi
    have norm_le_lem_352 : i < t'.length := lt_of_lt_of_le hi hlen
    refine (hB i (hi.le.trans hlen)).hom_ext ?_ ?_
    · have abelianHeightsDef_260 : τ (i + 1) norm_le_lem_352 ≫ s.schemesCurvesDef_78 i = t'.schemesCurvesDef_78 i ≫ τ i norm_le_lem_352.le :=
        (hp' i norm_le_lem_352).w
      have complexAnalyticDef_38 : σ (i + 1) hi ≫ s.schemesCurvesDef_78 i = t.schemesCurvesDef_78 i ≫ σ i hi.le := (hp i hi).w
      rw [Category.assoc, Category.assoc, ← abelianHeightsDef_260, he1 i hi.le, ← Category.assoc,
        he1 (i + 1) hi]
      exact complexAnalyticDef_38
    · rw [Category.assoc, Category.assoc, schemes_curves_eq_of_scheme_lem_748 t' i,
        matrix_linear_eq_lem_6442 (i + 1) hi, matrix_linear_eq_lem_6442 i hi.le, schemes_curves_eq_of_scheme_lem_748 t i]
  · intro i hi
    have norm_le_lem_352 : i < t'.length := lt_of_lt_of_le hi hlen
    rw [hc' i norm_le_lem_352, hc i hi, ← he1 i hi.le]
    simp [Scheme.IdealSheafData.comap_comp]

theorem schemes_curves_eq_of_scheme_lem_928 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (h : SchemesCurvesNs138 g t s) (i : ℕ) (hi : i < s.length)
    (hs : s.center i = ⊤) : t.center i = ⊤ := by
  obtain ⟨hlen, σ, -, -, prop_fld_860⟩ := h
  have hi' : i < t.length := by omega
  rw [prop_fld_860 i hi', hs, Scheme.IdealSheafData.comap_top]

theorem schemes_curves_ne_of_scheme_lem_6 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (h : SchemesCurvesNs138 g t s)
    (ht : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) :
    ∀ i : ℕ, i < s.length → s.center i ≠ ⊤ := by
  obtain ⟨hlen, _, _, _, prop_fld_860⟩ := h
  intro i hi htop
  have hi' : i < t.length := by omega
  refine ht i hi' ?_
  rw [prop_fld_860 i hi', htop]
  simp

private theorem schemes_curves_eq_of_ideal_surj_lem_10 {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    [AlgebraicGeometry.Surjective f] (I : Z.IdealSheafData)
    (h : I.comap f = ⊤) : I = ⊤ := by
  refine (Scheme.IdealSheafData.support_eq_bot_iff I).mp ?_
  have hsup := Scheme.IdealSheafData.support_comap I f
  rw [h, Scheme.IdealSheafData.support_top] at hsup
  refine TopologicalSpace.Closeds.coe_eq_empty.mp (Set.eq_empty_of_forall_notMem ?_)
  intro z hz
  obtain ⟨y, hy⟩ := f.surjective z
  rw [← hy] at hz
  have h2 : y ∈ (⊥ : TopologicalSpace.Closeds ↥Y) := by
    rw [hsup]
    exact hz
  exact h2

theorem schemes_curves_iff_of_surj_scheme_lem {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g]
    {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (h : SchemesCurvesNs138 g t s) (i : ℕ) (hi : i < s.length) :
    t.center i = ⊤ ↔ s.center i = ⊤ := by
  refine ⟨?_, fun hs => schemes_curves_eq_of_scheme_lem_928 h i hi hs⟩
  intro ht
  obtain ⟨hlen, σ, witt_subspace_eq_zero_lem_174, hpb, prop_fld_860⟩ := h
  have hi' : i < t.length := by omega
  have hsurj : AlgebraicGeometry.Surjective (σ i hi'.le) :=
    surj_le_of_scheme_lem g t s t.length σ witt_subspace_eq_zero_lem_174 hpb i hi'.le
  have hc := prop_fld_860 i hi'
  rw [ht] at hc
  exact schemes_curves_eq_of_ideal_surj_lem_10 (σ i hi'.le) (s.center i) hc.symm

end SchemesCurvesNs138

end SchemesCurvesNs936
