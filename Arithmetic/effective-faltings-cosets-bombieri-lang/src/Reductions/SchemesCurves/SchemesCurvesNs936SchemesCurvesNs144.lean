import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves874
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SuppIffIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace SchemesCurvesNs936

def SchemesCurvesNs144 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemesCurvesNs174 X')
    (s : SchemesCurvesNs174 X) : Prop :=
  ∃ (r : ℕ → ℕ) (e : ∀ i, i ≤ s'.length → (s'.IsAbsEqPred4 i ≅ pullback φ (s.schemesCurvesDef_52 (r i)))),
    (∀ i < s'.length, r i < s.length) ∧
    (∀ i j : ℕ, j ≤ s'.length → i < j → r i < r j) ∧
    r s'.length = s.length ∧
    (∀ i < s.length, (¬ ∃ j < s'.length, r j = i) →
      ¬ ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.schemesCurvesDef_52 i))).support) ∧
    (∀ (i : ℕ) (hi : i ≤ s'.length),
      (e i hi).hom ≫ pullback.fst φ (s.schemesCurvesDef_52 (r i)) = s'.schemesCurvesDef_52 i) ∧
    (∀ (i : ℕ) (hi : i < s'.length) (hr : r i ≤ r (i + 1)),
      s'.schemesCurvesDef_78 i ≫ (e i (Nat.le_of_lt hi)).hom =
        (e (i + 1) (Nat.succ_le_of_lt hi)).hom ≫ s.schemeDef_2 φ hr) ∧
    (∀ (i : ℕ) (hi : i < s'.length),
      s'.center i =
        (s.center (r i)).comap
          ((e i (Nat.le_of_lt hi)).hom ≫ pullback.snd φ (s.schemesCurvesDef_52 (r i))))

private theorem supp_iff_of_ideal_scheme_lem_16 {X : Scheme.{u}} (I : X.IdealSheafData) :
    I ≠ ⊤ ↔ ∃ x, x ∈ I.support := by
  have hiff : I.support = ⊥ ↔ I = ⊤ := by simp
  constructor
  · intro coeff_ne_zero_of_val_lem
    by_contra hx
    refine coeff_ne_zero_of_val_lem (hiff.mp (SetLike.ext fun y => ⟨fun hy => ?_, fun hy => (hy : False).elim⟩))
    exact absurd (⟨y, hy⟩ : ∃ x, x ∈ I.support) hx
  · rintro ⟨x, hx⟩ hI
    rw [hiff.mpr hI] at hx
    exact hx

private theorem schemes_curves_ne_of_ideal_scheme_lem_6 {X Y : Scheme.{u}} (E : X ≅ Y) (J : Y.IdealSheafData)
    (h : J ≠ ⊤) : J.comap E.hom ≠ ⊤ := by
  intro hc
  apply h
  have matrix_eq_zero_lem_168 : J = (J.comap E.hom).comap E.inv := by
    rw [← Scheme.IdealSheafData.comap_comp, E.inv_hom_id, Scheme.IdealSheafData.comap_id]
  rw [matrix_eq_zero_lem_168, hc, Scheme.IdealSheafData.comap_top]

private theorem schemes_curves_eq_of_scheme_lem_550 {A B C : Scheme.{u}} (u : A ⟶ B) {f g : B ⟶ C} (hfg : f = g)
    {k : A ⟶ C} (hk : u ≫ g = k) : u ≫ f = k := by
  rw [hfg]
  exact hk

private theorem schemes_curves_eq_of_scheme_lem_128 {A B C D : Scheme.{u}} {u : A ⟶ B} {v : B ⟶ C} {w : A ⟶ C}
    (h : u ≫ v = w) (k : C ⟶ D) : u ≫ v ≫ k = w ≫ k := by
  rw [← Category.assoc, h]

private theorem schemes_curves_eq_of_ideal_scheme_lem_622 {A B : Scheme.{u}} {u v : A ⟶ B} (h : u = v) (I : B.IdealSheafData) :
    I.comap u = I.comap v := by
  rw [h]

private theorem schemes_curves_eq_of_ideal_scheme_lem_396 {A B : Scheme.{u}} (u : A ⟶ B) {I J : B.IdealSheafData}
    (h : I = J) : I.comap u = J.comap u := by
  rw [h]

private noncomputable def schemeDef_4 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) : pullback φ f ⟶ pullback φ g :=
  pullback.lift (pullback.fst φ f) (pullback.snd φ f ≫ θ.hom)
    (by rw [Category.assoc, hθ]; exact pullback.condition)

private theorem schemes_curves_eq_of_scheme_lem_696 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    schemeDef_4 φ f g θ hθ ≫ pullback.fst φ g = pullback.fst φ f :=
  pullback.lift_fst _ _ _

private theorem schemes_curves_eq_of_scheme_lem_660 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    schemeDef_4 φ f g θ hθ ≫ pullback.snd φ g = pullback.snd φ f ≫ θ.hom :=
  pullback.lift_snd _ _ _

private noncomputable def schemeDef_204 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) : pullback φ f ≅ pullback φ g where
  hom := schemeDef_4 φ f g θ hθ
  inv := schemeDef_4 φ g f θ.symm (by rw [← hθ, Iso.symm_hom, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, schemes_curves_eq_of_scheme_lem_696, schemes_curves_eq_of_scheme_lem_696, Category.id_comp]
    · rw [Category.assoc, schemes_curves_eq_of_scheme_lem_660, ← Category.assoc, schemes_curves_eq_of_scheme_lem_660, Category.assoc, Iso.symm_hom,
        θ.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, schemes_curves_eq_of_scheme_lem_696, schemes_curves_eq_of_scheme_lem_696, Category.id_comp]
    · rw [Category.assoc, schemes_curves_eq_of_scheme_lem_660, ← Category.assoc, schemes_curves_eq_of_scheme_lem_660, Category.assoc, Iso.symm_hom,
        θ.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem schemes_curves_eq_of_scheme_lem_1026 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    (schemeDef_204 φ f g θ hθ).hom ≫ pullback.fst φ g = pullback.fst φ f :=
  schemes_curves_eq_of_scheme_lem_696 φ f g θ hθ

private theorem schemes_curves_eq_of_scheme_lem_692 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    (schemeDef_204 φ f g θ hθ).hom ≫ pullback.snd φ g = pullback.snd φ f ≫ θ.hom :=
  schemes_curves_eq_of_scheme_lem_660 φ f g θ hθ

private theorem schemes_curves_eq_of_scheme_lem_36 {X X' A Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (u : A ≅ pullback φ f) (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    ∃ v : A ≅ pullback φ g,
      v.hom ≫ pullback.fst φ g = u.hom ≫ pullback.fst φ f ∧
      v.hom ≫ pullback.snd φ g = u.hom ≫ pullback.snd φ f ≫ θ.hom := by
  refine ⟨u ≪≫ schemeDef_204 φ f g θ hθ, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, schemes_curves_eq_of_scheme_lem_1026]
  · rw [Iso.trans_hom, Category.assoc, schemes_curves_eq_of_scheme_lem_692]

private theorem schemes_curves_iff_of_ideal_scheme_lem_18 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X)
    (g : Z' ⟶ X) (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) (I : Z.IdealSheafData)
    (J : Z'.IdealSheafData) (hIJ : J.comap θ.hom = I) :
    (I.comap (pullback.snd φ f) ≠ ⊤) ↔ (J.comap (pullback.snd φ g) ≠ ⊤) := by
  have h_eq_hyp_322 : (J.comap (pullback.snd φ g)).comap (schemeDef_204 φ f g θ hθ).hom
      = I.comap (pullback.snd φ f) := by
    rw [← Scheme.IdealSheafData.comap_comp, schemes_curves_eq_of_scheme_lem_692, Scheme.IdealSheafData.comap_comp, hIJ]
  constructor
  · intro h hc
    apply h
    rw [← h_eq_hyp_322, hc, Scheme.IdealSheafData.comap_top]
  · intro h
    rw [← h_eq_hyp_322]
    exact schemes_curves_ne_of_ideal_scheme_lem_6 (schemeDef_204 φ f g θ hθ) _ h

private theorem schemes_curves_iff_of_scheme_lem_16 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : SchemesCurvesNs174 X)
    (i : ℕ) :
    ((s.center (s.schemesCurvesDef_652 i)).comap (pullback.snd φ (s.schemesCurvesDef_52 (s.schemesCurvesDef_652 i))) ≠ ⊤) ↔
      ((s.schemesCurvesDef_272.center i).comap (pullback.snd φ (s.schemesCurvesDef_272.schemesCurvesDef_52 i)) ≠ ⊤) :=
  schemes_curves_iff_of_ideal_scheme_lem_18 φ (s.schemesCurvesDef_52 (s.schemesCurvesDef_652 i)) (s.schemesCurvesDef_272.schemesCurvesDef_52 i) (Iso.refl _)
    ((Category.id_comp (s.schemesCurvesDef_272.schemesCurvesDef_52 i)).trans (s.schemes_curves_eq_lem_3958 i))
    (s.center (s.schemesCurvesDef_652 i)) (s.schemesCurvesDef_272.center i) (Scheme.IdealSheafData.comap_id _)

private theorem schemes_curves_eq_of_scheme_lem_316 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) {a b : ℕ} (hab : a = b) :
    (eqToIso (congrArg s.IsAbsEqPred4 hab)).hom ≫ s.schemesCurvesDef_52 b = s.schemesCurvesDef_52 a := by
  subst hab
  simp

private theorem schemes_curves_eq_of_scheme_lem_678 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) {a b : ℕ} (hab : a = b) :
    (s.center b).comap (eqToIso (congrArg s.IsAbsEqPred4 hab)).hom = s.center a := by
  subst hab
  simp

private theorem schemes_curves_eq_of_scheme_lem_298 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) {p q p' q' : ℕ}
    (hp : p = p') (hq : q = q') (hpq : p ≤ q) (hpq' : p' ≤ q') :
    s.ideal_prime_eq_zero_lem hpq ≫ (eqToIso (congrArg s.IsAbsEqPred4 hp)).hom
      = (eqToIso (congrArg s.IsAbsEqPred4 hq)).hom ≫ s.ideal_prime_eq_zero_lem hpq' := by
  subst hp
  subst hq
  simp

private theorem schemes_curves_ne_of_scheme_lem_14 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : SchemesCurvesNs174 X)
    {a b : ℕ} (hab : a = b)
    (h : (s.center b).comap (pullback.snd φ (s.schemesCurvesDef_52 b)) ≠ ⊤) :
    (s.center a).comap (pullback.snd φ (s.schemesCurvesDef_52 a)) ≠ ⊤ := by
  subst hab
  exact h

private theorem schemes_curves_eq_of_scheme_lem_1016 {X X' : Scheme.{u}} (s : SchemesCurvesNs174 X) (φ : X' ⟶ X) {i : ℕ}
    (h : i ≤ i) : s.schemeDef_2 φ h = 𝟙 (pullback φ (s.schemesCurvesDef_52 i)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.schemes_curves_eq_of_scheme_lem_6, Category.id_comp]
  · rw [s.schemes_curves_eq_of_scheme_lem_4, s.schemes_curves_eq_lem_2952, Category.comp_id, Category.id_comp]

private theorem schemes_curves_eq_of_scheme_lem_216 {X X' : Scheme.{u}} (s : SchemesCurvesNs174 X) (φ : X' ⟶ X)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    s.schemeDef_2 φ hbc ≫ s.schemeDef_2 φ hab = s.schemeDef_2 φ (hab.trans hbc) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, s.schemes_curves_eq_of_scheme_lem_6, s.schemes_curves_eq_of_scheme_lem_6, s.schemes_curves_eq_of_scheme_lem_6]
  · rw [Category.assoc, s.schemes_curves_eq_of_scheme_lem_4, ← Category.assoc, s.schemes_curves_eq_of_scheme_lem_4, Category.assoc,
      s.schemes_curves_eq_lem_2442, s.schemes_curves_eq_of_scheme_lem_4]

private theorem schemes_curves_eq_of_scheme_lem_356 {X X' : Scheme.{u}} (s : SchemesCurvesNs174 X) (φ : X' ⟶ X)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) {W : Scheme.{u}}
    (k : pullback φ (s.schemesCurvesDef_52 a) ⟶ W) :
    s.schemeDef_2 φ hbc ≫ s.schemeDef_2 φ hab ≫ k
      = s.schemeDef_2 φ (hab.trans hbc) ≫ k := by
  rw [← Category.assoc, schemes_curves_eq_of_scheme_lem_216]

private theorem schemes_curves_eq_of_scheme_lem_764 {X X' : Scheme.{u}} (s : SchemesCurvesNs174 X) (φ : X' ⟶ X)
    {i i' : ℕ} (h : i ≤ i') {W : Scheme.{u}} (k : s.IsAbsEqPred4 i ⟶ W) :
    s.schemeDef_2 φ h ≫ pullback.snd φ (s.schemesCurvesDef_52 i) ≫ k
      = pullback.snd φ (s.schemesCurvesDef_52 i') ≫ s.ideal_prime_eq_zero_lem h ≫ k := by
  rw [← Category.assoc, s.schemes_curves_eq_of_scheme_lem_4, Category.assoc]

namespace SchemesCurvesNs144

theorem schemes_curves_prop_of_scheme_lem_422 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : SchemesCurvesNs174 X'}
    {s : SchemesCurvesNs174 X} (h : SchemesCurvesNs144 φ s' s) :
    SchemesCurvesNs566 φ s'.schemesCurvesDef_272 s.schemesCurvesDef_272 := by
  obtain ⟨r, e, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := h
  have hle : ∀ j : ℕ, j ≤ s'.IsSchemesCurvesLePred46 → s'.schemesCurvesDef_652 j ≤ s'.length := fun j hj =>
    s'.schemes_curves_le_lem_28 hj
  have h_step_hyp_6054 : ∀ i i' : ℕ, i ≤ i' → i' ≤ s'.length → r i ≤ r i' := by
    intro i i' hii hi'
    rcases eq_or_lt_of_le hii with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (h2 i i' hi' hlt)
  have h_step_hyp_8128 : ∀ (i i' : ℕ) (hii' : i ≤ i') (hi' : i' ≤ s'.length) {W : Scheme.{u}}
      (k : pullback φ (s.schemesCurvesDef_52 (r i)) ⟶ W),
      s'.ideal_prime_eq_zero_lem hii' ≫ (e i (hii'.trans hi')).hom ≫ k
        = (e i' hi').hom ≫ s.schemeDef_2 φ (h_step_hyp_6054 i i' hii' hi') ≫ k := by
    intro i i' hii'
    induction i', hii' using Nat.le_induction with
    | base =>
      intro hi W k
      rw [s'.schemes_curves_eq_lem_2952, Category.id_comp, schemes_curves_eq_of_scheme_lem_1016, Category.id_comp]
    | succ m hm ih =>
      intro hi W k
      have hm' : m ≤ s'.length := le_trans (Nat.le_succ m) hi
      have h_lt_hyp_2150 : m < s'.length := lt_of_lt_of_le (Nat.lt_succ_self m) hi
      have h_le_hyp_5630 : r m ≤ r (m + 1) := h_step_hyp_6054 m (m + 1) (Nat.le_succ m) hi
      have core_arithmetic_exists_lem_630 : s'.schemesCurvesDef_78 m ≫ (e m hm').hom
          = (e (m + 1) hi).hom ≫ s.schemeDef_2 φ h_le_hyp_5630 := core_arithmetic_eq_lem_23628 m h_lt_hyp_2150 h_le_hyp_5630
      have h_exists_hyp_268 : s'.ideal_prime_eq_zero_lem (hm.trans (Nat.le_succ m)) = s'.schemesCurvesDef_78 m ≫ s'.ideal_prime_eq_zero_lem hm := by
        rw [s'.schemes_curves_eq_lem_2434]
        exact (s'.schemes_curves_eq_lem_2442 hm (Nat.le_succ m)).symm
      rw [h_exists_hyp_268, Category.assoc, ih hm' k, ← Category.assoc, core_arithmetic_exists_lem_630, Category.assoc,
        schemes_curves_eq_of_scheme_lem_356]
  have key : ∀ j : ℕ, ∃ k : ℕ, j ≤ s'.IsSchemesCurvesLePred46 → s.schemesCurvesDef_652 k = r (s'.schemesCurvesDef_652 j) := by
    intro j
    rcases lt_trichotomy j s'.IsSchemesCurvesLePred46 with hj | hj | hj
    · have ha : s'.schemesCurvesDef_652 j < s'.length := s'.schemes_curves_lt_lem_88 hj
      have hc : s'.center (s'.schemesCurvesDef_652 j) ≠ ⊤ := s'.schemes_curves_ne_lem hj
      have norm_le_lem_26 : s.center (r (s'.schemesCurvesDef_652 j)) ≠ ⊤ := by
        intro hcc
        apply hc
        rw [h7 (s'.schemesCurvesDef_652 j) ha, hcc, Scheme.IdealSheafData.comap_top]
      obtain ⟨k, _, core_arithmetic_eq_lem_1694⟩ := s.schemes_curves_exists_lem_96 (h1 _ ha) norm_le_lem_26
      exact ⟨k, fun _ => core_arithmetic_eq_lem_1694⟩
    · refine ⟨s.IsSchemesCurvesLePred46, fun _ => ?_⟩
      rw [s.schemes_curves_eq_lem_1168, hj, s'.schemes_curves_eq_lem_1168, h3]
    · exact ⟨0, fun hle' => absurd hle' (not_le.mpr hj)⟩
  choose μ hμ using key
  have hθ : ∀ (j : ℕ) (hj : j ≤ s'.IsSchemesCurvesLePred46),
      (eqToIso (congrArg s.IsAbsEqPred4 (hμ j hj).symm)).hom ≫ s.schemesCurvesDef_272.schemesCurvesDef_52 (μ j)
        = s.schemesCurvesDef_52 (r (s'.schemesCurvesDef_652 j)) := by
    intro j hj
    exact schemes_curves_eq_of_scheme_lem_550 ((eqToIso (congrArg s.IsAbsEqPred4 (hμ j hj).symm)).hom)
      (s.schemes_curves_eq_lem_3958 (μ j)) (schemes_curves_eq_of_scheme_lem_316 s (hμ j hj).symm)
  have h_step_hyp_10822 : ∀ (j : ℕ) (hj : j ≤ s'.IsSchemesCurvesLePred46),
      ∃ v : s'.schemesCurvesDef_272.IsAbsEqPred4 j ≅ pullback φ (s.schemesCurvesDef_272.schemesCurvesDef_52 (μ j)),
        v.hom ≫ pullback.fst φ (s.schemesCurvesDef_272.schemesCurvesDef_52 (μ j))
            = (e (s'.schemesCurvesDef_652 j) (hle j hj)).hom ≫
                pullback.fst φ (s.schemesCurvesDef_52 (r (s'.schemesCurvesDef_652 j))) ∧
        v.hom ≫ pullback.snd φ (s.schemesCurvesDef_272.schemesCurvesDef_52 (μ j))
            = (e (s'.schemesCurvesDef_652 j) (hle j hj)).hom ≫
                pullback.snd φ (s.schemesCurvesDef_52 (r (s'.schemesCurvesDef_652 j))) ≫
                  (eqToIso (congrArg s.IsAbsEqPred4 (hμ j hj).symm)).hom := by
    intro j hj
    exact schemes_curves_eq_of_scheme_lem_36 φ (s.schemesCurvesDef_52 (r (s'.schemesCurvesDef_652 j))) (s.schemesCurvesDef_272.schemesCurvesDef_52 (μ j))
      (e (s'.schemesCurvesDef_652 j) (hle j hj)) (eqToIso (congrArg s.IsAbsEqPred4 (hμ j hj).symm)) (hθ j hj)
  choose E h_step_hyp_20248 h_step_hyp_16304 using h_step_hyp_10822
  have h_step_hyp_48288 : ∀ (j : ℕ) (hj : j ≤ s'.IsSchemesCurvesLePred46),
      (E j hj).hom ≫ pullback.fst φ (s.schemesCurvesDef_272.schemesCurvesDef_52 (μ j)) = s'.schemesCurvesDef_272.schemesCurvesDef_52 j := by
    intro j hj
    exact ((h_step_hyp_20248 j hj).trans (h5 (s'.schemesCurvesDef_652 j) (hle j hj))).trans
      (s'.schemes_curves_eq_lem_3958 j).symm
  unfold SchemesCurvesNs566
  refine ⟨μ, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hh := hμ j (le_of_lt hj)
    have hlt : s.schemesCurvesDef_652 (μ j) < s.schemesCurvesDef_652 s.IsSchemesCurvesLePred46 := by
      rw [hh, s.schemes_curves_eq_lem_1168]
      exact h1 (s'.schemesCurvesDef_652 j) (s'.schemes_curves_lt_lem_88 hj)
    exact s.mono_eq_lem_38.lt_iff_lt.mp hlt
  · intro j k hk hjk
    have hj1 : j ≤ s'.IsSchemesCurvesLePred46 := le_of_lt (lt_of_lt_of_le hjk hk)
    have hlt : s.schemesCurvesDef_652 (μ j) < s.schemesCurvesDef_652 (μ k) := by
      rw [hμ j hj1, hμ k hk]
      exact h2 (s'.schemesCurvesDef_652 j) (s'.schemesCurvesDef_652 k) (hle k hk) (s'.mono_eq_lem_38 hjk)
    exact s.mono_eq_lem_38.lt_iff_lt.mp hlt
  · have hh : s.schemesCurvesDef_652 (μ s'.IsSchemesCurvesLePred46) = s.schemesCurvesDef_652 s.IsSchemesCurvesLePred46 := by
      rw [hμ s'.IsSchemesCurvesLePred46 le_rfl, s'.schemes_curves_eq_lem_1168, h3, s.schemes_curves_eq_lem_1168]
    exact s.mono_eq_lem_38.injective hh
  · intro i hi
    have hi' : i < s.IsSchemesCurvesLePred46 := hi
    have h_le_hyp_14560 : s.schemesCurvesDef_652 i < s.length := s.schemes_curves_lt_lem_88 hi'
    constructor
    · intro hx
      have coeff_ne_zero_of_val_lem : (s.center (s.schemesCurvesDef_652 i)).comap
          (pullback.snd φ (s.schemesCurvesDef_52 (s.schemesCurvesDef_652 i))) ≠ ⊤ :=
        (schemes_curves_iff_of_scheme_lem_16 φ s i).mpr ((supp_iff_of_ideal_scheme_lem_16 _).mpr hx)
      obtain ⟨ideal_zmod_eventually_lem, hj0, h_ne_zero_hyp_1304⟩ : ∃ j < s'.length, r j = s.schemesCurvesDef_652 i := by
        by_contra hcon
        exact h4 (s.schemesCurvesDef_652 i) h_le_hyp_14560 hcon ((supp_iff_of_ideal_scheme_lem_16 _).mp coeff_ne_zero_of_val_lem)
      have hK : (s.center (r ideal_zmod_eventually_lem)).comap (pullback.snd φ (s.schemesCurvesDef_52 (r ideal_zmod_eventually_lem))) ≠ ⊤ :=
        schemes_curves_ne_of_scheme_lem_14 φ s h_ne_zero_hyp_1304 coeff_ne_zero_of_val_lem
      have prop_fld_860 : s'.center ideal_zmod_eventually_lem ≠ ⊤ := by
        rw [h7 ideal_zmod_eventually_lem hj0, Scheme.IdealSheafData.comap_comp]
        exact schemes_curves_ne_of_ideal_scheme_lem_6 (e ideal_zmod_eventually_lem (le_of_lt hj0)) _ hK
      obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := s'.schemes_curves_exists_lem_96 hj0 prop_fld_860
      refine ⟨k, schemes_curves_mem_lem_272, ?_⟩
      apply s.mono_eq_lem_38.injective
      rw [hμ k (le_of_lt schemes_curves_mem_lem_272), core_arithmetic_eq_lem_1694]
      exact h_ne_zero_hyp_1304
    · rintro ⟨j, hj, rfl⟩
      refine (supp_iff_of_ideal_scheme_lem_16 _).mp ((schemes_curves_iff_of_scheme_lem_16 φ s (μ j)).mp ?_)
      refine schemes_curves_ne_of_scheme_lem_14 φ s (hμ j (le_of_lt hj)) ?_
      intro hcc
      refine s'.schemes_curves_ne_lem hj ?_
      rw [h7 (s'.schemesCurvesDef_652 j) (s'.schemes_curves_lt_lem_88 hj), Scheme.IdealSheafData.comap_comp, hcc,
        Scheme.IdealSheafData.comap_top]
  · exact fun i hi => h_step_hyp_48288 i hi
  · intro j hj hr
    have hj1 : j ≤ s'.IsSchemesCurvesLePred46 := le_of_lt hj
    have hj2 : j + 1 ≤ s'.IsSchemesCurvesLePred46 := hj
    have h_step_hyp_36896 : s'.schemesCurvesDef_652 (j + 1) ≤ s'.length := hle (j + 1) hj2
    have core_arithmetic_exists_lem_630 : s'.schemesCurvesDef_652 j ≤ s'.schemesCurvesDef_652 (j + 1) := le_of_lt (s'.schemes_curves_lt_lem_8 j)
    have h_eq_hyp_2206 : r (s'.schemesCurvesDef_652 j) ≤ r (s'.schemesCurvesDef_652 (j + 1)) :=
      h_step_hyp_6054 (s'.schemesCurvesDef_652 j) (s'.schemesCurvesDef_652 (j + 1)) core_arithmetic_exists_lem_630 h_step_hyp_36896
    refine pullback.hom_ext ?_ ?_
    · have hL : (s'.schemesCurvesDef_272.schemesCurvesDef_78 j ≫ (E j hj1).hom)
          ≫ pullback.fst φ (s.schemesCurvesDef_272.schemesCurvesDef_52 (μ j)) = s'.schemesCurvesDef_272.schemesCurvesDef_52 (j + 1) := by
        rw [Category.assoc, h_step_hyp_48288 j hj1]
        exact (s'.schemesCurvesDef_272.schemes_curves_eq_lem_3602 j).symm
      have hR : ((E (j + 1) hj2).hom ≫ s.schemesCurvesDef_272.schemeDef_2 φ hr)
          ≫ pullback.fst φ (s.schemesCurvesDef_272.schemesCurvesDef_52 (μ j)) = s'.schemesCurvesDef_272.schemesCurvesDef_52 (j + 1) := by
        rw [Category.assoc, SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_6, h_step_hyp_48288 (j + 1) hj2]
      exact hL.trans hR.symm
    · have hL := (Category.assoc (s'.schemesCurvesDef_272.schemesCurvesDef_78 j) (E j hj1).hom
            (pullback.snd φ (s.schemesCurvesDef_272.schemesCurvesDef_52 (μ j)))).trans
          (((whisker_eq (s'.schemesCurvesDef_272.schemesCurvesDef_78 j) (h_step_hyp_16304 j hj1)).trans
              (eq_whisker (s'.schemes_curves_eq_lem_1712 j) _)).trans
            ((h_step_hyp_8128 (s'.schemesCurvesDef_652 j) (s'.schemesCurvesDef_652 (j + 1)) core_arithmetic_exists_lem_630 h_step_hyp_36896 _).trans
              ((whisker_eq _ (schemes_curves_eq_of_scheme_lem_764 s φ h_eq_hyp_2206 _)).trans
                (whisker_eq _ (whisker_eq _
                  (schemes_curves_eq_of_scheme_lem_298 s (hμ j hj1).symm (hμ (j + 1) hj2).symm h_eq_hyp_2206
                    (s.mono_le_lem_74 hr)))))))
      have hR := (Category.assoc (E (j + 1) hj2).hom (s.schemesCurvesDef_272.schemeDef_2 φ hr)
            (pullback.snd φ (s.schemesCurvesDef_272.schemesCurvesDef_52 (μ j)))).trans
          ((whisker_eq (E (j + 1) hj2).hom
              (SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_4 s.schemesCurvesDef_272 φ hr)).trans
            ((schemes_curves_eq_of_scheme_lem_128 (h_step_hyp_16304 (j + 1) hj2) (s.schemesCurvesDef_272.ideal_prime_eq_zero_lem hr)).trans
              ((Category.assoc _ _ _).trans
                ((whisker_eq _ (Category.assoc _ _ _)).trans
                  (whisker_eq _ (whisker_eq _
                    (whisker_eq _ (s.schemes_curves_eq_lem_2172 hr))))))))
      exact hL.trans hR.symm
  · intro j hj
    have hj1 : j ≤ s'.IsSchemesCurvesLePred46 := le_of_lt hj
    have haj : s'.schemesCurvesDef_652 j < s'.length := s'.schemes_curves_lt_lem_88 hj
    refine Eq.trans ?_ (schemes_curves_eq_of_ideal_scheme_lem_622 (h_step_hyp_16304 j hj1) (s.center (s.schemesCurvesDef_652 (μ j)))).symm
    have hA := (schemes_curves_eq_of_scheme_lem_678 s (hμ j hj1).symm).symm
    have hB := schemes_curves_eq_of_ideal_scheme_lem_396 (pullback.snd φ (s.schemesCurvesDef_52 (r (s'.schemesCurvesDef_652 j)))) hA
    have hC := schemes_curves_eq_of_ideal_scheme_lem_396 (e (s'.schemesCurvesDef_652 j) (hle j hj1)).hom hB
    have hD : (s.center (r (s'.schemesCurvesDef_652 j))).comap
          ((e (s'.schemesCurvesDef_652 j) (hle j hj1)).hom ≫
            pullback.snd φ (s.schemesCurvesDef_52 (r (s'.schemesCurvesDef_652 j))))
        = ((s.center (r (s'.schemesCurvesDef_652 j))).comap
            (pullback.snd φ (s.schemesCurvesDef_52 (r (s'.schemesCurvesDef_652 j))))).comap
              (e (s'.schemesCurvesDef_652 j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    have val_fld_1674 : (s.center (s.schemesCurvesDef_652 (μ j))).comap
          ((e (s'.schemesCurvesDef_652 j) (hle j hj1)).hom ≫
            pullback.snd φ (s.schemesCurvesDef_52 (r (s'.schemesCurvesDef_652 j))) ≫
              (eqToIso (congrArg s.IsAbsEqPred4 (hμ j hj1).symm)).hom)
        = ((s.center (s.schemesCurvesDef_652 (μ j))).comap
            (pullback.snd φ (s.schemesCurvesDef_52 (r (s'.schemesCurvesDef_652 j))) ≫
              (eqToIso (congrArg s.IsAbsEqPred4 (hμ j hj1).symm)).hom)).comap
                (e (s'.schemesCurvesDef_652 j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    have val_fld_2760 : ((s.center (s.schemesCurvesDef_652 (μ j))).comap
          (pullback.snd φ (s.schemesCurvesDef_52 (r (s'.schemesCurvesDef_652 j))) ≫
            (eqToIso (congrArg s.IsAbsEqPred4 (hμ j hj1).symm)).hom)).comap
              (e (s'.schemesCurvesDef_652 j) (hle j hj1)).hom
        = (((s.center (s.schemesCurvesDef_652 (μ j))).comap
            (eqToIso (congrArg s.IsAbsEqPred4 (hμ j hj1).symm)).hom).comap
              (pullback.snd φ (s.schemesCurvesDef_52 (r (s'.schemesCurvesDef_652 j))))).comap
                (e (s'.schemesCurvesDef_652 j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    exact (((h7 (s'.schemesCurvesDef_652 j) haj).trans hD).trans hC).trans (val_fld_1674.trans val_fld_2760).symm

end SchemesCurvesNs144

namespace SchemesCurvesNs566

theorem schemes_curves_prop_of_scheme_lem_570 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : SchemesCurvesNs174 X'}
    {s : SchemesCurvesNs174 X} (h : SchemesCurvesNs566 φ s' s) :
    SchemesCurvesNs144 φ s' s := by
  unfold SchemesCurvesNs566 at h
  obtain ⟨r, e, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := h
  unfold SchemesCurvesNs144
  refine ⟨r, e, h1, h2, h3, ?_, h5, core_arithmetic_eq_lem_23628, h7⟩
  intro i hi hno hex
  exact hno ((h4 i hi).mp hex)

end SchemesCurvesNs566

end SchemesCurvesNs936
