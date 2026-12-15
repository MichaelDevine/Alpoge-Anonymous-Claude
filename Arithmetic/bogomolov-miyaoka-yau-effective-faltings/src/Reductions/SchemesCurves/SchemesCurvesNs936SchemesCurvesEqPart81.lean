import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace SchemesCurvesNs936

namespace SchemesCurvesNs174

variable {X : Scheme.{u}}

theorem schemes_curves_eq_of_scheme_lem_982 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i : ℕ} (h : i ≤ i) :
    s.schemeDef_2 φ h = 𝟙 (pullback φ (s.schemesCurvesDef_52 i)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.schemes_curves_eq_of_scheme_lem_6, Category.id_comp]
  · rw [s.schemes_curves_eq_of_scheme_lem_4, s.schemes_curves_eq_lem_3418, Category.comp_id, Category.id_comp]

theorem schemes_curves_eq_of_scheme_lem_260 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i j l : ℕ}
    (hij : i ≤ j) (hjl : j ≤ l) :
    s.schemeDef_2 φ hjl ≫ s.schemeDef_2 φ hij = s.schemeDef_2 φ (hij.trans hjl) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, s.schemes_curves_eq_of_scheme_lem_6, s.schemes_curves_eq_of_scheme_lem_6, s.schemes_curves_eq_of_scheme_lem_6]
  · rw [Category.assoc, s.schemes_curves_eq_of_scheme_lem_4, ← Category.assoc, s.schemes_curves_eq_of_scheme_lem_4, Category.assoc,
      s.schemes_curves_eq_lem_2442, s.schemes_curves_eq_of_scheme_lem_4]

private theorem schemes_curves_le_of_scheme_lem_42 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) (n : ℕ) :
    ∀ (k : ℕ) (h : n ≤ n + k),
      (∀ m, n ≤ m → m < n + k → IsIso (s.schemeDef_2 φ (Nat.le_succ m))) →
      IsIso (s.schemeDef_2 φ h) := by
  intro k
  induction k with
  | zero =>
      intro h _
      have coreArithmeticDef_2274 : s.schemeDef_2 φ h = 𝟙 (pullback φ (s.schemesCurvesDef_52 n)) := s.schemes_curves_eq_of_scheme_lem_982 φ h
      rw [coreArithmeticDef_2274]
      infer_instance
  | succ k ih =>
      intro h core_arithmetic_exists_lem_630
      have h1 : IsIso (s.schemeDef_2 φ (Nat.le_add_right n k)) :=
        ih (Nat.le_add_right n k) (fun m hm artin_galois_eq_lem_782 => core_arithmetic_exists_lem_630 m hm (by omega))
      have h2 : IsIso (s.schemeDef_2 φ (Nat.le_succ (n + k))) :=
        core_arithmetic_exists_lem_630 (n + k) (Nat.le_add_right n k) (by omega)
      have key : IsIso (s.schemeDef_2 φ (Nat.le_succ (n + k)) ≫
          s.schemeDef_2 φ (Nat.le_add_right n k)) := inferInstance
      rw [s.schemes_curves_eq_of_scheme_lem_260 φ (Nat.le_add_right n k) (Nat.le_succ (n + k))] at key
      exact key

theorem schemes_curves_prop_of_scheme_lem_82 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {n n' : ℕ}
    (h : n ≤ n') (core_arithmetic_exists_lem_630 : ∀ m, n ≤ m → m < n' → IsIso (s.schemeDef_2 φ (Nat.le_succ m))) :
    IsIso (s.schemeDef_2 φ h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact schemes_curves_le_of_scheme_lem_42 s φ n k h core_arithmetic_exists_lem_630

end SchemesCurvesNs174

private theorem schemes_curves_eq_of_ideal_supp_lem_44 {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : ∀ x : X, x ∉ I.support) : I = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  ext x
  simp [h x]

private theorem schemes_curves_prop_of_scheme_lem_108 {P Z A A' : Scheme.{u}} (f : A' ⟶ A) (h : Z ⟶ A)
    (ε : P ≅ pullback f h) {a : P ⟶ Z} {b : P ⟶ A'}
    (ha : ε.hom ≫ pullback.snd f h = a) (hb : ε.hom ≫ pullback.fst f h = b) :
    IsPullback a b h f := by
  refine (IsPullback.of_iso_pullback ⟨?_⟩ ε hb ha).flip
  rw [← ha, ← hb, Category.assoc, Category.assoc, pullback.condition]

theorem SchemesCurvesNs566.schemes_curves_exists_of_scheme_lem_10 {A A' : Scheme.{u}} (f : A' ⟶ A)
    [AlgebraicGeometry.Flat f] {t' : SchemesCurvesNs174 A'} {t : SchemesCurvesNs174 A}
    (hpb : SchemesCurvesNs566 f t' t) :
    ∃ (σ : ℕ → ℕ) (g : ∀ j, j ≤ t'.length → (t'.IsAbsEqPred4 j ⟶ t.IsAbsEqPred4 (σ j))),
      (∀ j, j < t'.length → σ j < t.length) ∧
      (∀ j, j < t'.length → σ j < σ (j + 1)) ∧
      σ t'.length = t.length ∧
      (∀ (j : ℕ) (hj : j ≤ t'.length),
        IsPullback (g j hj) (t'.schemesCurvesDef_52 j) (t.schemesCurvesDef_52 (σ j)) f) ∧
      (∀ (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i ≤ σ j),
        (∀ m, i ≤ m → m < σ j → ∀ j', j' < t'.length → σ j' ≠ m) →
        IsPullback (g j hj ≫ t.ideal_prime_eq_zero_lem hi) (t'.schemesCurvesDef_52 j) (t.schemesCurvesDef_52 i) f) ∧
      (∀ (j : ℕ) (hj : j < t'.length) (hσ : σ j + 1 ≤ σ (j + 1)),
        IsPullback (g (j + 1) (Nat.succ_le_of_lt hj) ≫ t.ideal_prime_eq_zero_lem hσ) (t'.schemesCurvesDef_78 j)
          (t.schemesCurvesDef_78 (σ j)) (g j (Nat.le_of_lt hj))) ∧
      (∀ (j : ℕ) (hj : j < t'.length),
        t'.center j = (t.center (σ j)).comap (g j (Nat.le_of_lt hj))) ∧
      (∀ i, i < t.length → (∀ j, j < t'.length → σ j ≠ i) →
        ∀ (P : Scheme.{u}) (q : P ⟶ t.IsAbsEqPred4 i) (p : P ⟶ A'),
          IsPullback q p (t.schemesCurvesDef_52 i) f → (t.center i).comap q = ⊤) := by
  obtain ⟨r, e, h_step_hyp_37146, h_step_hyp_6054, h_lt_hyp_1348, hsupp, hfst, val_fld_2040, prop_fld_860⟩ := hpb
  have hmono : ∀ i j : ℕ, j ≤ t'.length → i ≤ j → r i ≤ r j := by
    intro i j hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (h_step_hyp_6054 i j hj hlt).le
  have h_card_le_hyp_374 : ∀ j : ℕ, j ≤ t'.length → r j ≤ t.length := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_of_eq h_lt_hyp_1348
    · exact (h_step_hyp_37146 j hlt).le
  have htop : ∀ m : ℕ, m < t.length → (∀ j', j' < t'.length → r j' ≠ m) →
      (t.center m).comap (pullback.snd f (t.schemesCurvesDef_52 m)) = ⊤ := by
    intro m hm h_ne_hyp_274
    refine schemes_curves_eq_of_ideal_supp_lem_44 _ ?_
    intro x hx
    obtain ⟨j', hj', h_step_hyp_44552⟩ := (hsupp m hm).mp ⟨x, hx⟩
    exact h_ne_hyp_274 j' hj' h_step_hyp_44552
  have hiso : ∀ m : ℕ, m < t.length → (∀ j', j' < t'.length → r j' ≠ m) →
      IsIso (t.schemeDef_2 f (Nat.le_succ m)) := by
    intro m hm h_ne_hyp_274
    have hb := (t.schemeDef_66 f).schemes_curves_prop_lem_1402 m hm
    rw [SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_252, SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_528,
      htop m hm h_ne_hyp_274] at hb
    exact hb.schemes_curves_prop_of_ideal_scheme_lem_276
  have hD : ∀ (j : ℕ) (hj : j ≤ t'.length),
      IsPullback ((e j hj).hom ≫ pullback.snd f (t.schemesCurvesDef_52 (r j))) (t'.schemesCurvesDef_52 j)
        (t.schemesCurvesDef_52 (r j)) f := fun j hj =>
    schemes_curves_prop_of_scheme_lem_108 f (t.schemesCurvesDef_52 (r j)) (e j hj) rfl (hfst j hj)
  have hE : ∀ (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i ≤ r j),
      (∀ m, i ≤ m → m < r j → ∀ j', j' < t'.length → r j' ≠ m) →
      IsPullback (((e j hj).hom ≫ pullback.snd f (t.schemesCurvesDef_52 (r j))) ≫ t.ideal_prime_eq_zero_lem hi)
        (t'.schemesCurvesDef_52 j) (t.schemesCurvesDef_52 i) f := by
    intro j hj i hi h_ne_hyp_274
    have h_step_hyp_48018 : IsIso (t.schemeDef_2 f hi) := by
      refine SchemesCurvesNs174.schemes_curves_prop_of_scheme_lem_82 t f hi ?_
      intro m core_arithmetic_eq_of_has_deriv_lem h_step_hyp_53782
      exact hiso m (lt_of_lt_of_le h_step_hyp_53782 (h_card_le_hyp_374 j hj)) (fun j' hj' => h_ne_hyp_274 m core_arithmetic_eq_of_has_deriv_lem h_step_hyp_53782 j' hj')
    refine schemes_curves_prop_of_scheme_lem_108 f (t.schemesCurvesDef_52 i) ((e j hj) ≪≫ asIso (t.schemeDef_2 f hi)) ?_ ?_
    · show ((e j hj).hom ≫ t.schemeDef_2 f hi) ≫ pullback.snd f (t.schemesCurvesDef_52 i) = _
      rw [Category.assoc, t.schemes_curves_eq_of_scheme_lem_4, ← Category.assoc]
    · show ((e j hj).hom ≫ t.schemeDef_2 f hi) ≫ pullback.fst f (t.schemesCurvesDef_52 i) = _
      rw [Category.assoc, t.schemes_curves_eq_of_scheme_lem_6]
      exact hfst j hj
  have hF : ∀ (j : ℕ) (hj : j < t'.length) (h_le_hyp_1992 : r j + 1 ≤ r (j + 1)),
      IsPullback
        (((e (j + 1) (Nat.succ_le_of_lt hj)).hom ≫ pullback.snd f (t.schemesCurvesDef_52 (r (j + 1))))
          ≫ t.ideal_prime_eq_zero_lem h_le_hyp_1992)
        (t'.schemesCurvesDef_78 j) (t.schemesCurvesDef_78 (r j))
        ((e j (Nat.le_of_lt hj)).hom ≫ pullback.snd f (t.schemesCurvesDef_52 (r j))) := by
    intro j hj h_le_hyp_1992
    have h_ne_hyp_274 : ∀ m, r j + 1 ≤ m → m < r (j + 1) → ∀ j', j' < t'.length → r j' ≠ m := by
      intro m hm1 matrix_linear_eq_zero_lem_508 j' hj' h_step_hyp_44552
      rcases Nat.lt_or_ge j j' with hlt | hle
      · have h1 := hmono (j + 1) j' (le_of_lt hj') (Nat.succ_le_of_lt hlt)
        omega
      · have h1 := hmono j' j (le_of_lt hj) hle
        omega
    have s0 := hE (j + 1) (Nat.succ_le_of_lt hj) (r j + 1) h_le_hyp_1992 h_ne_hyp_274
    rw [t'.schemes_curves_eq_lem_3602 j, t.schemes_curves_eq_lem_3602 (r j)] at s0
    have h_step_hyp_8128 : t.ideal_prime_eq_zero_lem h_le_hyp_1992 ≫ t.schemesCurvesDef_78 (r j) = t.ideal_prime_eq_zero_lem ((Nat.le_succ (r j)).trans h_le_hyp_1992) :=
      t.schemes_curves_eq_lem_2442 (Nat.le_succ (r j)) h_le_hyp_1992
    have hp : (((e (j + 1) (Nat.succ_le_of_lt hj)).hom ≫
          pullback.snd f (t.schemesCurvesDef_52 (r (j + 1)))) ≫ t.ideal_prime_eq_zero_lem h_le_hyp_1992) ≫ t.schemesCurvesDef_78 (r j)
        = t'.schemesCurvesDef_78 j ≫ ((e j (Nat.le_of_lt hj)).hom ≫
          pullback.snd f (t.schemesCurvesDef_52 (r j))) := by
      simp only [Category.assoc]
      rw [h_step_hyp_8128, ← Category.assoc (t'.schemesCurvesDef_78 j),
        val_fld_2040 j hj ((Nat.le_succ (r j)).trans h_le_hyp_1992), Category.assoc, t.schemes_curves_eq_of_scheme_lem_4]
    exact IsPullback.of_bot s0 hp (hD j (Nat.le_of_lt hj))
  have hH : ∀ i, i < t.length → (∀ j, j < t'.length → r j ≠ i) →
      ∀ (P : Scheme.{u}) (q : P ⟶ t.IsAbsEqPred4 i) (p : P ⟶ A'),
        IsPullback q p (t.schemesCurvesDef_52 i) f → (t.center i).comap q = ⊤ := by
    intro i hi h_ne_hyp_274 P q p hsq
    have hw : p ≫ f = q ≫ t.schemesCurvesDef_52 i := hsq.w.symm
    let u : P ⟶ pullback f (t.schemesCurvesDef_52 i) := pullback.lift p q hw
    have hu2 : u ≫ pullback.snd f (t.schemesCurvesDef_52 i) = q := pullback.lift_snd _ _ _
    have hcomp : (t.center i).comap q
        = ((t.center i).comap (pullback.snd f (t.schemesCurvesDef_52 i))).comap u := by
      rw [← hu2]
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hcomp, htop i hi h_ne_hyp_274]
    exact Scheme.IdealSheafData.comap_top u
  exact ⟨r, fun j hj => (e j hj).hom ≫ pullback.snd f (t.schemesCurvesDef_52 (r j)),
    h_step_hyp_37146, fun j hj => h_step_hyp_6054 j (j + 1) hj (Nat.lt_succ_self j), h_lt_hyp_1348, hD, hE, hF, prop_fld_860, hH⟩

end SchemesCurvesNs936
