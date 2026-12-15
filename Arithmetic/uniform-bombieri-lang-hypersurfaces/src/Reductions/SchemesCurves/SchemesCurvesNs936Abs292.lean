import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs560

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]

instance h_step_hyp_39542 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) :
    AlgebraicGeometry.IsClosedImmersion (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv) :=
  inferInstance

def absDef_292 (T : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (s : ℕ) :
    ∀ (i : ℕ), s < i → (T.schemeDef_120 s ⟶ T.schemeDef_40 i)
  | 0, h => absurd h (Nat.not_lt_zero s)
  | (i + 1), h =>
      if hs : s = i then
        eqToHom (congrArg T.schemeDef_120 hs) ≫
          (coprod.inr : T.schemeDef_120 i ⟶ T.schemeDef_40 i ⨿ T.schemeDef_120 i)
      else
        absDef_292 T s i (by omega) ≫
          (coprod.inl : T.schemeDef_40 i ⟶ T.schemeDef_40 i ⨿ T.schemeDef_120 i)

variable (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492)

def schemesCurvesDef_328 {a b : ℕ} (h : a ≤ b) : S.schemeDef_268 b ⟶ S.schemeDef_268 a :=
  Nat.leRec (motive := fun n _ => S.schemeDef_268 n ⟶ S.schemeDef_268 a)
    (𝟙 (S.schemeDef_268 a)) (fun n _ f => S.schemesCurvesDef_570 n ≫ f) h

@[simp] theorem schemes_curves_eq_lem_3252 (a : ℕ) :
    S.schemesCurvesDef_328 (le_refl a) = 𝟙 (S.schemeDef_268 a) := by
  exact Nat.leRec_self ..

private theorem schemes_curves_eq_lem_2632 (T : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.schemesCurvesDef_328 h' = T.schemesCurvesDef_570 b ≫ T.schemesCurvesDef_328 h := by
  exact Nat.leRec_succ ..

theorem schemes_curves_eq_lem_3924 {a b : ℕ} (h : a ≤ b) :
    S.schemesCurvesDef_328 h ≫ S.IsSchemesCurvesLePred14 a = S.IsSchemesCurvesLePred14 b ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem h := by
  induction b, h using Nat.le_induction with
  | base =>
      have e1 : S.schemesCurvesDef_328 (Nat.le_refl a) = 𝟙 (S.schemeDef_268 a) := by
        simp [SchemesCurvesNs560.schemesCurvesDef_328, Nat.leRec_self]
      have e2 : S.schemesCurvesDef_470.ideal_prime_eq_zero_lem (Nat.le_refl a) = 𝟙 (S.schemesCurvesDef_470.IsAbsEqPred4 a) := by
        simp [SchemesCurvesNs174.schemes_curves_eq_lem_2892]
      simp only [e1, e2, Category.id_comp, Category.comp_id]
  | succ b hb ih =>
      have e1 : S.schemesCurvesDef_328 (Nat.le_succ_of_le hb) = S.schemesCurvesDef_570 b ≫ S.schemesCurvesDef_328 hb :=
        schemes_curves_eq_lem_2632 S hb
      have e2 : S.schemesCurvesDef_470.ideal_prime_eq_zero_lem (Nat.le_succ_of_le hb)
          = S.schemesCurvesDef_470.schemesCurvesDef_78 b ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem hb := by
        rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434]
        exact (SchemesCurvesNs174.schemes_curves_eq_lem_2442 S.schemesCurvesDef_470 hb (Nat.le_succ b)).symm
      have matrix_linear_eq_lem_9940 : S.schemesCurvesDef_570 b ≫ S.IsSchemesCurvesLePred14 b
          = S.IsSchemesCurvesLePred14 (b + 1) ≫ S.schemesCurvesDef_470.schemesCurvesDef_78 b := S.schemes_curves_eq_lem_3074 b
      rw [e1, e2, Category.assoc, ih, ← Category.assoc, matrix_linear_eq_lem_9940]
      simp only [Category.assoc]

theorem schemes_curves_eq_lem_112 {a b : ℕ} (h : a ≤ b) :
    S.schemesCurvesDef_328 (h.trans (Nat.le_succ b)) = S.schemesCurvesDef_570 b ≫ S.schemesCurvesDef_328 h := by
  simp [schemesCurvesDef_328, Nat.leRec_succ, h]

theorem schemes_curves_eq_lem_3050 {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.schemesCurvesDef_328 hbc ≫ S.schemesCurvesDef_328 hab = S.schemesCurvesDef_328 (hab.trans hbc) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      exact (congrArg
        (fun f : S.schemeDef_268 b ⟶ S.schemeDef_268 b => f ≫ S.schemesCurvesDef_328 hab)
        (S.schemes_curves_eq_lem_3252 b)).trans (Category.id_comp _)
  | succ n core_arithmetic_prop_lem_3428 ih =>
      rw [schemes_curves_eq_lem_2632 S core_arithmetic_prop_lem_3428, schemes_curves_eq_lem_2632 S (hab.trans core_arithmetic_prop_lem_3428),
        Category.assoc, ih]

private theorem schemes_curves_eq_of_scheme_lem_470 {A B : Scheme.{u}} (hB : IsInitial B) :
    ∃ u : A ≅ A ⨿ B, u.hom = (coprod.inl : A ⟶ A ⨿ B) := by
  refine ⟨⟨(coprod.inl : A ⟶ A ⨿ B), coprod.desc (𝟙 A) (hB.to A),
    coprod.inl_desc (𝟙 A) (hB.to A), ?_⟩, rfl⟩
  refine coprod.hom_ext ?_ (hB.hom_ext _ _)
  calc (coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (hB.to A) ≫ (coprod.inl : A ⟶ A ⨿ B)
      = ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (hB.to A)) ≫
          (coprod.inl : A ⟶ A ⨿ B) := (Category.assoc _ _ _).symm
    _ = 𝟙 A ≫ (coprod.inl : A ⟶ A ⨿ B) :=
        congrArg (fun t => t ≫ (coprod.inl : A ⟶ A ⨿ B)) (coprod.inl_desc (𝟙 A) (hB.to A))
    _ = (coprod.inl : A ⟶ A ⨿ B) := Category.id_comp _
    _ = (coprod.inl : A ⟶ A ⨿ B) ≫ 𝟙 (A ⨿ B) := (Category.comp_id _).symm

private theorem schemes_curves_eq_of_scheme_lem_1150 {A B Z : Scheme.{u}} (hB : IsInitial B)
    (w : A ⨿ B ≅ Z) :
    ∃ e : A ≅ Z, e.hom = (coprod.inl : A ⟶ A ⨿ B) ≫ w.hom := by
  obtain ⟨u, hu⟩ := schemes_curves_eq_of_scheme_lem_470 (A := A) (B := B) hB
  refine ⟨u ≪≫ w, ?_⟩
  show u.hom ≫ w.hom = (coprod.inl : A ⟶ A ⨿ B) ≫ w.hom
  exact congrArg (fun t => t ≫ w.hom) hu

private theorem schemes_curves_eq_of_scheme_lem_1136 {A B C D E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ E) (i : D ≅ E) :
    (f ≫ g ≫ (h ≫ i.inv)) ≫ i.hom = (f ≫ g) ≫ h := by
  calc (f ≫ g ≫ (h ≫ i.inv)) ≫ i.hom
      = f ≫ ((g ≫ (h ≫ i.inv)) ≫ i.hom) := Category.assoc _ _ _
    _ = f ≫ (g ≫ ((h ≫ i.inv) ≫ i.hom)) :=
        congrArg (fun t => f ≫ t) (Category.assoc _ _ _)
    _ = f ≫ (g ≫ (h ≫ (i.inv ≫ i.hom))) :=
        congrArg (fun t => f ≫ g ≫ t) (Category.assoc _ _ _)
    _ = f ≫ (g ≫ (h ≫ 𝟙 E)) :=
        congrArg (fun t : E ⟶ E => f ≫ g ≫ h ≫ t) i.inv_hom_id
    _ = f ≫ (g ≫ h) := congrArg (fun t : C ⟶ E => f ≫ g ≫ t) (Category.comp_id h)
    _ = (f ≫ g) ≫ h := (Category.assoc _ _ _).symm

theorem schemes_curves_eq_lem_2664 :
    ∃ e : S.schemeDef_268 0 ≅ Y, e.hom ≫ S.emb = S.IsSchemesCurvesLePred14 0 ≫ S.schemesCurvesDef_470.isoZero.hom := by
  obtain ⟨e, he⟩ := schemes_curves_eq_of_scheme_lem_1150 (A := S.schemeDef_268 0)
    (B := S.schemeDef_40 0) (Z := Y) initialIsInitial S.schemesCurvesDef_610
  refine ⟨e, ?_⟩
  calc e.hom ≫ S.emb
      = ((coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0) ≫ S.schemesCurvesDef_610.hom) ≫ S.emb :=
        congrArg (fun t => t ≫ S.emb) he
    _ = ((coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0) ≫ S.schemesCurvesDef_610.hom ≫
          (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv)) ≫ S.schemesCurvesDef_470.isoZero.hom :=
        (schemes_curves_eq_of_scheme_lem_1136 (coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0)
          S.schemesCurvesDef_610.hom S.emb S.schemesCurvesDef_470.isoZero).symm
    _ = S.IsSchemesCurvesLePred14 0 ≫ S.schemesCurvesDef_470.isoZero.hom :=
        congrArg (fun t => t ≫ S.schemesCurvesDef_470.isoZero.hom) S.schemes_curves_eq_lem_3482

def schemesCurvesDef_742 : S.schemeDef_268 0 ≅ Y := S.schemes_curves_eq_lem_2664.choose

theorem schemes_curves_eq_lem_1102 :
    S.schemesCurvesDef_742.hom ≫ S.emb = S.IsSchemesCurvesLePred14 0 ≫ S.schemesCurvesDef_470.isoZero.hom :=
  S.schemes_curves_eq_lem_2664.choose_spec

theorem schemes_curves_eq_lem_666 :
    S.schemesCurvesDef_742.inv ≫ S.IsSchemesCurvesLePred14 0 = S.emb ≫ S.schemesCurvesDef_470.isoZero.inv := by
  have h : S.schemesCurvesDef_742.hom ≫ S.emb = S.IsSchemesCurvesLePred14 0 ≫ S.schemesCurvesDef_470.isoZero.hom :=
    S.schemes_curves_eq_lem_1102
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem schemes_curves_eq_lem_1184 :
    S.schemesCurvesDef_610.inv =
      S.schemesCurvesDef_742.inv ≫ (coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0) := by
  have h2 : S.schemesCurvesDef_742.hom ≫ (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv) = S.IsSchemesCurvesLePred14 0 := by
    rw [← Category.assoc, S.schemes_curves_eq_lem_1102, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h3 : (coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0) ≫ S.schemesCurvesDef_610.hom =
      S.schemesCurvesDef_742.hom := by
    refine (cancel_mono (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv)).mp ?_
    rw [Category.assoc, S.schemes_curves_eq_lem_3482, h2]
  refine (cancel_mono S.schemesCurvesDef_610.hom).mp ?_
  rw [Iso.inv_hom_id, Category.assoc, h3, Iso.inv_hom_id]

theorem schemes_curves_eq_lem_1812 :
    (coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0) ≫ S.schemesCurvesDef_610.hom =
      S.schemesCurvesDef_742.hom := by
  have h : S.schemesCurvesDef_742.hom ≫ S.schemesCurvesDef_610.inv =
      (coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0) := by
    rw [S.schemes_curves_eq_lem_1184, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

def schemesCurvesDef_552 (i : ℕ) : S.schemeDef_268 i ⟶ Y :=
  S.schemesCurvesDef_328 (Nat.zero_le i) ≫ S.schemesCurvesDef_742.hom

theorem schemes_curves_eq_lem_1346 (i : ℕ) :
    S.schemesCurvesDef_552 i ≫ S.emb = S.IsSchemesCurvesLePred14 i ≫ S.schemesCurvesDef_470.schemesCurvesDef_52 i := by
  have h1 : S.schemesCurvesDef_552 i = S.schemesCurvesDef_328 (Nat.zero_le i) ≫ S.schemesCurvesDef_742.hom := rfl
  have h2 : S.schemesCurvesDef_470.schemesCurvesDef_52 i
      = S.schemesCurvesDef_470.ideal_prime_eq_zero_lem (Nat.zero_le i) ≫ S.schemesCurvesDef_470.isoZero.hom :=
    SchemesCurvesNs174.schemes_curves_eq_lem_2214 S.schemesCurvesDef_470 i
  rw [h1, Category.assoc, S.schemes_curves_eq_lem_1102, ← Category.assoc,
    S.schemes_curves_eq_lem_3924 (Nat.zero_le i), Category.assoc, h2]

theorem schemes_curves_eq_lem_434 : S.schemesCurvesDef_552 0 = S.schemesCurvesDef_742.hom := by
  have h : S.schemesCurvesDef_328 (Nat.zero_le 0) = 𝟙 (S.schemeDef_268 0) := S.schemes_curves_eq_lem_3252 0
  show S.schemesCurvesDef_328 (Nat.zero_le 0) ≫ S.schemesCurvesDef_742.hom = S.schemesCurvesDef_742.hom
  rw [h, Category.id_comp]

theorem schemes_curves_eq_lem_976 (i : ℕ) :
    S.schemesCurvesDef_552 (i + 1) = S.schemesCurvesDef_570 i ≫ S.schemesCurvesDef_552 i := by
  have h : S.schemesCurvesDef_328 (Nat.zero_le (i + 1)) = S.schemesCurvesDef_570 i ≫ S.schemesCurvesDef_328 (Nat.zero_le i) :=
    schemes_curves_eq_lem_2632 S (Nat.zero_le i)
  show S.schemesCurvesDef_328 (Nat.zero_le (i + 1)) ≫ S.schemesCurvesDef_742.hom
      = S.schemesCurvesDef_570 i ≫ (S.schemesCurvesDef_328 (Nat.zero_le i) ≫ S.schemesCurvesDef_742.hom)
  rw [h, Category.assoc]

theorem schemes_curves_eq_lem_1944 {a b : ℕ} (h : a ≤ b) :
    S.schemesCurvesDef_328 h ≫ S.schemesCurvesDef_552 a = S.schemesCurvesDef_552 b := by
  calc S.schemesCurvesDef_328 h ≫ S.schemesCurvesDef_552 a
      = (S.schemesCurvesDef_328 h ≫ S.schemesCurvesDef_328 (Nat.zero_le a)) ≫ S.schemesCurvesDef_742.hom :=
        (Category.assoc _ _ _).symm
    _ = S.schemesCurvesDef_328 (Nat.zero_le b) ≫ S.schemesCurvesDef_742.hom :=
        congrArg (fun t : S.schemeDef_268 b ⟶ S.schemeDef_268 0 => t ≫ S.schemesCurvesDef_742.hom)
          (S.schemes_curves_eq_lem_3050 (Nat.zero_le a) h)
    _ = S.schemesCurvesDef_552 b := rfl

def schemesCurvesDef_690 (i : ℕ) : S.schemeDef_40 i ⟶ S.schemeDef_40 (i + 1) :=
  (coprod.inl : S.schemeDef_40 i ⟶ S.schemeDef_40 i ⨿ S.schemeDef_120 i)

theorem schemes_curves_eq_lem_2666 (i : ℕ) :
    S.schemesCurvesDef_690 i = (coprod.inl : S.schemeDef_40 i ⟶ S.schemeDef_40 i ⨿ S.schemeDef_120 i) :=
  rfl

theorem schemes_curves_eq_lem_632 (i : ℕ) :
    S.schemesCurvesDef_690 i ≫ (coprod.inr : S.schemeDef_40 (i + 1) ⟶ S.schemeDef_206 (i + 1)) ≫
        S.schemesCurvesDef_22 i =
      (coprod.inr : S.schemeDef_40 i ⟶ S.schemeDef_206 i) :=
  S.schemes_curves_eq_lem_1202 i

theorem schemes_curves_eq_of_scheme_lem_1080 (i : ℕ) {T : Scheme.{u}}
    (g : S.schemeDef_206 i ⟶ T) :
    S.schemesCurvesDef_690 i ≫ (coprod.inr : S.schemeDef_40 (i + 1) ⟶ S.schemeDef_206 (i + 1)) ≫
        S.schemesCurvesDef_22 i ≫ g =
      (coprod.inr : S.schemeDef_40 i ⟶ S.schemeDef_206 i) ≫ g := by
  have h : S.schemesCurvesDef_690 i ≫ (coprod.inr : S.schemeDef_40 (i + 1) ⟶ S.schemeDef_206 (i + 1)) ≫
      S.schemesCurvesDef_22 i = (coprod.inr : S.schemeDef_40 i ⟶ S.schemeDef_206 i) :=
    S.schemes_curves_eq_lem_632 i
  calc S.schemesCurvesDef_690 i ≫ (coprod.inr : S.schemeDef_40 (i + 1) ⟶ S.schemeDef_206 (i + 1)) ≫
        S.schemesCurvesDef_22 i ≫ g
      = (S.schemesCurvesDef_690 i ≫ (coprod.inr : S.schemeDef_40 (i + 1) ⟶ S.schemeDef_206 (i + 1)) ≫
          S.schemesCurvesDef_22 i) ≫ g := by simp only [Category.assoc]
    _ = (coprod.inr : S.schemeDef_40 i ⟶ S.schemeDef_206 i) ≫ g := by rw [h]

def schemesCurvesDef_388 (i : ℕ) : S.schemeDef_120 i ⟶ S.schemeDef_40 (i + 1) :=
  (coprod.inr : S.schemeDef_120 i ⟶ S.schemeDef_40 i ⨿ S.schemeDef_120 i)

theorem schemes_curves_eq_lem_2182 (i : ℕ) :
    S.schemesCurvesDef_388 i = (coprod.inr : S.schemeDef_120 i ⟶ S.schemeDef_40 i ⨿ S.schemeDef_120 i) :=
  rfl

theorem schemes_curves_eq_lem_1746 (i : ℕ) :
    S.schemesCurvesDef_388 i ≫ (coprod.inr : S.schemeDef_40 (i + 1) ⟶ S.schemeDef_206 (i + 1)) ≫
        S.schemesCurvesDef_22 i =
      S.schemesCurvesDef_642 i ≫ (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i) :=
  S.schemes_curves_eq_lem_1462 i

theorem schemes_curves_eq_of_scheme_lem_52 (i : ℕ) {T : Scheme.{u}}
    (g : S.schemeDef_206 i ⟶ T) :
    S.schemesCurvesDef_388 i ≫ (coprod.inr : S.schemeDef_40 (i + 1) ⟶ S.schemeDef_206 (i + 1)) ≫
        S.schemesCurvesDef_22 i ≫ g =
      S.schemesCurvesDef_642 i ≫ (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i) ≫ g := by
  have h : S.schemesCurvesDef_388 i ≫ (coprod.inr : S.schemeDef_40 (i + 1) ⟶ S.schemeDef_206 (i + 1)) ≫
      S.schemesCurvesDef_22 i = S.schemesCurvesDef_642 i ≫ (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i) :=
    S.schemes_curves_eq_lem_1746 i
  calc S.schemesCurvesDef_388 i ≫ (coprod.inr : S.schemeDef_40 (i + 1) ⟶ S.schemeDef_206 (i + 1)) ≫
        S.schemesCurvesDef_22 i ≫ g
      = (S.schemesCurvesDef_388 i ≫ (coprod.inr : S.schemeDef_40 (i + 1) ⟶ S.schemeDef_206 (i + 1)) ≫
          S.schemesCurvesDef_22 i) ≫ g := by simp only [Category.assoc]
    _ = (S.schemesCurvesDef_642 i ≫ (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)) ≫ g := by rw [h]
    _ = S.schemesCurvesDef_642 i ≫ (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i) ≫ g :=
        Category.assoc _ _ _

theorem schemes_curves_eq_of_scheme_lem_1040 (i : ℕ) {T : Scheme.{u}}
    {f g : S.schemeDef_40 (i + 1) ⟶ T}
    (hl : S.schemesCurvesDef_690 i ≫ f = S.schemesCurvesDef_690 i ≫ g)
    (hr : S.schemesCurvesDef_388 i ≫ f = S.schemesCurvesDef_388 i ≫ g) : f = g := by
  refine coprod.hom_ext ?_ ?_
  · exact hl
  · exact hr

theorem schemes_curves_eq_lem_3384 (s i : ℕ) (h : s < i) :
    S.absDef_292 s (i + 1) (Nat.lt_succ_of_lt h) = S.absDef_292 s i h ≫ S.schemesCurvesDef_690 i := by
  have coeff_ne_zero_of_val_lem : ¬ (s = i) := by omega
  exact dif_neg coeff_ne_zero_of_val_lem

theorem schemes_curves_eq_lem_3390 (i : ℕ) :
    S.absDef_292 i (i + 1) (Nat.lt_succ_self i) = S.schemesCurvesDef_388 i := by
  rw [absDef_292]
  simp [schemes_curves_eq_lem_2182]

private theorem scheme_lt_lem (W : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) :
    ∀ (i : ℕ) (Z : Scheme.{u}) (f g : W.schemeDef_40 i ⟶ Z),
      (∀ s (hs : s < i), W.absDef_292 s i hs ≫ f = W.absDef_292 s i hs ≫ g) → f = g := by
  intro i
  induction i with
  | zero =>
      intro Z f g _
      have hI : IsInitial (W.schemeDef_40 0) := initialIsInitial
      exact hI.hom_ext f g
  | succ i ih =>
      intro Z f g hf
      refine W.schemes_curves_eq_of_scheme_lem_1040 i ?_ ?_
      · refine ih Z (W.schemesCurvesDef_690 i ≫ f) (W.schemesCurvesDef_690 i ≫ g) ?_
        intro s hs
        have h := hf s (Nat.lt_succ_of_lt hs)
        rw [W.schemes_curves_eq_lem_3384 s i hs] at h
        simp only [Category.assoc] at h
        exact h
      · have h := hf i (Nat.lt_succ_self i)
        rw [W.schemes_curves_eq_lem_3390 i] at h
        exact h

theorem schemes_curves_eq_of_scheme_lem_386 (i : ℕ) {T : Scheme.{u}} {f g : S.schemeDef_40 i ⟶ T}
    (hf : ∀ s (hs : s < i), S.absDef_292 s i hs ≫ f = S.absDef_292 s i hs ≫ g) : f = g :=
  scheme_lt_lem S i T f g hf

theorem schemes_curves_eq_lem_2948 (i : ℕ) :
    (coprod.inl : S.schemeDef_268 (i + 1) ⟶ S.schemeDef_206 (i + 1)) ≫ S.schemesCurvesDef_22 i =
      S.schemesCurvesDef_570 i ≫ (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i) :=
  S.schemes_curves_eq_lem_1814 i

theorem schemes_curves_eq_of_scheme_lem_994 (i : ℕ) {T : Scheme.{u}} (g : S.schemeDef_206 i ⟶ T) :
    (coprod.inl : S.schemeDef_268 (i + 1) ⟶ S.schemeDef_206 (i + 1)) ≫ S.schemesCurvesDef_22 i ≫ g =
      S.schemesCurvesDef_570 i ≫ (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i) ≫ g := by
  rw [← Category.assoc, S.schemes_curves_eq_lem_1814 i, Category.assoc]

def schemesCurvesDef_64 {a b : ℕ} (h : a ≤ b) : S.schemeDef_206 b ⟶ S.schemeDef_206 a :=
  Nat.leRec (motive := fun n _ => S.schemeDef_206 n ⟶ S.schemeDef_206 a)
    (𝟙 (S.schemeDef_206 a)) (fun n _ f => S.schemesCurvesDef_22 n ≫ f) h

@[simp] theorem schemes_curves_eq_lem_2866 (a : ℕ) :
    S.schemesCurvesDef_64 (le_refl a) = 𝟙 (S.schemeDef_206 a) := by
  exact Nat.leRec_self ..

theorem schemes_curves_eq_lem_3276 {a b : ℕ} (h : a ≤ b) :
    S.schemesCurvesDef_64 (h.trans (Nat.le_succ b)) = S.schemesCurvesDef_22 b ≫ S.schemesCurvesDef_64 h := by
  simp [schemesCurvesDef_64, Nat.leRec_succ, h]

private theorem schemes_curves_eq_lem_344 (T : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.schemesCurvesDef_64 h' = T.schemesCurvesDef_22 b ≫ T.schemesCurvesDef_64 h := by
  exact Nat.leRec_succ ..

theorem schemes_curves_eq_lem_3918 {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.schemesCurvesDef_64 hbc ≫ S.schemesCurvesDef_64 hab = S.schemesCurvesDef_64 (hab.trans hbc) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      exact (congrArg
        (fun f : S.schemeDef_206 b ⟶ S.schemeDef_206 b => f ≫ S.schemesCurvesDef_64 hab)
        (S.schemes_curves_eq_lem_2866 b)).trans (Category.id_comp _)
  | succ n core_arithmetic_prop_lem_3428 ih =>
      rw [schemes_curves_eq_lem_344 S core_arithmetic_prop_lem_3428, schemes_curves_eq_lem_344 S (hab.trans core_arithmetic_prop_lem_3428),
        Category.assoc, ih]

theorem schemes_curves_eq_lem_766 {a b : ℕ} (h : a ≤ b) :
    (coprod.inl : S.schemeDef_268 b ⟶ S.schemeDef_206 b) ≫ S.schemesCurvesDef_64 h =
      S.schemesCurvesDef_328 h ≫ (coprod.inl : S.schemeDef_268 a ⟶ S.schemeDef_206 a) := by
  induction b, h using Nat.le_induction with
  | base =>
      rw [S.schemes_curves_eq_lem_2866 a, S.schemes_curves_eq_lem_3252 a, Category.comp_id, Category.id_comp]
  | succ b hb ih =>
      rw [schemes_curves_eq_lem_344 S hb, schemes_curves_eq_lem_2632 S hb,
        ← Category.assoc, S.schemes_curves_eq_lem_2948 b, Category.assoc, ih]
      simp only [Category.assoc]

private theorem schemes_curves_le_lem_424 (W : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) :
    ∀ (b a s : ℕ) (hab : a ≤ b) (convex_measure_prop_lem_1812 : a ≤ s) (finrank_le_lem_260 : s < b),
      W.absDef_292 s b finrank_le_lem_260 ≫ (coprod.inr : W.schemeDef_40 b ⟶ W.schemeDef_206 b) ≫ W.schemesCurvesDef_64 hab =
        W.schemesCurvesDef_642 s ≫ W.schemesCurvesDef_328 convex_measure_prop_lem_1812 ≫ (coprod.inl : W.schemeDef_268 a ⟶ W.schemeDef_206 a) := by
  intro b
  induction b with
  | zero => exact fun a s _ _ finrank_le_lem_260 => absurd finrank_le_lem_260 (Nat.not_lt_zero s)
  | succ b ih =>
      intro a s hab convex_measure_prop_lem_1812 finrank_le_lem_260
      by_cases h : s = b
      · subst h
        have hd : W.schemesCurvesDef_64 hab = W.schemesCurvesDef_22 s ≫ W.schemesCurvesDef_64 convex_measure_prop_lem_1812 := W.schemes_curves_eq_lem_3276 convex_measure_prop_lem_1812
        have matrix_eq_lem_1888 : W.absDef_292 s (s + 1) finrank_le_lem_260 = W.schemesCurvesDef_388 s := W.schemes_curves_eq_lem_3390 s
        rw [matrix_eq_lem_1888, hd, W.schemes_curves_eq_of_scheme_lem_52 s (W.schemesCurvesDef_64 convex_measure_prop_lem_1812),
          W.schemes_curves_eq_lem_766 convex_measure_prop_lem_1812]
      · have h_eq_hyp_2604 : s < b := lt_of_le_of_ne (Nat.lt_succ_iff.mp finrank_le_lem_260) h
        have hab' : a ≤ b := convex_measure_prop_lem_1812.trans h_eq_hyp_2604.le
        have hd : W.schemesCurvesDef_64 hab = W.schemesCurvesDef_22 b ≫ W.schemesCurvesDef_64 hab' := W.schemes_curves_eq_lem_3276 hab'
        have hf : W.absDef_292 s (b + 1) finrank_le_lem_260 = W.absDef_292 s b h_eq_hyp_2604 ≫ W.schemesCurvesDef_690 b :=
          W.schemes_curves_eq_lem_3384 s b h_eq_hyp_2604
        rw [hf, hd, Category.assoc,
          W.schemes_curves_eq_of_scheme_lem_1080 b (W.schemesCurvesDef_64 hab')]
        exact ih a s hab' convex_measure_prop_lem_1812 h_eq_hyp_2604

theorem schemes_curves_eq_lem_3552 {a b s : ℕ} (hab : a ≤ b) (convex_measure_prop_lem_1812 : a ≤ s) (finrank_le_lem_260 : s < b) :
    S.absDef_292 s b finrank_le_lem_260 ≫ (coprod.inr : S.schemeDef_40 b ⟶ S.schemeDef_206 b) ≫ S.schemesCurvesDef_64 hab =
      S.schemesCurvesDef_642 s ≫ S.schemesCurvesDef_328 convex_measure_prop_lem_1812 ≫ (coprod.inl : S.schemeDef_268 a ⟶ S.schemeDef_206 a) :=
  schemes_curves_le_lem_424 S b a s hab convex_measure_prop_lem_1812 finrank_le_lem_260

def schemesCurvesDef_466 {a b : ℕ} (h : a ≤ b) : S.schemeDef_40 a ⟶ S.schemeDef_40 b :=
  Nat.leRec (motive := fun n _ => S.schemeDef_40 a ⟶ S.schemeDef_40 n)
    (𝟙 (S.schemeDef_40 a)) (fun n _ f => f ≫ S.schemesCurvesDef_690 n) h

@[simp] theorem schemes_curves_eq_lem_3054 (a : ℕ) :
    S.schemesCurvesDef_466 (le_refl a) = 𝟙 (S.schemeDef_40 a) := by
  exact Nat.leRec_self ..

theorem schemes_curves_eq_lem_1972 {a b : ℕ} (h : a ≤ b) :
    S.schemesCurvesDef_466 (h.trans (Nat.le_succ b)) = S.schemesCurvesDef_466 h ≫ S.schemesCurvesDef_690 b := by
  exact Nat.leRec_succ ..

private theorem schemes_curves_eq_lem_4006 (T : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.schemesCurvesDef_466 h' = T.schemesCurvesDef_466 h ≫ T.schemesCurvesDef_690 b := by
  exact Nat.leRec_succ ..

theorem schemes_curves_eq_lem_1310 {s a b : ℕ} (hsa : s < a) (hab : a ≤ b) :
    S.absDef_292 s a hsa ≫ S.schemesCurvesDef_466 hab = S.absDef_292 s b (lt_of_lt_of_le hsa hab) := by
  induction b, hab using Nat.le_induction with
  | base =>
      exact Eq.trans
        (congrArg (fun t : S.schemeDef_40 a ⟶ S.schemeDef_40 a => S.absDef_292 s a hsa ≫ t)
          (S.schemes_curves_eq_lem_3054 a))
        (Category.comp_id _)
  | succ b hb ih =>
      have h1 : S.schemesCurvesDef_466 (Nat.le_succ_of_le hb) = S.schemesCurvesDef_466 hb ≫ S.schemesCurvesDef_690 b :=
        schemes_curves_eq_lem_4006 S hb
      calc S.absDef_292 s a hsa ≫ S.schemesCurvesDef_466 (Nat.le_succ_of_le hb)
          = S.absDef_292 s a hsa ≫ (S.schemesCurvesDef_466 hb ≫ S.schemesCurvesDef_690 b) :=
            congrArg
              (fun t : S.schemeDef_40 a ⟶ S.schemeDef_40 (b + 1) => S.absDef_292 s a hsa ≫ t) h1
        _ = (S.absDef_292 s a hsa ≫ S.schemesCurvesDef_466 hb) ≫ S.schemesCurvesDef_690 b :=
            (Category.assoc _ _ _).symm
        _ = S.absDef_292 s b (lt_of_lt_of_le hsa hb) ≫ S.schemesCurvesDef_690 b :=
            congrArg (fun t : S.schemeDef_120 s ⟶ S.schemeDef_40 b => t ≫ S.schemesCurvesDef_690 b) ih
        _ = S.absDef_292 s (b + 1) (lt_of_lt_of_le hsa (Nat.le_succ_of_le hb)) :=
            (S.schemes_curves_eq_lem_3384 s b (lt_of_lt_of_le hsa hb)).symm

theorem schemes_curves_eq_lem_1964 {a b : ℕ} (hab : a ≤ b) :
    S.schemesCurvesDef_466 hab ≫ (coprod.inr : S.schemeDef_40 b ⟶ S.schemeDef_206 b) ≫ S.schemesCurvesDef_64 hab =
      (coprod.inr : S.schemeDef_40 a ⟶ S.schemeDef_206 a) := by
  induction b, hab using Nat.le_induction with
  | base =>
      rw [S.schemes_curves_eq_lem_3054 a, S.schemes_curves_eq_lem_2866 a, Category.id_comp, Category.comp_id]
  | succ b hb ih =>
      rw [schemes_curves_eq_lem_4006 S hb, schemes_curves_eq_lem_344 S hb, Category.assoc,
        S.schemes_curves_eq_of_scheme_lem_1080 b (S.schemesCurvesDef_64 hb), ih]

theorem schemes_curves_le_lem_350 (i : ℕ) :
    S.idealDef_92 i ≤ S.idealSchemeDef_58 i := by
  have h : S.idealSchemeDef_58 i =
      ((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).map (S.schemesCurvesDef_792 i).ι := rfl
  rw [h]
  exact Scheme.IdealSheafData.le_map_iff_comap_le.mpr le_rfl

private theorem schemes_curves_eq_of_scheme_lem_14 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : ↥A) : ⇑(f ≫ g).base x = ⇑g.base (⇑f.base x) := rfl

theorem supp_subset_lem_38 (i : ℕ) :
    ((S.idealSchemeDef_58 i).support : Set ↥(S.schemeDef_268 i)) ⊆
      ⇑(S.IsSchemesCurvesLePred14 i).base ⁻¹' ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) := by
  have h1 : (S.idealDef_184 i).comap (S.IsSchemesCurvesLePred14 i) ≤ S.idealSchemeDef_58 i :=
    S.schemes_curves_le_lem_350 i
  have h2 : S.idealDef_184 i ≤ (S.idealSchemeDef_58 i).map (S.IsSchemesCurvesLePred14 i) :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr h1
  have hu : (S.idealSchemeDef_58 i).subschemeMap (S.idealDef_184 i) (S.IsSchemesCurvesLePred14 i) h2 ≫
        (S.idealDef_184 i).subschemeι =
      (S.idealSchemeDef_58 i).subschemeι ≫ S.IsSchemesCurvesLePred14 i :=
    Scheme.IdealSheafData.subschemeMap_subschemeι ..
  intro x hx
  rw [← Scheme.IdealSheafData.range_subschemeι] at hx
  obtain ⟨z, rfl⟩ := hx
  have key : ⇑((S.idealSchemeDef_58 i).subschemeMap (S.idealDef_184 i) (S.IsSchemesCurvesLePred14 i) h2 ≫
        (S.idealDef_184 i).subschemeι).base z =
      ⇑((S.idealSchemeDef_58 i).subschemeι ≫ S.IsSchemesCurvesLePred14 i).base z := by
    rw [hu]
  rw [schemes_curves_eq_of_scheme_lem_14, schemes_curves_eq_of_scheme_lem_14] at key
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨_, key⟩

end SchemesCurvesNs560

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]

theorem schemes_curves_eq_lem_2286 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (h : S.IsSchemesCurvesLtPred8) (i : ℕ) :
    (S.schemesCurvesDef_326 h).schemesCurvesDef_78 i = S.schemesCurvesDef_22 i := by
  have h1 : (S.schemesCurvesDef_326 h).schemesCurvesDef_78 i = (S.schemesCurvesDef_326 h).ideal_prime_eq_zero_lem (Nat.le_succ i) :=
    SchemesCurvesNs174.schemes_curves_eq_lem_2434 (S.schemesCurvesDef_326 h) i
  have h2 : (S.schemesCurvesDef_326 h).ideal_prime_eq_zero_lem (Nat.le_succ i)
      = (S.schemesCurvesDef_326 h).tower.map (homOfLE (Nat.le_succ i)).op :=
    SchemesCurvesNs174.schemes_curves_eq_lem_2892 (S.schemesCurvesDef_326 h) (Nat.le_succ i)
  rw [h1, h2]
  exact S.schemes_curves_eq_lem_1852 i

theorem schemes_curves_eq_lem_2676 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (h : S.IsSchemesCurvesLtPred8) {a b : ℕ}
    (hab : a ≤ b) : (S.schemesCurvesDef_326 h).ideal_prime_eq_zero_lem hab = S.schemesCurvesDef_64 hab := by
  induction b, hab using Nat.le_induction with
  | base =>
      have h1 : (S.schemesCurvesDef_326 h).ideal_prime_eq_zero_lem (Nat.le_refl a) = 𝟙 ((S.schemesCurvesDef_326 h).tower.obj (op a)) :=
        (SchemesCurvesNs174.schemes_curves_eq_lem_2892 (S.schemesCurvesDef_326 h) (Nat.le_refl a)).trans
          ((S.schemesCurvesDef_326 h).tower.map_id (op a))
      exact h1.trans (S.schemes_curves_eq_lem_2866 a).symm
  | succ b hb ih =>
      have e1 : (S.schemesCurvesDef_326 h).ideal_prime_eq_zero_lem (hb.trans (Nat.le_succ b))
          = (S.schemesCurvesDef_326 h).ideal_prime_eq_zero_lem (Nat.le_succ b) ≫ (S.schemesCurvesDef_326 h).ideal_prime_eq_zero_lem hb :=
        (SchemesCurvesNs174.schemes_curves_eq_lem_2442 (S.schemesCurvesDef_326 h) hb (Nat.le_succ b)).symm
      have e2 : (S.schemesCurvesDef_326 h).ideal_prime_eq_zero_lem (Nat.le_succ b) = S.schemesCurvesDef_22 b :=
        (SchemesCurvesNs174.schemes_curves_eq_lem_2434 (S.schemesCurvesDef_326 h) b).symm.trans (schemes_curves_eq_lem_2286 S h b)
      have matrix_linear_eq_lem_9940 : S.schemesCurvesDef_64 (hb.trans (Nat.le_succ b)) = S.schemesCurvesDef_22 b ≫ S.schemesCurvesDef_64 hb :=
        S.schemes_curves_eq_lem_3276 hb
      have matrix_linear_eq_lem_662 : (S.schemesCurvesDef_326 h).ideal_prime_eq_zero_lem (Nat.le_succ b) ≫ (S.schemesCurvesDef_326 h).ideal_prime_eq_zero_lem hb
          = S.schemesCurvesDef_22 b ≫ S.schemesCurvesDef_64 hb := by
        rw [e2, ih]
        exact rfl
      exact (e1.trans matrix_linear_eq_lem_662).trans matrix_linear_eq_lem_9940.symm

theorem schemes_curves_eq_lem_1256 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (h : S.IsSchemesCurvesLtPred8)
    (s i : ℕ) (hs : s < i) :
    S.absDef_292 s i hs ≫ (coprod.inr : S.schemeDef_40 i ⟶ S.schemeDef_206 i) ≫
        (S.schemesCurvesDef_326 h).schemesCurvesDef_52 i =
      S.schemesCurvesDef_642 s ≫ S.schemesCurvesDef_552 s := by
  have h_step_hyp_8128 : (S.schemesCurvesDef_326 h).ideal_prime_eq_zero_lem (Nat.zero_le i) = S.schemesCurvesDef_64 (Nat.zero_le i) :=
    schemes_curves_eq_lem_2676 S h (Nat.zero_le i)
  have h_step_hyp_11072 : (S.schemesCurvesDef_326 h).schemesCurvesDef_52 i
      = S.schemesCurvesDef_64 (Nat.zero_le i) ≫ S.schemesCurvesDef_610.hom :=
    Eq.trans (SchemesCurvesNs174.schemes_curves_eq_lem_2214 (S.schemesCurvesDef_326 h) i)
      (congrArg (fun t : S.schemeDef_206 i ⟶ S.schemeDef_206 0 => t ≫ S.schemesCurvesDef_610.hom) h_step_hyp_8128)
  have h_eq_hyp_322 := S.schemes_curves_eq_lem_3552 (Nat.zero_le i) (Nat.zero_le s) hs
  calc S.absDef_292 s i hs ≫ (coprod.inr : S.schemeDef_40 i ⟶ S.schemeDef_206 i) ≫
        (S.schemesCurvesDef_326 h).schemesCurvesDef_52 i
      = (S.absDef_292 s i hs ≫ (coprod.inr : S.schemeDef_40 i ⟶ S.schemeDef_206 i) ≫
          S.schemesCurvesDef_64 (Nat.zero_le i)) ≫ S.schemesCurvesDef_610.hom := by
        rw [h_step_hyp_11072]; simp only [Category.assoc]
    _ = (S.schemesCurvesDef_642 s ≫ S.schemesCurvesDef_328 (Nat.zero_le s) ≫
          (coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0)) ≫ S.schemesCurvesDef_610.hom := by
        rw [h_eq_hyp_322]
    _ = S.schemesCurvesDef_642 s ≫ S.schemesCurvesDef_328 (Nat.zero_le s) ≫
          ((coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0) ≫ S.schemesCurvesDef_610.hom) := by
        simp only [Category.assoc]
    _ = S.schemesCurvesDef_642 s ≫ S.schemesCurvesDef_328 (Nat.zero_le s) ≫ S.schemesCurvesDef_742.hom := by
        rw [S.schemes_curves_eq_lem_1812]
    _ = S.schemesCurvesDef_642 s ≫ S.schemesCurvesDef_552 s := rfl

theorem schemes_curves_eq_lem_900 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (h : S.IsSchemesCurvesLtPred8) (i : ℕ) :
    (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i) ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_52 i =
      S.schemesCurvesDef_552 i := by
  have h_step_hyp_8128 : (S.schemesCurvesDef_326 h).ideal_prime_eq_zero_lem (Nat.zero_le i) = S.schemesCurvesDef_64 (Nat.zero_le i) :=
    schemes_curves_eq_lem_2676 S h (Nat.zero_le i)
  have h_step_hyp_11072 : (S.schemesCurvesDef_326 h).schemesCurvesDef_52 i
      = S.schemesCurvesDef_64 (Nat.zero_le i) ≫ S.schemesCurvesDef_610.hom :=
    Eq.trans (SchemesCurvesNs174.schemes_curves_eq_lem_2214 (S.schemesCurvesDef_326 h) i)
      (congrArg (fun t : S.schemeDef_206 i ⟶ S.schemeDef_206 0 => t ≫ S.schemesCurvesDef_610.hom) h_step_hyp_8128)
  calc (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i) ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_52 i
      = ((coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i) ≫ S.schemesCurvesDef_64 (Nat.zero_le i)) ≫
          S.schemesCurvesDef_610.hom := by
        rw [h_step_hyp_11072]; simp only [Category.assoc]
    _ = (S.schemesCurvesDef_328 (Nat.zero_le i) ≫ (coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0)) ≫
          S.schemesCurvesDef_610.hom := by
        rw [S.schemes_curves_eq_lem_766 (Nat.zero_le i)]
    _ = S.schemesCurvesDef_328 (Nat.zero_le i) ≫
          ((coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0) ≫ S.schemesCurvesDef_610.hom) :=
        Category.assoc _ _ _
    _ = S.schemesCurvesDef_328 (Nat.zero_le i) ≫ S.schemesCurvesDef_742.hom := by
        rw [S.schemes_curves_eq_lem_1812]
    _ = S.schemesCurvesDef_552 i := rfl

end SchemesCurvesNs936

end
