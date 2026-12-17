import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList32
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem list_eq_lem_21 {α : Type*} (j : ℕ) (a b : α) (t₁ t₂ : List α)
    (h : List.take (j + 1) (a :: t₁) = List.take (j + 1) (b :: t₂)) :
    a = b ∧ List.take j t₁ = List.take j t₂ :=
  Eq.mp (List.cons.injEq a (List.take j t₁) b (List.take j t₂)) h

private theorem list_lt_lem_2 {α : Type*} :
    ∀ (j : ℕ) (l₁ l₂ : List α), List.take (j + 1) l₁ = List.take (j + 1) l₂ →
      ∀ (h₁ : j < l₁.length) (h₂ : j < l₂.length), l₁.get ⟨j, h₁⟩ = l₂.get ⟨j, h₂⟩ := by
  intro j
  induction j with
  | zero =>
    intro l₁ l₂ h_step_54454 h₁ h₂
    cases l₁ with
    | nil => exact absurd h₁ (Nat.not_lt_zero 0)
    | cons a t₁ =>
      cases l₂ with
      | nil => exact absurd h₂ (Nat.not_lt_zero 0)
      | cons b t₂ => exact (list_eq_lem_21 0 a b t₁ t₂ h_step_54454).1
  | succ j ih =>
    intro l₁ l₂ h_step_54454 h₁ h₂
    cases l₁ with
    | nil => exact absurd h₁ (Nat.not_lt_zero (j + 1))
    | cons a t₁ =>
      cases l₂ with
      | nil => exact absurd h₂ (Nat.not_lt_zero (j + 1))
      | cons b t₂ =>
        exact ih t₁ t₂ (list_eq_lem_21 (j + 1) a b t₁ t₂ h_step_54454).2
          (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

theorem eq_of_list_lem_44 {α : Type*} (l₁ l₂ : List α) (j : ℕ)
    (h_step_54454 : List.take (j + 1) l₁ = List.take (j + 1) l₂)
    (h₁ : j < l₁.length) (h₂ : j < l₂.length) :
    l₁.get ⟨j, h₁⟩ = l₂.get ⟨j, h₂⟩ :=
  list_lt_lem_2 j l₁ l₂ h_step_54454 h₁ h₂

private theorem comap_of_scheme_sheaf_lem_3 {X Y : Scheme.{u}} (f : Y ⟶ X)
    (l : List X.IdealSheafData) :
    AuxNs6492.schemeSheafListDef_7 (l.map fun D => D.comap f) =
      AuxNs6492.schemeSheafListDef_7 ((AuxNs6492.schemeSheafListDef_7 l).map fun D => D.comap f) := by
  unfold AuxNs6492.schemeSheafListDef_7
  induction l with
  | nil => simp
  | cons D l ih =>
    by_cases hD : D = ⊤
    · subst hD
      simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_top, ih]
    · simp [List.filter_cons, hD, ih]

theorem AuxNs6492.AuxNs1775.aux_sym_254 {X Y : Scheme.{u}} (f : Y ⟶ X)
    {E E' : List X.IdealSheafData} (h : AuxNs6492.AuxNs1775 E E') :
    AuxNs6492.AuxNs1775 (E.map fun D => D.comap f) (E'.map fun D => D.comap f) := by
  rw [AuxNs6492.iff_of_scheme_sheaf_lem_17] at h ⊢
  rw [comap_of_scheme_sheaf_lem_3 f E, comap_of_scheme_sheaf_lem_3 f E', h]

private theorem eq_of_scheme_sheaf_lem_303 {X : Scheme.{u}} {a : X.IdealSheafData}
    {s t : List X.IdealSheafData}
    (h : AuxNs6492.schemeSheafListDef_7 s = AuxNs6492.schemeSheafListDef_7 t) :
    AuxNs6492.schemeSheafListDef_7 (a :: s) = AuxNs6492.schemeSheafListDef_7 (a :: t) := by
  simp only [AuxNs6492.schemeSheafListDef_7] at h
  simp only [AuxNs6492.schemeSheafListDef_7]
  rw [List.filter_cons, List.filter_cons, h]

private theorem eq_of_scheme_sheaf_lem_260 {X : Scheme.{u}} {a : X.IdealSheafData}
    {s t : List X.IdealSheafData}
    (h : AuxNs6492.schemeSheafListDef_7 (a :: s) = AuxNs6492.schemeSheafListDef_7 (a :: t)) :
    AuxNs6492.schemeSheafListDef_7 s = AuxNs6492.schemeSheafListDef_7 t := by
  simp only [AuxNs6492.schemeSheafListDef_7] at h
  simp only [AuxNs6492.schemeSheafListDef_7]
  rw [List.filter_cons, List.filter_cons] at h
  split_ifs at h with hp
  · simpa using h
  · exact h

private theorem sheaf_list_eq_of_scheme_lem_15 {X : Scheme.{u}} (j : ℕ) :
    ∀ E E' : List X.IdealSheafData,
      AuxNs6492.schemeSheafListDef_7 E = AuxNs6492.schemeSheafListDef_7 E' →
      List.take (j + 1) E = List.take (j + 1) E' →
      AuxNs6492.schemeSheafListDef_7 (E.eraseIdx j) = AuxNs6492.schemeSheafListDef_7 (E'.eraseIdx j) := by
  induction j with
  | zero =>
    intro E E' h h_step_54454
    cases E with
    | nil =>
      cases E' with
      | nil => rfl
      | cons b t => simp at h_step_54454
    | cons a s =>
      cases E' with
      | nil => simp at h_step_54454
      | cons b t =>
        rw [List.take_succ_cons, List.take_succ_cons, List.cons.injEq] at h_step_54454
        obtain ⟨hab, -⟩ := h_step_54454
        subst hab
        exact eq_of_scheme_sheaf_lem_260 h
  | succ j ih =>
    intro E E' h h_step_54454
    cases E with
    | nil =>
      cases E' with
      | nil => rfl
      | cons b t => simp at h_step_54454
    | cons a s =>
      cases E' with
      | nil => simp at h_step_54454
      | cons b t =>
        rw [List.take_succ_cons, List.take_succ_cons, List.cons.injEq] at h_step_54454
        obtain ⟨hab, aux_sym_3877⟩ := h_step_54454
        subst hab
        exact eq_of_scheme_sheaf_lem_303 (ih s t (eq_of_scheme_sheaf_lem_260 h) aux_sym_3877)

theorem AuxNs6492.AuxNs1775.of_scheme_sheaf_lem_2 {X : Scheme.{u}} {E E' : List X.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 E E') (j : ℕ)
    (h_step_54454 : List.take (j + 1) E = List.take (j + 1) E') :
    AuxNs6492.AuxNs1775 (E.eraseIdx j) (E'.eraseIdx j) :=
  (AuxNs6492.iff_of_scheme_sheaf_lem_17 _ _).2
    (sheaf_list_eq_of_scheme_lem_15 j E E' ((AuxNs6492.iff_of_scheme_sheaf_lem_17 _ _).1 h) h_step_54454)

theorem surjective_of_scheme_lem_9 {X Y S S' : Scheme.{u}} (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S) [AlgebraicGeometry.Surjective φ] (hpb : IsPullback σ' ψ φ σ) :
    AlgebraicGeometry.Surjective ψ := by
  have hφ : AlgebraicGeometry.Surjective φ := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hφ

namespace aux_sym_694

private theorem scheme_le_of_sheaf_comap_lem {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    Scheme.Hom.ker D.subschemeι ≤ Scheme.Hom.ker (D'.subschemeι ≫ h) := by
  subst hD
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, AlgebraicGeometry.Scheme.Hom.ker_comp,
    AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]
  exact AlgebraicGeometry.Scheme.IdealSheafData.le_map_comap D h

private theorem sheaf_comap_eq_of_scheme_lem_4 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    ∃ g : D'.subscheme ⟶ D.subscheme,
      g ≫ D.subschemeι = D'.subschemeι ≫ h ∧
        ∀ I₀ : X.IdealSheafData,
          (I₀.comap D.subschemeι).comap g = (I₀.comap h).comap D'.subschemeι := by
  have hsq : AlgebraicGeometry.IsClosedImmersion.lift D.subschemeι (D'.subschemeι ≫ h)
      (scheme_le_of_sheaf_comap_lem h D D' hD) ≫ D.subschemeι = D'.subschemeι ≫ h :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac ..
  refine ⟨AlgebraicGeometry.IsClosedImmersion.lift D.subschemeι (D'.subschemeι ≫ h)
      (scheme_le_of_sheaf_comap_lem h D D' hD), hsq, fun I₀ => ?_⟩
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hsq,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]

def auxDef_10928 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData) (D' : Y.IdealSheafData)
    (hD : D' = D.comap h) : D'.subscheme ⟶ D.subscheme :=
  (sheaf_comap_eq_of_scheme_lem_4 h D D' hD).choose

theorem eq_of_scheme_sheaf_lem_304 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) :
    auxDef_10928 h D D' hD ≫ D.subschemeι = D'.subschemeι ≫ h :=
  (sheaf_comap_eq_of_scheme_lem_4 h D D' hD).choose_spec.1

theorem comap_eq_of_scheme_sheaf_lem_167 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) (I₀ : X.IdealSheafData) :
    (I₀.comap D.subschemeι).comap (auxDef_10928 h D D' hD) = (I₀.comap h).comap D'.subschemeι :=
  (sheaf_comap_eq_of_scheme_lem_4 h D D' hD).choose_spec.2 I₀

private theorem comap_eq_of_scheme_sheaf_lem_31 {X Y : Scheme.{u}} (h : Y ⟶ X)
    (D : X.IdealSheafData) (D' : Y.IdealSheafData) (hD : D' = D.comap h)
    (M : List X.IdealSheafData) :
    ((M.map fun I => I.comap h).map fun I => I.comap D'.subschemeι)
      = (M.map fun I => I.comap D.subschemeι).map fun I => I.comap (auxDef_10928 h D D' hD) := by
  induction M with
  | nil => rfl
  | cons I t ih =>
    simp only [List.map_cons]
    rw [comap_eq_of_scheme_sheaf_lem_167 h D D' hD I, ih]

theorem comap_of_scheme_sheaf_lem_87 {X Y : Scheme.{u}} (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h) (M : List X.IdealSheafData)
    (M' : List Y.IdealSheafData)
    (hM : AuxNs6492.AuxNs1775 M' (M.map fun I => I.comap h)) :
    AuxNs6492.AuxNs1775 (M'.map fun I => I.comap D'.subschemeι)
      ((M.map fun I => I.comap D.subschemeι).map fun I => I.comap (auxDef_10928 h D D' hD)) := by
  rw [← comap_eq_of_scheme_sheaf_lem_31 h D D' hD M]
  exact hM.aux_sym_254 D'.subschemeι

def schemeSheafDef_81 {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ) (D : X.IdealSheafData) :
    X.IdealSheafData :=
  @dite X.IdealSheafData
    (IsOpen {x : ↥D.subscheme | connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' aux_sym_2398 I m})
    (Classical.propDecidable _)
    (fun aux_sym_9255 =>
      Scheme.Hom.ker
        (Scheme.Opens.ι
            ({ carrier := {x : ↥D.subscheme |
                  connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' aux_sym_2398 I m},
                is_open' := aux_sym_9255 } : D.subscheme.Opens) ≫
          D.subschemeι))
    (fun _ => ⊤)

theorem aux_eq_lem_14778 (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    schemeSheafDef_33 T j hj = schemeSheafDef_81 T.ideal T.mult (T.boundary.get ⟨j, hj⟩) := by
  unfold schemeSheafDef_81
  split_ifs with h
  · exact scheme_subset_lem_3 T j hj h
  · exact aux_eq_lem_3235 T j hj h

structure SchemeSheafListStruct4 : Prop where
  comap_ne_top : ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) [AlgebraicGeometry.Surjective h]
    (Z : X.IdealSheafData), Z ≠ ⊤ → Z.comap h ≠ ⊤
  aux_sym_2465 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
      ∀ m : ℕ, aux_sym_2398 (T.ideal.comap h) m = ⇑h ⁻¹' aux_sym_2398 T.ideal m
  aux_sym_9626 : ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) (D : X.IdealSheafData)
    (D' : Y.IdealSheafData) (hD : D' = D.comap h),
      IsPullback (auxDef_10928 h D D' hD) D'.subschemeι D.subschemeι h
  aux_sym_10204 : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S), IsPullback σ' ψ φ σ → AlgebraicGeometry.Smooth φ → AlgebraicGeometry.Smooth ψ
  fld_1089 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
      ∀ (E' : List Y.IdealSheafData),
        AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (h_step_34832 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary →
          ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 →
          T.auxDef_7325 →
          schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 = (schemeSheafDef_33 T j hj).comap h →
            sheafComapDef ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 =
              (sheafComapDef T j hj).comap h
  fld_1044 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
      ∀ (E' : List Y.IdealSheafData),
        AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (h_step_34832 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary →
          ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 →
          T.auxDef_7325 →
          schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 = (schemeSheafDef_33 T j hj).comap h →
            AuxNs6492.AuxNs1775
              (List.take (E'.length - 1)
                ((sheafListComapDef_6 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832).eraseIdx j))
              (List.map (fun D => D.comap h)
                (List.take (T.boundary.length - 1) ((sheafListComapDef_6 T j hj).eraseIdx j)))
  fld_1419 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
      ∀ (E' : List Y.IdealSheafData),
        AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
        ∀ (j : ℕ) (hj : j < T.boundary.length) (h_step_34832 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary →
          ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 →
            schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 = (schemeSheafDef_33 T j hj).comap h

def schemeSheafListDef_3 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) (Y : Scheme.{u})
    (h : Y ⟶ T.scheme) (D' : Y.IdealSheafData) (hD : D' = (T.boundary.get ⟨j, hj⟩).comap h) :
    D'.subscheme ⟶ (sheafListComapDef T j hj I₀ E₀).scheme :=
  auxDef_10928 h (T.boundary.get ⟨j, hj⟩) D' hD

theorem of_scheme_sheaf_lem_107 (hbc : SchemeSheafListStruct4.{u}) (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (D' : Y.IdealSheafData) (hD : D' = (T.boundary.get ⟨j, hj⟩).comap h) :
    IsPullback (schemeSheafListDef_3 T j hj I₀ E₀ Y h D' hD) D'.subschemeι
      (T.boundary.get ⟨j, hj⟩).subschemeι h :=
  hbc.aux_sym_9626 _ _ h _ D' hD

theorem comap_eq_of_scheme_sheaf_lem_21 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (h_step_34832 : j < E'.length)
    (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary) :
    E'.get ⟨j, h_step_34832⟩ = (T.boundary.get ⟨j, hj⟩).comap h := by
  have hb : (T.aux_sym_1880 Y q h).boundary = List.map (fun D => D.comap h) T.boundary :=
    AuxNs6492.comap_eq_of_scheme_lem_41 T Y q h
  have h_step_13685 : List.take (j + 1) E' =
      List.take (j + 1) (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) := by
    rw [h_step_54454, hb]
    rfl
  have hlen : j < (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).length := by
    simpa using hj
  rw [eq_of_list_lem_44 E'
    (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) j h_step_13685 h_step_34832 hlen]
  simp

private theorem eq_of_scheme_sheaf_lem_366 {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ)
    {D D' : X.IdealSheafData} (hD : D = D') :
    schemeSheafDef_81 I m D = schemeSheafDef_81 I m D' := by
  rw [hD]

theorem of_scheme_sheaf_lem_272 (T : AuxNs6492.{u}) (j : ℕ) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (h_step_34832 : j < E'.length) (hj' : j < (T.aux_sym_1880 Y q h).boundary.length)
    (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary) :
    schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 =
      schemeSheafDef_33 (T.aux_sym_1880 Y q h) j hj' := by
  have h_step_29053 : E'.get ⟨j, h_step_34832⟩ = ((T.aux_sym_1880 Y q h).boundary).get ⟨j, hj'⟩ :=
    eq_of_list_lem_44 E' ((T.aux_sym_1880 Y q h).boundary) j h_step_54454 h_step_34832 hj'
  rw [aux_eq_lem_14778 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832,
    aux_eq_lem_14778 (T.aux_sym_1880 Y q h) j hj']
  exact eq_of_scheme_sheaf_lem_366 _ _ h_step_29053

theorem comap_ne_of_scheme_sheaf_lem_3 (hbc : SchemeSheafListStruct4.{u}) {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData) (aux_sym_5944 : Z ≠ ⊤) : Z.comap h ≠ ⊤ :=
  hbc.comap_ne_top _ _ h Z aux_sym_5944

theorem eq_of_scheme_sheaf_lem_356 (hbc : SchemeSheafListStruct4.{u}) (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.aux_sym_535 = q) (E' : List Y.IdealSheafData)
    (m : ℕ) :
    aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal m = ⇑h ⁻¹' aux_sym_2398 T.ideal m :=
  hbc.aux_sym_2465 T hV Y q h hq m

theorem comap_eq_of_scheme_sheaf_lem_101 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData) :
    sheafComapDef_5 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') = (sheafComapDef_5 T).comap h := by
  have h1 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal = (T.aux_sym_1880 Y q h).ideal :=
    AuxNs6492.eq_of_sheaf_list_lem_14 (T.aux_sym_1880 Y q h) E'
  have h2 : (T.aux_sym_1880 Y q h).ideal = T.ideal.comap h :=
    AuxNs6492.comap_eq_of_scheme_lem_35 T Y q h
  simp [sheafComapDef_5, h1, h2]
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id ..

private theorem list_eq_lem_25 {α : Type*} (l : List α) (j : ℕ) (hj : j < l.length) :
    List.take (l.length - 1) (l.eraseIdx j) = l.eraseIdx j := by
  refine List.take_of_length_le ?_
  have h2 := List.length_eraseIdx_add_one hj
  omega

theorem list_comap_of_scheme_lem_17 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData)
    (h_step_31046 : AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E')
    (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary)
    (h_step_34832 : j < E'.length) :
    AuxNs6492.AuxNs1775
      (List.take (E'.length - 1)
        ((sheafListComapDef_2 ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).eraseIdx j))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((sheafListComapDef_2 T).eraseIdx j))) := by
  have hpb : List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary
      = ((T.aux_sym_1880 Y q h).boundary : List Y.IdealSheafData) :=
    (AuxNs6492.comap_eq_of_scheme_lem_41 T Y q h).symm
  have h_step_44864 : AuxNs6492.AuxNs1775
      (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) E' :=
    (AuxNs6492.iff_of_scheme_sheaf_lem_17 _ _).2
      ((congrArg (fun l : List Y.IdealSheafData => AuxNs6492.schemeSheafListDef_7 l) hpb).trans
        ((AuxNs6492.iff_of_scheme_sheaf_lem_17 _ _).1 h_step_31046))
  have h_step_13685 : List.take (j + 1) E'
      = List.take (j + 1) (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary) :=
    h_step_54454.trans (congrArg (fun l : List Y.IdealSheafData => List.take (j + 1) l) hpb.symm)
  have hmid : AuxNs6492.schemeSheafListDef_7 (E'.eraseIdx j)
      = AuxNs6492.schemeSheafListDef_7
        ((List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).eraseIdx j) :=
    (AuxNs6492.iff_of_scheme_sheaf_lem_17 _ _).1 (h_step_44864.symm.of_scheme_sheaf_lem_2 j h_step_13685)
  have aux_sym_5060 : (List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary).eraseIdx j
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) (T.boundary.eraseIdx j) :=
    List.eraseIdx_map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary j
  have h_step_37854 : ((sheafListComapDef_2 ((T.aux_sym_1880 Y q h).aux_sym_5079 E')) : List Y.IdealSheafData)
      = E' :=
    (aux_eq_lem_6321 ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).trans
      (AuxNs6492.eq_of_sheaf_list_lem_34 (T.aux_sym_1880 Y q h) E')
  have h_step_5667 : List.take (E'.length - 1)
        (((sheafListComapDef_2 ((T.aux_sym_1880 Y q h).aux_sym_5079 E')) :
          List Y.IdealSheafData).eraseIdx j)
      = E'.eraseIdx j :=
    (congrArg (fun l : List Y.IdealSheafData =>
        List.take (E'.length - 1) (l.eraseIdx j)) h_step_37854).trans
      (list_eq_lem_25 E' j h_step_34832)
  have h_step_44749 : List.take (T.boundary.length - 1) ((sheafListComapDef_2 T).eraseIdx j)
      = T.boundary.eraseIdx j :=
    (congrArg (fun l : List T.scheme.IdealSheafData =>
        List.take (T.boundary.length - 1) (l.eraseIdx j)) (aux_eq_lem_6321 T)).trans
      (list_eq_lem_25 T.boundary j hj)
  exact (AuxNs6492.iff_of_scheme_sheaf_lem_17 _ _).2
    (((congrArg (fun l : List Y.IdealSheafData => AuxNs6492.schemeSheafListDef_7 l) h_step_5667).trans
        (hmid.trans
          (congrArg (fun l : List Y.IdealSheafData => AuxNs6492.schemeSheafListDef_7 l) aux_sym_5060))).trans
      (congrArg (fun l : List T.scheme.IdealSheafData =>
          AuxNs6492.schemeSheafListDef_7
            (List.map (fun D : T.scheme.IdealSheafData => D.comap h) l)) h_step_44749.symm))

theorem comap_eq_of_scheme_sheaf_lem_142 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184) (j : ℕ)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.aux_sym_535 = q) (E' : List Y.IdealSheafData)
    (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary)
    (hV' : (T.aux_sym_1880 Y q h).AuxNs91) (hj : j < T.boundary.length) (h_step_34832 : j < E'.length)
    (hj' : j < (T.aux_sym_1880 Y q h).boundary.length) :
    schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 = (schemeSheafDef_33 T j hj).comap h :=
  (of_scheme_sheaf_lem_272 T j Y q h E' h_step_34832 hj' h_step_54454).trans
    (h_step_46701.fld_1061 T hV Y q h hq hV' j hj hj')

theorem comap_of_scheme_sheaf_lem_85 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184) (j : ℕ)
    (T : AuxNs6492.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hV' : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91) (hj : j < T.boundary.length)
    (h_step_34832 : j < E'.length)
    (heq : schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 = (schemeSheafDef_33 T j hj).comap h) :
    AuxNs5124 (𝟙 Y) ((schemeSheafDef_33 T j hj).comap h) := by
  rw [← heq]
  exact h_step_46701.aux_sym_7963 _ hV' j h_step_34832

private theorem aux_lem_25371 (L : AuxNs588.{u}) {S₁ S₂ : AuxNs6492.{u}}
    (hS : S₁ = S₂) : HEq (L S₁).toAuxStruct71 (L S₂).toAuxStruct71 := by
  cases hS
  exact HEq.refl _

private theorem of_scheme_lem_138 {X' X : Scheme.{u}} (φ : X' ⟶ X) (B : AuxStruct71 X)
    {B₁ B₂ : AuxStruct71 X'} (hB : HEq B₁ B₂) (h : AuxNs1146 φ B₁ B) :
    AuxNs1146 φ B₂ B := by
  have hB' : B₁ = B₂ := eq_of_heq hB
  rw [← hB']
  exact h

theorem of_scheme_sheaf_lem_311 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184) (n : ℕ)
    (L O : AuxNs588.{u}) (hL : AuxStruct255 (fun d => d < n) L O) (j : ℕ)
    (hbc : SchemeSheafListStruct4.{u}) (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hdim : T.dim ≤ n)
    (hO : T.auxDef_7325) (h_step_35767 : T.auxDef_9185 hV.fld_2769)
    (hj : j < T.boundary.length) (hcs : (aux_sym_2398 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    [AlgebraicGeometry.Surjective h] (hq : h ≫ T.aux_sym_535 = q) (E' : List Y.IdealSheafData)
    (h_step_31046 : AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E')
    (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary)
    (hV' : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91)
    (h_step_302 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim ≤ n)
    (h_step_27837 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_7325)
    (h_step_33038 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_9185 hV'.fld_2769)
    (h_step_34832 : j < E'.length)
    (hcs' : (aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal T.mult).Nonempty)
    (aux_sym_5944 : schemeSheafDef_33 T j hj = ⊤)
    (hZ' : schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 = ⊤) :
    AuxNs1146
      (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h (E'.get ⟨j, h_step_34832⟩)
        (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454))
      (L (auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832)).toAuxStruct71
      (L (auxDef_12070 T j hj)).toAuxStruct71 := by
  have hD : E'.get ⟨j, h_step_34832⟩ = (T.boundary.get ⟨j, hj⟩).comap h :=
    comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454
  have hpb : IsPullback
      (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h (E'.get ⟨j, h_step_34832⟩) hD)
      (E'.get ⟨j, h_step_34832⟩).subschemeι (T.boundary.get ⟨j, hj⟩).subschemeι h :=
    of_scheme_sheaf_lem_107 hbc T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h
      (E'.get ⟨j, h_step_34832⟩) hD
  have aux_sym_4595 : AlgebraicGeometry.Smooth
      (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h (E'.get ⟨j, h_step_34832⟩) hD) :=
    hbc.aux_sym_10204 T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, h_step_34832⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, h_step_34832⟩).subschemeι h
      (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h (E'.get ⟨j, h_step_34832⟩) hD)
      hpb.flip inferInstance
  have hsj : AlgebraicGeometry.Surjective
      (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h (E'.get ⟨j, h_step_34832⟩) hD) :=
    surjective_of_scheme_lem_9 (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_step_34832⟩).subschemeι h
      (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h (E'.get ⟨j, h_step_34832⟩) hD)
      hpb.flip
  have hq₀ : (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h
        (E'.get ⟨j, h_step_34832⟩) hD) ≫ (auxDef_12070 T j hj).aux_sym_535
      = (E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q := by
    have key : auxDef_10928 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_step_34832⟩) hD ≫
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535)
          = (E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q := by
      rw [← Category.assoc, eq_of_scheme_sheaf_lem_304, Category.assoc, hq]
    exact key
  have h_step_30888 : ((auxDef_12070 T j hj).ideal).comap
        (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h (E'.get ⟨j, h_step_34832⟩) hD)
      = (sheafComapDef_5 ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).comap
          (E'.get ⟨j, h_step_34832⟩).subschemeι := by
    rw [comap_eq_of_scheme_sheaf_lem_101 T Y q h E']
    exact comap_eq_of_scheme_sheaf_lem_167 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_step_34832⟩) hD (sheafComapDef_5 T)
  have h_step_1483 : ((auxDef_12070 T j hj).aux_sym_1880 (E'.get ⟨j, h_step_34832⟩).subscheme
        ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q)
        (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h
          (E'.get ⟨j, h_step_34832⟩) hD)).aux_sym_5079
        ((auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832).boundary)
      = auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 :=
    congrArg
      (fun J => T.subst (E'.get ⟨j, h_step_34832⟩).subscheme ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q) J
        ((auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832).boundary)) h_step_30888
  have h_step_17215 : AuxNs6492.AuxNs1775
      (((auxDef_12070 T j hj).aux_sym_1880 (E'.get ⟨j, h_step_34832⟩).subscheme
          ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q)
          (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h
            (E'.get ⟨j, h_step_34832⟩) hD)).boundary)
      ((auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832).boundary) := by
    rw [AuxNs6492.comap_eq_of_scheme_lem_41]
    exact (comap_of_scheme_sheaf_lem_87 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_step_34832⟩) hD
      (List.take (T.boundary.length - 1) ((sheafListComapDef_2 T).eraseIdx j))
      (List.take (E'.length - 1)
        ((sheafListComapDef_2 ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).eraseIdx j))
      (list_comap_of_scheme_lem_17 T j hj Y q h E' h_step_31046 h_step_54454 h_step_34832)).symm
  have h_step_27952 : (((auxDef_12070 T j hj).aux_sym_1880 (E'.get ⟨j, h_step_34832⟩).subscheme
        ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q)
        (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h
          (E'.get ⟨j, h_step_34832⟩) hD)).aux_sym_5079
        ((auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832).boundary)).AuxNs91 := by
    rw [h_step_1483]
    exact h_step_46701.fld_2452 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') hV' h_step_27837 h_step_33038 j h_step_34832 hZ'
  have h_step_5941 : (((auxDef_12070 T j hj).aux_sym_1880 (E'.get ⟨j, h_step_34832⟩).subscheme
        ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q)
        (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h
          (E'.get ⟨j, h_step_34832⟩) hD)).aux_sym_5079
        ((auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832).boundary)).dim < n := by
    rw [h_step_1483]
    exact lt_of_lt_of_le
      (h_step_46701.aux_sym_2603 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') hV' hcs' j h_step_34832
        (sheafComapDef_5 ((T.aux_sym_1880 Y q h).aux_sym_5079 E'))
        (sheafListComapDef_2 ((T.aux_sym_1880 Y q h).aux_sym_5079 E'))) h_step_302
  have h_step_7688 := hL.fld_1639 (auxDef_12070 T j hj)
    (h_step_46701.fld_2452 T hV hO h_step_35767 j hj aux_sym_5944)
    (lt_of_lt_of_le (h_step_46701.aux_sym_2603 T hV hcs j hj (sheafComapDef_5 T) (sheafListComapDef_2 T))
      hdim)
    (E'.get ⟨j, h_step_34832⟩).subscheme ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q)
    (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h (E'.get ⟨j, h_step_34832⟩) hD)
    hq₀ ((auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832).boundary) h_step_17215 h_step_27952 h_step_5941
  exact of_scheme_lem_138 _ _ (aux_lem_25371 L h_step_1483) h_step_7688

theorem of_scheme_sheaf_lem_169 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184) (n : ℕ)
    (L O : AuxNs588.{u}) (hL : AuxStruct255 (fun d => d < n) L O) (j : ℕ)
    (hbc : SchemeSheafListStruct4.{u}) (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hdim : T.dim ≤ n)
    (hO : T.auxDef_7325) (h_step_35767 : T.auxDef_9185 hV.fld_2769)
    (hj : j < T.boundary.length) (hcs : (aux_sym_2398 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    [AlgebraicGeometry.Surjective h] (hq : h ≫ T.aux_sym_535 = q) (E' : List Y.IdealSheafData)
    (h_step_31046 : AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E')
    (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary)
    (hV' : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91)
    (h_step_302 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim ≤ n)
    (h_step_27837 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_7325)
    (h_step_33038 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_9185 hV'.fld_2769)
    (h_step_34832 : j < E'.length)
    (hcs' : (aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal T.mult).Nonempty)
    (aux_sym_5944 : schemeSheafDef_33 T j hj ≠ ⊤)
    (hZ' : schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 =
      (schemeSheafDef_33 T j hj).comap h) :
    AuxNs1146
      (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h (E'.get ⟨j, h_step_34832⟩)
        (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454))
      (L (auxDef_6088 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832)).toAuxStruct71
      (L (auxDef_6088 T j hj)).toAuxStruct71 := by
  have hD : E'.get ⟨j, h_step_34832⟩ = (T.boundary.get ⟨j, hj⟩).comap h :=
    comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454
  have h_step_5268 : schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 ≠ ⊤ := by
    rw [hZ']
    exact comap_ne_of_scheme_sheaf_lem_3 hbc h (schemeSheafDef_33 T j hj) aux_sym_5944
  have hpb : IsPullback
      (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
        (E'.get ⟨j, h_step_34832⟩) hD)
      (E'.get ⟨j, h_step_34832⟩).subschemeι (T.boundary.get ⟨j, hj⟩).subschemeι h :=
    of_scheme_sheaf_lem_107 hbc T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
      (E'.get ⟨j, h_step_34832⟩) hD
  have aux_sym_4595 : AlgebraicGeometry.Smooth
      (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
        (E'.get ⟨j, h_step_34832⟩) hD) :=
    hbc.aux_sym_10204 T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, h_step_34832⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, h_step_34832⟩).subschemeι h
      (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
        (E'.get ⟨j, h_step_34832⟩) hD)
      hpb.flip inferInstance
  have hsj : AlgebraicGeometry.Surjective
      (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
        (E'.get ⟨j, h_step_34832⟩) hD) :=
    surjective_of_scheme_lem_9 (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_step_34832⟩).subschemeι h
      (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
        (E'.get ⟨j, h_step_34832⟩) hD)
      hpb.flip
  have hq₀ : (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
        (E'.get ⟨j, h_step_34832⟩) hD) ≫ (auxDef_6088 T j hj).aux_sym_535
      = (E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q := by
    have key : auxDef_10928 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_step_34832⟩) hD ≫
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535)
          = (E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q := by
      rw [← Category.assoc, eq_of_scheme_sheaf_lem_304, Category.assoc, hq]
    exact key
  have h_step_30888 : ((auxDef_6088 T j hj).ideal).comap
        (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
          (E'.get ⟨j, h_step_34832⟩) hD)
      = (sheafComapDef ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832).comap
          (E'.get ⟨j, h_step_34832⟩).subschemeι := by
    rw [hbc.fld_1089 T hV Y q h hq E' h_step_31046 j hj h_step_34832 h_step_54454 hV' hO hZ']
    exact comap_eq_of_scheme_sheaf_lem_167 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_step_34832⟩) hD (sheafComapDef T j hj)
  have h_step_1483 : ((auxDef_6088 T j hj).aux_sym_1880 (E'.get ⟨j, h_step_34832⟩).subscheme
        ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q)
        (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
          (E'.get ⟨j, h_step_34832⟩) hD)).aux_sym_5079
        ((auxDef_6088 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832).boundary)
      = auxDef_6088 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 :=
    congrArg
      (fun J => T.subst (E'.get ⟨j, h_step_34832⟩).subscheme ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q) J
        ((auxDef_6088 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832).boundary)) h_step_30888
  have h_step_17215 : AuxNs6492.AuxNs1775
      (((auxDef_6088 T j hj).aux_sym_1880 (E'.get ⟨j, h_step_34832⟩).subscheme
          ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q)
          (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
            (E'.get ⟨j, h_step_34832⟩) hD)).boundary)
      ((auxDef_6088 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832).boundary) := by
    rw [AuxNs6492.comap_eq_of_scheme_lem_41]
    exact (comap_of_scheme_sheaf_lem_87 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_step_34832⟩) hD
      (List.take (T.boundary.length - 1) ((sheafListComapDef_6 T j hj).eraseIdx j))
      (List.take (E'.length - 1)
        ((sheafListComapDef_6 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832).eraseIdx j))
      (hbc.fld_1044 T hV Y q h hq E' h_step_31046 j hj h_step_34832 h_step_54454 hV' hO hZ')).symm
  have h_step_27952 : (((auxDef_6088 T j hj).aux_sym_1880 (E'.get ⟨j, h_step_34832⟩).subscheme
        ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q)
        (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
          (E'.get ⟨j, h_step_34832⟩) hD)).aux_sym_5079
        ((auxDef_6088 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832).boundary)).AuxNs91 := by
    rw [h_step_1483]
    exact h_step_46701.fld_1679 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') hV' h_step_27837 h_step_33038 j h_step_34832 h_step_5268
  have h_step_5941 : (((auxDef_6088 T j hj).aux_sym_1880 (E'.get ⟨j, h_step_34832⟩).subscheme
        ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q)
        (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
          (E'.get ⟨j, h_step_34832⟩) hD)).aux_sym_5079
        ((auxDef_6088 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832).boundary)).dim < n := by
    rw [h_step_1483]
    exact lt_of_lt_of_le
      (h_step_46701.aux_sym_2603 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') hV' hcs' j h_step_34832
        (sheafComapDef ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832)
        (sheafListComapDef_6 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832)) h_step_302
  have h_step_7688 := hL.fld_1639 (auxDef_6088 T j hj)
    (h_step_46701.fld_1679 T hV hO h_step_35767 j hj aux_sym_5944)
    (lt_of_lt_of_le
      (h_step_46701.aux_sym_2603 T hV hcs j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj))
      hdim)
    (E'.get ⟨j, h_step_34832⟩).subscheme ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ q)
    (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h (E'.get ⟨j, h_step_34832⟩) hD)
    hq₀ ((auxDef_6088 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832).boundary) h_step_17215 h_step_27952 h_step_5941
  exact of_scheme_lem_138 _ _ (aux_lem_25371 L h_step_1483) h_step_7688

end aux_sym_694

end AuxNs6572

end
