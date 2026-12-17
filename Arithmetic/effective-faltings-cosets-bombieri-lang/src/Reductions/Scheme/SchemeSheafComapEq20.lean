import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace AuxNs6572

namespace AuxStruct71

variable {X : Scheme.{u}}

theorem eq_of_scheme_lem_443 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i : ℕ} (h : i ≤ i) :
    s.schemeDef_5 φ h = 𝟙 (pullback φ (s.aux_sym_535 i)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.eq_of_scheme_lem_6, Category.id_comp]
  · rw [s.eq_of_scheme_lem_5, s.aux_eq_lem_14093, Category.comp_id, Category.id_comp]

theorem eq_of_scheme_lem_124 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i j l : ℕ}
    (hij : i ≤ j) (hjl : j ≤ l) :
    s.schemeDef_5 φ hjl ≫ s.schemeDef_5 φ hij = s.schemeDef_5 φ (hij.trans hjl) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, s.eq_of_scheme_lem_6, s.eq_of_scheme_lem_6, s.eq_of_scheme_lem_6]
  · rw [Category.assoc, s.eq_of_scheme_lem_5, ← Category.assoc, s.eq_of_scheme_lem_5, Category.assoc,
      s.aux_eq_lem_9867, s.eq_of_scheme_lem_5]

private theorem le_of_scheme_lem_27 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) (n : ℕ) :
    ∀ (k : ℕ) (h : n ≤ n + k),
      (∀ m, n ≤ m → m < n + k → IsIso (s.schemeDef_5 φ (Nat.le_succ m))) →
      IsIso (s.schemeDef_5 φ h) := by
  intro k
  induction k with
  | zero =>
      intro h _
      have aux_sym_8526 : s.schemeDef_5 φ h = 𝟙 (pullback φ (s.aux_sym_535 n)) := s.eq_of_scheme_lem_443 φ h
      rw [aux_sym_8526]
      infer_instance
  | succ k ih =>
      intro h aux_sym_5024
      have h1 : IsIso (s.schemeDef_5 φ (Nat.le_add_right n k)) :=
        ih (Nat.le_add_right n k) (fun m hm aux_sym_1068 => aux_sym_5024 m hm (by omega))
      have h2 : IsIso (s.schemeDef_5 φ (Nat.le_succ (n + k))) :=
        aux_sym_5024 (n + k) (Nat.le_add_right n k) (by omega)
      have key : IsIso (s.schemeDef_5 φ (Nat.le_succ (n + k)) ≫
          s.schemeDef_5 φ (Nat.le_add_right n k)) := inferInstance
      rw [s.eq_of_scheme_lem_124 φ (Nat.le_add_right n k) (Nat.le_succ (n + k))] at key
      exact key

theorem of_scheme_lem_47 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {n n' : ℕ}
    (h : n ≤ n') (aux_sym_5024 : ∀ m, n ≤ m → m < n' → IsIso (s.schemeDef_5 φ (Nat.le_succ m))) :
    IsIso (s.schemeDef_5 φ h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact le_of_scheme_lem_27 s φ n k h aux_sym_5024

end AuxStruct71

private theorem eq_of_scheme_sheaf_lem_318 {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : ∀ x : X, x ∉ I.support) : I = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  ext x
  simp [h x]

private theorem of_scheme_lem_60 {P Z A A' : Scheme.{u}} (f : A' ⟶ A) (h : Z ⟶ A)
    (ε : P ≅ pullback f h) {a : P ⟶ Z} {b : P ⟶ A'}
    (ha : ε.hom ≫ pullback.snd f h = a) (hb : ε.hom ≫ pullback.fst f h = b) :
    IsPullback a b h f := by
  refine (IsPullback.of_iso_pullback ⟨?_⟩ ε hb ha).flip
  rw [← ha, ← hb, Category.assoc, Category.assoc, pullback.condition]

theorem AuxNs3978.scheme_comap_le_lem_2 {A A' : Scheme.{u}} (f : A' ⟶ A)
    [AlgebraicGeometry.Flat f] {t' : AuxStruct71 A'} {t : AuxStruct71 A}
    (hpb : AuxNs3978 f t' t) :
    ∃ (σ : ℕ → ℕ) (g : ∀ j, j ≤ t'.length → (t'.auxDef_136 j ⟶ t.auxDef_136 (σ j))),
      (∀ j, j < t'.length → σ j < t.length) ∧
      (∀ j, j < t'.length → σ j < σ (j + 1)) ∧
      σ t'.length = t.length ∧
      (∀ (j : ℕ) (hj : j ≤ t'.length),
        IsPullback (g j hj) (t'.aux_sym_535 j) (t.aux_sym_535 (σ j)) f) ∧
      (∀ (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i ≤ σ j),
        (∀ m, i ≤ m → m < σ j → ∀ j', j' < t'.length → σ j' ≠ m) →
        IsPullback (g j hj ≫ t.aux_decl_44 hi) (t'.aux_sym_535 j) (t.aux_sym_535 i) f) ∧
      (∀ (j : ℕ) (hj : j < t'.length) (hσ : σ j + 1 ≤ σ (j + 1)),
        IsPullback (g (j + 1) (Nat.succ_le_of_lt hj) ≫ t.aux_decl_44 hσ) (t'.aux_sym_1013 j)
          (t.aux_sym_1013 (σ j)) (g j (Nat.le_of_lt hj))) ∧
      (∀ (j : ℕ) (hj : j < t'.length),
        t'.center j = (t.center (σ j)).comap (g j (Nat.le_of_lt hj))) ∧
      (∀ i, i < t.length → (∀ j, j < t'.length → σ j ≠ i) →
        ∀ (P : Scheme.{u}) (q : P ⟶ t.auxDef_136 i) (p : P ⟶ A'),
          IsPullback q p (t.aux_sym_535 i) f → (t.center i).comap q = ⊤) := by
  obtain ⟨r, e, h_step_32803, h_step_5286, h_step_33182, hsupp, hfst, aux_sym_3522, aux_sym_4296⟩ := hpb
  have hmono : ∀ i j : ℕ, j ≤ t'.length → i ≤ j → r i ≤ r j := by
    intro i j hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (h_step_5286 i j hj hlt).le
  have h_step_48368 : ∀ j : ℕ, j ≤ t'.length → r j ≤ t.length := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact le_of_eq h_step_33182
    · exact (h_step_32803 j hlt).le
  have htop : ∀ m : ℕ, m < t.length → (∀ j', j' < t'.length → r j' ≠ m) →
      (t.center m).comap (pullback.snd f (t.aux_sym_535 m)) = ⊤ := by
    intro m hm h_step_33004
    refine eq_of_scheme_sheaf_lem_318 _ ?_
    intro x hx
    obtain ⟨j', hj', h_step_39346⟩ := (hsupp m hm).mp ⟨x, hx⟩
    exact h_step_33004 j' hj' h_step_39346
  have hiso : ∀ m : ℕ, m < t.length → (∀ j', j' < t'.length → r j' ≠ m) →
      IsIso (t.schemeDef_5 f (Nat.le_succ m)) := by
    intro m hm h_step_33004
    have hb := (t.schemeComapDef_4 f).aux_lem_28122 m hm
    rw [AuxStruct71.eq_of_scheme_lem_121, AuxStruct71.comap_eq_of_scheme_lem_23,
      htop m hm h_step_33004] at hb
    exact hb.of_scheme_sheaf_lem_145
  have hD : ∀ (j : ℕ) (hj : j ≤ t'.length),
      IsPullback ((e j hj).hom ≫ pullback.snd f (t.aux_sym_535 (r j))) (t'.aux_sym_535 j)
        (t.aux_sym_535 (r j)) f := fun j hj =>
    of_scheme_lem_60 f (t.aux_sym_535 (r j)) (e j hj) rfl (hfst j hj)
  have hE : ∀ (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i ≤ r j),
      (∀ m, i ≤ m → m < r j → ∀ j', j' < t'.length → r j' ≠ m) →
      IsPullback (((e j hj).hom ≫ pullback.snd f (t.aux_sym_535 (r j))) ≫ t.aux_decl_44 hi)
        (t'.aux_sym_535 j) (t.aux_sym_535 i) f := by
    intro j hj i hi h_step_33004
    have h_step_42482 : IsIso (t.schemeDef_5 f hi) := by
      refine AuxStruct71.of_scheme_lem_47 t f hi ?_
      intro m aux_sym_6739 h_step_47602
      exact hiso m (lt_of_lt_of_le h_step_47602 (h_step_48368 j hj)) (fun j' hj' => h_step_33004 m aux_sym_6739 h_step_47602 j' hj')
    refine of_scheme_lem_60 f (t.aux_sym_535 i) ((e j hj) ≪≫ asIso (t.schemeDef_5 f hi)) ?_ ?_
    · show ((e j hj).hom ≫ t.schemeDef_5 f hi) ≫ pullback.snd f (t.aux_sym_535 i) = _
      rw [Category.assoc, t.eq_of_scheme_lem_5, ← Category.assoc]
    · show ((e j hj).hom ≫ t.schemeDef_5 f hi) ≫ pullback.fst f (t.aux_sym_535 i) = _
      rw [Category.assoc, t.eq_of_scheme_lem_6]
      exact hfst j hj
  have hF : ∀ (j : ℕ) (hj : j < t'.length) (h_step_7331 : r j + 1 ≤ r (j + 1)),
      IsPullback
        (((e (j + 1) (Nat.succ_le_of_lt hj)).hom ≫ pullback.snd f (t.aux_sym_535 (r (j + 1))))
          ≫ t.aux_decl_44 h_step_7331)
        (t'.aux_sym_1013 j) (t.aux_sym_1013 (r j))
        ((e j (Nat.le_of_lt hj)).hom ≫ pullback.snd f (t.aux_sym_535 (r j))) := by
    intro j hj h_step_7331
    have h_step_33004 : ∀ m, r j + 1 ≤ m → m < r (j + 1) → ∀ j', j' < t'.length → r j' ≠ m := by
      intro m hm1 aux_sym_3668 j' hj' h_step_39346
      rcases Nat.lt_or_ge j j' with hlt | hle
      · have h1 := hmono (j + 1) j' (le_of_lt hj') (Nat.succ_le_of_lt hlt)
        omega
      · have h1 := hmono j' j (le_of_lt hj) hle
        omega
    have s0 := hE (j + 1) (Nat.succ_le_of_lt hj) (r j + 1) h_step_7331 h_step_33004
    rw [t'.aux_eq_lem_14680 j, t.aux_eq_lem_14680 (r j)] at s0
    have h_step_7145 : t.aux_decl_44 h_step_7331 ≫ t.aux_sym_1013 (r j) = t.aux_decl_44 ((Nat.le_succ (r j)).trans h_step_7331) :=
      t.aux_eq_lem_9867 (Nat.le_succ (r j)) h_step_7331
    have hp : (((e (j + 1) (Nat.succ_le_of_lt hj)).hom ≫
          pullback.snd f (t.aux_sym_535 (r (j + 1)))) ≫ t.aux_decl_44 h_step_7331) ≫ t.aux_sym_1013 (r j)
        = t'.aux_sym_1013 j ≫ ((e j (Nat.le_of_lt hj)).hom ≫
          pullback.snd f (t.aux_sym_535 (r j))) := by
      simp only [Category.assoc]
      rw [h_step_7145, ← Category.assoc (t'.aux_sym_1013 j),
        aux_sym_3522 j hj ((Nat.le_succ (r j)).trans h_step_7331), Category.assoc, t.eq_of_scheme_lem_5]
    exact IsPullback.of_bot s0 hp (hD j (Nat.le_of_lt hj))
  have hH : ∀ i, i < t.length → (∀ j, j < t'.length → r j ≠ i) →
      ∀ (P : Scheme.{u}) (q : P ⟶ t.auxDef_136 i) (p : P ⟶ A'),
        IsPullback q p (t.aux_sym_535 i) f → (t.center i).comap q = ⊤ := by
    intro i hi h_step_33004 P q p hsq
    have hw : p ≫ f = q ≫ t.aux_sym_535 i := hsq.w.symm
    let u : P ⟶ pullback f (t.aux_sym_535 i) := pullback.lift p q hw
    have hu2 : u ≫ pullback.snd f (t.aux_sym_535 i) = q := pullback.lift_snd _ _ _
    have hcomp : (t.center i).comap q
        = ((t.center i).comap (pullback.snd f (t.aux_sym_535 i))).comap u := by
      rw [← hu2]
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hcomp, htop i hi h_step_33004]
    exact Scheme.IdealSheafData.comap_top u
  exact ⟨r, fun j hj => (e j hj).hom ≫ pullback.snd f (t.aux_sym_535 (r j)),
    h_step_32803, fun j hj => h_step_5286 j (j + 1) hj (Nat.lt_succ_self j), h_step_33182, hD, hE, hF, aux_sym_4296, hH⟩

end AuxNs6572
