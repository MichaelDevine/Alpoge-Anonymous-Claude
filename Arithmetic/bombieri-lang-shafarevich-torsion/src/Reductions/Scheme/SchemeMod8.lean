import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace AuxNs6572

namespace AuxStruct71

variable {X : Scheme.{u}}

private theorem aux_lem_18105 (s : AuxStruct71 X) {i : ℕ} (h : i ≤ i) :
    IsIso (s.aux_decl_44 h) := by
  have he : (homOfLE h : i ⟶ i).op = 𝟙 (Opposite.op i) := rfl
  have aux_sym_8526 : s.aux_decl_44 h = 𝟙 (s.auxDef_136 i) := by
    rw [AuxStruct71.aux_eq_lem_11837, he]
    exact s.aux_sym_8097.map_id (Opposite.op i)
  rw [aux_sym_8526]
  infer_instance

theorem aux_lem_18436 (s : AuxStruct71 X) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ s.length) (h : ∀ i, a ≤ i → i < b → s.center i = ⊤) :
    IsIso (s.aux_decl_44 hab) := by
  revert hb h
  induction b, hab using Nat.le_induction with
  | base =>
    intro _ _
    exact aux_lem_18105 s _
  | succ b hab ih =>
    intro hb h
    have hbl : b ≤ s.length := le_trans (Nat.le_succ b) hb
    have hlt : b < s.length := lt_of_lt_of_le (Nat.lt_succ_self b) hb
    have aux_sym_4296 : s.center b = ⊤ := h b hab (Nat.lt_succ_self b)
    have : IsIso (s.aux_decl_44 hab) :=
      ih hbl fun i hi hib => h i hi (Nat.lt_succ_of_lt hib)
    have hB : AuxNs5124 (s.aux_sym_1013 b) (s.center b) := s.aux_lem_28122 b hlt
    rw [aux_sym_4296] at hB
    have : IsIso (s.aux_decl_44 (Nat.le_succ b)) := by
      have h4 := hB.of_scheme_sheaf_lem_145
      rw [s.aux_eq_lem_9810 b] at h4
      exact h4
    have h3 : IsIso (s.aux_decl_44 (Nat.le_succ b) ≫ s.aux_decl_44 hab) := inferInstance
    rw [s.aux_eq_lem_9867 hab (Nat.le_succ b)] at h3
    exact h3

theorem aux_le_lem_9629 (s : AuxStruct71 X) (a : ℕ) :
    ∃ i, a ≤ i ∧ (s.center i ≠ ⊤ ∨ s.length ≤ i) :=
  ⟨max a s.length, le_max_left _ _, Or.inr (le_max_right _ _)⟩

noncomputable def aux_sym_316 (s : AuxStruct71 X) (a : ℕ) : ℕ :=
  @Nat.find _ (fun _ => Classical.propDecidable _) (s.aux_le_lem_9629 a)

theorem aux_le_lem_2613 (s : AuxStruct71 X) (a : ℕ) :
    a ≤ s.aux_sym_316 a ∧ (s.center (s.aux_sym_316 a) ≠ ⊤ ∨ s.length ≤ s.aux_sym_316 a) :=
  @Nat.find_spec _ (fun _ => Classical.propDecidable _) (s.aux_le_lem_9629 a)

theorem aux_le_lem_6592 (s : AuxStruct71 X) (a : ℕ) : a ≤ s.aux_sym_316 a :=
  (s.aux_le_lem_2613 a).1

theorem aux_sym_4858 (s : AuxStruct71 X) (a : ℕ) :
    s.center (s.aux_sym_316 a) ≠ ⊤ ∨ s.length ≤ s.aux_sym_316 a :=
  (s.aux_le_lem_2613 a).2

theorem aux_le_lem_7319 (s : AuxStruct71 X) {a i : ℕ} (hi : a ≤ i)
    (h : s.center i ≠ ⊤ ∨ s.length ≤ i) : s.aux_sym_316 a ≤ i :=
  @Nat.find_min' _ (fun _ => Classical.propDecidable _) (s.aux_le_lem_9629 a) i ⟨hi, h⟩

theorem aux_le_lem_8620 (s : AuxStruct71 X) {a : ℕ} (h : a ≤ s.length) :
    s.aux_sym_316 a ≤ s.length :=
  s.aux_le_lem_7319 h (Or.inr le_rfl)

theorem aux_eq_lem_5063 (s : AuxStruct71 X) {a i : ℕ} (hai : a ≤ i)
    (h : i < s.aux_sym_316 a) : s.center i = ⊤ := by
  by_contra hc
  exact absurd (s.aux_le_lem_7319 hai (Or.inl hc)) (not_le.mpr h)

noncomputable def auxDef_10513 (s : AuxStruct71 X) (j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (s.aux_sym_316 0) (fun _ ih => s.aux_sym_316 (ih + 1)) j

@[simp] theorem aux_eq_lem_4528 (s : AuxStruct71 X) : s.auxDef_10513 0 = s.aux_sym_316 0 := rfl

@[simp] theorem aux_eq_lem_7242 (s : AuxStruct71 X) (j : ℕ) :
    s.auxDef_10513 (j + 1) = s.aux_sym_316 (s.auxDef_10513 j + 1) := rfl

theorem aux_lt_lem_89 (s : AuxStruct71 X) (j : ℕ) : s.auxDef_10513 j < s.auxDef_10513 (j + 1) := by
  have h := s.aux_le_lem_6592 (s.auxDef_10513 j + 1)
  rw [aux_eq_lem_7242]
  exact h

theorem aux_le_lem_7019 (s : AuxStruct71 X) (j : ℕ) :
    s.auxDef_10513 j + 1 ≤ s.auxDef_10513 (j + 1) :=
  s.aux_lt_lem_89 j

theorem aux_lem_11123 (s : AuxStruct71 X) : StrictMono s.auxDef_10513 :=
  strictMono_nat_of_lt_succ s.aux_lt_lem_89

theorem aux_mono_lem_88 (s : AuxStruct71 X) : Monotone s.auxDef_10513 :=
  s.aux_lem_11123.monotone

theorem aux_le_lem_997 (s : AuxStruct71 X) (j : ℕ) : j ≤ s.auxDef_10513 j :=
  s.aux_lem_11123.le_apply

theorem aux_sym_3691 (s : AuxStruct71 X) (j : ℕ) :
    s.center (s.auxDef_10513 j) ≠ ⊤ ∨ s.length ≤ s.auxDef_10513 j := by
  cases j with
  | zero => exact s.aux_sym_4858 0
  | succ j => exact s.aux_sym_4858 (s.auxDef_10513 j + 1)

theorem aux_eq_lem_5574 (s : AuxStruct71 X) {i : ℕ} (h : i < s.auxDef_10513 0) :
    s.center i = ⊤ :=
  s.aux_eq_lem_5063 (Nat.zero_le i) h

theorem aux_eq_lem_7593 (s : AuxStruct71 X) {i j : ℕ} (h1 : s.auxDef_10513 j < i)
    (h2 : i < s.auxDef_10513 (j + 1)) : s.center i = ⊤ :=
  s.aux_eq_lem_5063 h1 h2

theorem aux_le_lem_547 (s : AuxStruct71 X) : ∃ j, s.length ≤ s.auxDef_10513 j :=
  ⟨s.length, s.aux_le_lem_997 s.length⟩

noncomputable def aux_sym_10375 (s : AuxStruct71 X) : ℕ :=
  @Nat.find _ (fun _ => Classical.propDecidable _) s.aux_le_lem_547

theorem aux_le_lem_4497 (s : AuxStruct71 X) :
    s.length ≤ s.auxDef_10513 s.aux_sym_10375 :=
  @Nat.find_spec _ (fun _ => Classical.propDecidable _) s.aux_le_lem_547

private theorem aux_le_lem_8700 (s : AuxStruct71 X) (j : ℕ)
    (h : ∀ i, i < j → s.auxDef_10513 i < s.length) : s.auxDef_10513 j ≤ s.length := by
  cases j with
  | zero =>
      show s.aux_sym_316 0 ≤ s.length
      exact s.aux_le_lem_8620 (Nat.zero_le _)
  | succ j =>
      have hj : s.auxDef_10513 j < s.length := h j (Nat.lt_succ_self j)
      show s.aux_sym_316 (s.auxDef_10513 j + 1) ≤ s.length
      exact s.aux_le_lem_8620 hj

theorem aux_eq_lem_4846 (s : AuxStruct71 X) : s.auxDef_10513 s.aux_sym_10375 = s.length := by
  refine le_antisymm (aux_le_lem_8700 s s.aux_sym_10375 ?_)
    s.aux_le_lem_4497
  intro i hi
  have aux_sym_2099 := @Nat.find_min _ (fun _ => Classical.propDecidable _)
    s.aux_le_lem_547 i hi
  exact not_le.mp aux_sym_2099

theorem aux_lt_lem_726 (s : AuxStruct71 X) {j : ℕ} (h : j < s.aux_sym_10375) :
    s.auxDef_10513 j < s.length := by
  have h' : ¬ (s.length ≤ s.auxDef_10513 j) :=
    @Nat.find_min _ (fun _ => Classical.propDecidable _) s.aux_le_lem_547 j h
  exact not_le.mp h'

theorem aux_le_lem_648 (s : AuxStruct71 X) {j : ℕ} (h : j ≤ s.aux_sym_10375) :
    s.auxDef_10513 j ≤ s.length := by
  cases j with
  | zero => exact s.aux_le_lem_8620 (Nat.zero_le _)
  | succ i =>
    have hi : i < s.aux_sym_10375 := lt_of_lt_of_le (Nat.lt_succ_self i) h
    have hlt : s.auxDef_10513 i + 1 ≤ s.length := s.aux_lt_lem_726 hi
    exact s.aux_le_lem_8620 hlt

theorem aux_ne_lem_16 (s : AuxStruct71 X) {j : ℕ} (h : j < s.aux_sym_10375) :
    s.center (s.auxDef_10513 j) ≠ ⊤ := by
  rcases s.aux_sym_3691 j with hc | hc
  · exact hc
  · exact absurd hc (not_le.mpr (s.aux_lt_lem_726 h))

theorem aux_lem_22281 (s : AuxStruct71 X) :
    IsIso (s.aux_decl_44 (Nat.zero_le (s.auxDef_10513 0))) := by
  refine s.aux_lem_18436 (Nat.zero_le (s.auxDef_10513 0)) ?_ ?_
  · exact s.aux_le_lem_8620 (Nat.zero_le _)
  · intro i _ hi
    exact s.aux_eq_lem_5574 hi

theorem aux_lem_2750 (s : AuxStruct71 X) {j : ℕ} (h : j < s.aux_sym_10375) :
    IsIso (s.aux_decl_44 (s.aux_le_lem_7019 j)) := by
  refine s.aux_lem_18436 (s.aux_le_lem_7019 j)
    (s.aux_le_lem_648 (Nat.succ_le_of_lt h)) ?_
  intro i hi hib
  exact s.aux_eq_lem_7593 (Nat.lt_of_succ_le hi) hib

noncomputable def auxDef_13591 (s : AuxStruct71 X) : s.auxDef_136 (s.auxDef_10513 0) ≅ X :=
  haveI : IsIso (s.aux_decl_44 (Nat.zero_le (s.auxDef_10513 0))) := s.aux_lem_22281
  (asIso (s.aux_decl_44 (Nat.zero_le (s.auxDef_10513 0)))).trans s.isoZero

theorem aux_eq_lem_2837 (s : AuxStruct71 X) :
    s.auxDef_13591.hom = s.aux_sym_535 (s.auxDef_10513 0) := by
  rw [aux_eq_lem_8889]
  rfl

noncomputable def schemeDef_76 (s : AuxStruct71 X) : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Monotone.functor s.aux_mono_lem_88).op ⋙ s.aux_sym_8097

private theorem aux_lem_8088 (s : AuxStruct71 X) (i : ℕ) (hi : i < s.aux_sym_10375) :
    AuxNs5124 (s.schemeDef_76.map (homOfLE (Nat.le_succ i)).op) (s.center (s.auxDef_10513 i)) := by
  have : IsIso (s.aux_decl_44 (s.aux_le_lem_7019 i)) := s.aux_lem_2750 hi
  have hB : AuxNs5124 (s.aux_sym_1013 (s.auxDef_10513 i)) (s.center (s.auxDef_10513 i)) :=
    s.aux_lem_28122 (s.auxDef_10513 i) (s.aux_lt_lem_726 hi)
  have hcomp := hB.of_scheme_lem_190 (asIso (s.aux_decl_44 (s.aux_le_lem_7019 i)))
  have heq : (asIso (s.aux_decl_44 (s.aux_le_lem_7019 i))).hom ≫ s.aux_sym_1013 (s.auxDef_10513 i)
      = s.aux_decl_44 (s.aux_mono_lem_88 (Nat.le_succ i)) := by
    rw [AuxStruct71.aux_eq_lem_9810]
    exact s.aux_eq_lem_9867 (Nat.le_succ (s.auxDef_10513 i)) (s.aux_le_lem_7019 i)
  rw [heq] at hcomp
  show AuxNs5124 (s.aux_decl_44 (s.aux_mono_lem_88 (Nat.le_succ i))) (s.center (s.auxDef_10513 i))
  exact hcomp

noncomputable def aux_decl_619 (s : AuxStruct71 X) : AuxStruct71 X where
  length := s.aux_sym_10375
  aux_sym_8097 := s.schemeDef_76
  isoZero := s.auxDef_13591
  center := fun j => s.center (s.auxDef_10513 j)
  fld_1324 := s.aux_lem_8088

@[simp] theorem aux_eq_lem_2732 (s : AuxStruct71 X) : s.aux_decl_619.length = s.aux_sym_10375 := rfl

@[simp] theorem aux_eq_lem_6791 (s : AuxStruct71 X) (j : ℕ) :
    s.aux_decl_619.auxDef_136 j = s.auxDef_136 (s.auxDef_10513 j) := rfl

@[simp] theorem aux_eq_lem_8744 (s : AuxStruct71 X) (j : ℕ) :
    s.aux_decl_619.center j = s.center (s.auxDef_10513 j) := rfl

theorem aux_eq_lem_8273 (s : AuxStruct71 X) : s.aux_decl_619.isoZero = s.auxDef_13591 := rfl

theorem aux_eq_lem_8711 (s : AuxStruct71 X) {j j' : ℕ} (h : j ≤ j') :
    s.aux_decl_619.aux_decl_44 h = s.aux_decl_44 (s.aux_mono_lem_88 h) := by
  rw [AuxStruct71.aux_eq_lem_11837, AuxStruct71.aux_eq_lem_11837]
  rfl

theorem aux_eq_lem_6892 (s : AuxStruct71 X) (j : ℕ) :
    s.aux_decl_619.aux_sym_1013 j = s.aux_decl_44 (s.aux_mono_lem_88 (Nat.le_succ j)) := by
  rw [AuxStruct71.aux_eq_lem_9810, aux_eq_lem_8711]

theorem aux_ne_lem_157 (s : AuxStruct71 X) {j : ℕ} (h : j < s.aux_decl_619.length) :
    s.aux_decl_619.center j ≠ ⊤ := by
  exact s.aux_ne_lem_16 h

theorem aux_eq_lem_10207 (s : AuxStruct71 X) : s.aux_decl_619.top = s.top :=
  congrArg s.auxDef_136 s.aux_eq_lem_4846

private theorem aux_eq_lem_4924 (s : AuxStruct71 X) {a b : ℕ} (h : a = b) :
    s.aux_sym_535 a = eqToHom (congrArg s.auxDef_136 h) ≫ s.aux_sym_535 b := by
  subst h
  simp

theorem aux_eq_lem_16139 (s : AuxStruct71 X) (j : ℕ) :
    s.aux_decl_619.aux_sym_535 j = s.aux_sym_535 (s.auxDef_10513 j) := by
  have h0 : s.aux_decl_619.isoZero.hom = s.aux_sym_535 (s.auxDef_10513 0) := s.aux_eq_lem_2837
  rw [aux_eq_lem_8889, aux_eq_lem_8711, h0]
  exact s.aux_eq_lem_4611 _

theorem aux_eq_lem_5019 (s : AuxStruct71 X) :
    s.aux_decl_619.auxDef_109 = eqToHom s.aux_eq_lem_10207 ≫ s.auxDef_109 := by
  have h0 : s.aux_decl_619.isoZero.hom = s.aux_sym_535 (s.auxDef_10513 0) := s.aux_eq_lem_2837
  have h1 : s.aux_decl_619.auxDef_109 = s.aux_sym_535 (s.auxDef_10513 s.aux_decl_619.length) := by
    rw [aux_eq_lem_7528, aux_eq_lem_8889, aux_eq_lem_8711, h0]
    exact s.aux_eq_lem_4611 _
  rw [h1, aux_eq_lem_7528]
  exact aux_eq_lem_4924 s s.aux_eq_lem_4846

theorem aux_eq_lem_14446 (s : AuxStruct71 X) :
    s.aux_decl_619.auxDef_109 = s.aux_sym_535 (s.auxDef_10513 s.aux_sym_10375) := by
  rw [aux_eq_lem_7528]
  exact s.aux_eq_lem_16139 _

theorem aux_eq_lem_12053 (s : AuxStruct71 X) :
    eqToHom s.aux_eq_lem_10207.symm ≫ s.aux_decl_619.auxDef_109 = s.auxDef_109 := by
  rw [aux_eq_lem_5019, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem aux_lem_31622 (s : AuxStruct71 X) {S : Set X} (h : s.auxDef_8758 S) :
    s.aux_decl_619.auxDef_8758 S := by
  intro j hj x hx
  have hx' : x ∈ (s.center (s.auxDef_10513 j)).support := hx
  have h2 := h (s.auxDef_10513 j) (s.aux_lt_lem_726 hj) x hx'
  rw [aux_eq_lem_16139]
  exact h2

end AuxStruct71

end AuxNs6572
