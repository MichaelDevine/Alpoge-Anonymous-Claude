import Mathlib
import Reductions.Scheme.SchemeMod8
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

namespace AuxStruct71

private theorem le_of_scheme_lem_13 {X' X : Scheme.{u}} (t : AuxStruct71 X')
    (s : AuxStruct71 X) (hlen : t.length = s.length)
    (aux_sym_4296 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (a : ℕ) :
    t.aux_sym_316 a ≤ s.aux_sym_316 a := by
  refine t.aux_le_lem_7319 (s.aux_le_lem_6592 a) ?_
  rcases s.aux_sym_4858 a with hd | hd
  · by_cases hlt : s.aux_sym_316 a < s.length
    · exact Or.inl fun hc => hd ((aux_sym_4296 _ hlt).mp hc)
    · exact Or.inr (by omega)
  · exact Or.inr (by omega)

theorem eq_of_scheme_lem_333 {X' X : Scheme.{u}} (t : AuxStruct71 X') (s : AuxStruct71 X)
    (hlen : t.length = s.length)
    (aux_sym_4296 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (a : ℕ) :
    t.aux_sym_316 a = s.aux_sym_316 a :=
  le_antisymm (le_of_scheme_lem_13 t s hlen aux_sym_4296 a)
    (le_of_scheme_lem_13 s t hlen.symm (fun i hi => (aux_sym_4296 i (by omega)).symm) a)

theorem eq_of_scheme_lem_125 {X' X : Scheme.{u}} (t : AuxStruct71 X') (s : AuxStruct71 X)
    (hlen : t.length = s.length)
    (aux_sym_4296 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (j : ℕ) :
    t.auxDef_10513 j = s.auxDef_10513 j := by
  induction j with
  | zero =>
      rw [aux_eq_lem_4528, aux_eq_lem_4528]
      exact eq_of_scheme_lem_333 t s hlen aux_sym_4296 0
  | succ j ih =>
      rw [aux_eq_lem_7242, aux_eq_lem_7242, ih]
      exact eq_of_scheme_lem_333 t s hlen aux_sym_4296 _

private theorem le_of_scheme_lem_73 {X' X : Scheme.{u}} (t : AuxStruct71 X')
    (s : AuxStruct71 X) (hlen : t.length = s.length)
    (aux_sym_4296 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) :
    t.aux_sym_10375 ≤ s.aux_sym_10375 := by
  by_contra hc
  push Not at hc
  have h1 : t.auxDef_10513 s.aux_sym_10375 < t.length := t.aux_lt_lem_726 hc
  have h2 : s.auxDef_10513 s.aux_sym_10375 = s.length := s.aux_eq_lem_4846
  have h3 := eq_of_scheme_lem_125 t s hlen aux_sym_4296 s.aux_sym_10375
  omega

theorem eq_of_scheme_lem_296 {X' X : Scheme.{u}} (t : AuxStruct71 X') (s : AuxStruct71 X)
    (hlen : t.length = s.length)
    (aux_sym_4296 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) :
    t.aux_sym_10375 = s.aux_sym_10375 :=
  le_antisymm (le_of_scheme_lem_73 t s hlen aux_sym_4296)
    (le_of_scheme_lem_73 s t hlen.symm (fun i hi => (aux_sym_4296 i (by omega)).symm))

private theorem eq_of_scheme_lem_61 {X : Scheme.{u}} (s : AuxStruct71 X) {a b : ℕ} (h : a ≤ b)
    (h' : a = b) : s.aux_decl_44 h = eqToHom (congrArg s.auxDef_136 h'.symm) := by
  subst h'
  rw [s.aux_eq_lem_12019 h, eqToHom_refl]

private theorem eq_of_scheme_lem_149 {X : Scheme.{u}} (s : AuxStruct71 X) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
    eqToHom (congrArg s.auxDef_136 hb) ≫ s.aux_decl_44 h' = s.aux_decl_44 h ≫ eqToHom (congrArg s.auxDef_136 ha) := by
  subst ha
  subst hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem eq_of_scheme_lem_383 {X : Scheme.{u}} (s : AuxStruct71 X) {a b : ℕ} (h : a = b) :
    eqToHom (congrArg s.auxDef_136 h) ≫ s.aux_sym_535 b = s.aux_sym_535 a := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

private theorem comap_eq_of_scheme_lem_31 {X : Scheme.{u}} (s : AuxStruct71 X) {a b : ℕ} (h : a = b) :
    (s.center b).comap (eqToHom (congrArg s.auxDef_136 h)) = s.center a := by
  subst h
  simp

theorem of_scheme_lem_11 {X : Scheme.{u}} (t : AuxStruct71 X)
    (h : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) : t.aux_decl_619.AuxNs202 t := by
  have hnext : ∀ a : ℕ, t.aux_sym_316 a = a := by
    intro a
    refine le_antisymm (t.aux_le_lem_7319 le_rfl ?_) (t.aux_le_lem_6592 a)
    by_cases ha : a < t.length
    · exact Or.inl (h a ha)
    · exact Or.inr (by omega)
  have h_step_33586 : ∀ j : ℕ, t.auxDef_10513 j = j := by
    intro j
    induction j with
    | zero => rw [t.aux_eq_lem_4528, hnext]
    | succ j ih => rw [t.aux_eq_lem_7242, hnext, ih]
  have h_step_822 : t.aux_decl_619.length = t.length := by
    have h2 := t.aux_eq_lem_4846
    rw [h_step_33586] at h2
    exact h2
  have h1 : (eqToIso (congrArg t.auxDef_136 (h_step_33586 0))).hom ≫ t.isoZero.hom = t.aux_decl_619.isoZero.hom := by
    rw [t.aux_eq_lem_8273, t.aux_eq_lem_2837, t.aux_eq_lem_8889,
      t.eq_of_scheme_lem_61 _ (h_step_33586 0).symm]
    rfl
  have h2 : ∀ i : ℕ, i < t.aux_decl_619.length →
      (eqToIso (congrArg t.auxDef_136 (h_step_33586 (i + 1)))).hom ≫ t.aux_sym_1013 i
        = t.aux_decl_619.aux_sym_1013 i ≫ (eqToIso (congrArg t.auxDef_136 (h_step_33586 i))).hom := by
    intro i _
    rw [t.aux_eq_lem_6892, t.aux_eq_lem_9810]
    exact t.eq_of_scheme_lem_149 (h_step_33586 i) (h_step_33586 (i + 1)) _ _
  have h3 : ∀ i : ℕ, i < t.aux_decl_619.length →
      (t.center i).comap (eqToIso (congrArg t.auxDef_136 (h_step_33586 i))).hom = t.aux_decl_619.center i := by
    intro i _
    exact t.comap_eq_of_scheme_lem_31 (h_step_33586 i)
  unfold AuxStruct71.AuxNs202
  exact ⟨h_step_822, fun i _ => eqToIso (congrArg t.auxDef_136 (h_step_33586 i)), h1, h2, h3⟩

theorem of_scheme_lem_191 {X : Scheme.{u}} (t : AuxStruct71 X) :
    t.aux_decl_619.aux_decl_619.AuxNs202 t.aux_decl_619 :=
  t.aux_decl_619.of_scheme_lem_11 (fun _ hi => t.aux_ne_lem_157 hi)

end AuxStruct71

private theorem of_scheme_lem_13 {P Y X Z X' Z' : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (hX : X = X') (aux_sym_5944 : Z = Z') {f' : X' ⟶ Z'}
    (hf : eqToHom hX ≫ f' = f ≫ eqToHom aux_sym_5944) :
    IsPullback (fst ≫ eqToHom hX) snd f' (g ≫ eqToHom aux_sym_5944) := by
  subst hX
  subst aux_sym_5944
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf ⊢
  rw [hf]
  exact h

private theorem comap_eq_of_scheme_lem_6 {X' X : Scheme.{u}} (t : AuxStruct71 X')
    (s : AuxStruct71 X) {a b : ℕ} (hab : a = b) (f : t.auxDef_136 a ⟶ s.auxDef_136 a)
    (hf : t.center a = (s.center a).comap f) :
    t.center a = (s.center b).comap (f ≫ eqToHom (congrArg s.auxDef_136 hab)) := by
  subst hab
  simp only [eqToHom_refl, Category.comp_id]
  exact hf

theorem AuxNs1146.aux_decl_619 {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g] {t : AuxStruct71 X'} {s : AuxStruct71 X}
    (h : AuxNs1146 g t s) :
    AuxNs1146 g t.aux_decl_619 s.aux_decl_619 := by
  have hiff : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤) :=
    fun i hi => h.iff_of_scheme_lem i hi
  have hlen : t.length = s.length := h.eq_of_scheme_lem_4
  have h_step_33586 : ∀ j : ℕ, t.auxDef_10513 j = s.auxDef_10513 j := AuxStruct71.eq_of_scheme_lem_125 t s hlen hiff
  have h_step_822 : t.aux_sym_10375 = s.aux_sym_10375 := AuxStruct71.eq_of_scheme_lem_296 t s hlen hiff
  unfold AuxNs1146 at h ⊢
  obtain ⟨-, σ, aux_sym_6647, aux_sym_5024, aux_sym_4296⟩ := h
  have h_step_9727 := le_of_scheme_lem_16 g t s t.length σ aux_sym_6647 aux_sym_5024
  have h_step_7145 := le_of_scheme_lem_56 t s t.length σ aux_sym_5024
  have h1 : (σ (t.auxDef_10513 0) (t.aux_le_lem_648 (Nat.zero_le _)) ≫
        eqToHom (congrArg s.auxDef_136 (h_step_33586 0))) ≫ s.aux_decl_619.isoZero.hom
      = t.aux_decl_619.isoZero.hom ≫ g := by
    rw [s.aux_eq_lem_8273, t.aux_eq_lem_8273, s.aux_eq_lem_2837, t.aux_eq_lem_2837,
      Category.assoc, AuxStruct71.eq_of_scheme_lem_383 s (h_step_33586 0)]
    exact (h_step_9727 (t.auxDef_10513 0) (t.aux_le_lem_648 (Nat.zero_le _))).w
  have h2 : ∀ j : ℕ, ∀ hj : j < t.aux_decl_619.length,
      IsPullback
        (σ (t.auxDef_10513 (j + 1)) (t.aux_le_lem_648 hj) ≫
          eqToHom (congrArg s.auxDef_136 (h_step_33586 (j + 1))))
        (t.aux_decl_619.aux_sym_1013 j) (s.aux_decl_619.aux_sym_1013 j)
        (σ (t.auxDef_10513 j) (t.aux_le_lem_648 (le_of_lt hj)) ≫
          eqToHom (congrArg s.auxDef_136 (h_step_33586 j))) := by
    intro j hj
    rw [t.aux_eq_lem_6892, s.aux_eq_lem_6892]
    exact of_scheme_lem_13
      (h_step_7145 (t.auxDef_10513 j) (t.auxDef_10513 (j + 1)) (t.aux_mono_lem_88 (Nat.le_succ j))
        (t.aux_le_lem_648 hj))
      (congrArg s.auxDef_136 (h_step_33586 (j + 1))) (congrArg s.auxDef_136 (h_step_33586 j))
      (AuxStruct71.eq_of_scheme_lem_149 s (h_step_33586 j) (h_step_33586 (j + 1))
        (t.aux_mono_lem_88 (Nat.le_succ j)) (s.aux_mono_lem_88 (Nat.le_succ j)))
  have h3 : ∀ j : ℕ, ∀ hj : j < t.aux_decl_619.length,
      t.aux_decl_619.center j = (s.aux_decl_619.center j).comap
        (σ (t.auxDef_10513 j) (t.aux_le_lem_648 (le_of_lt hj)) ≫
          eqToHom (congrArg s.auxDef_136 (h_step_33586 j))) := by
    intro j hj
    exact comap_eq_of_scheme_lem_6 t s (h_step_33586 j)
      (σ (t.auxDef_10513 j) (t.aux_le_lem_648 (le_of_lt hj)))
      (aux_sym_4296 (t.auxDef_10513 j) (t.aux_lt_lem_726 hj))
  exact ⟨h_step_822, fun j hj => σ (t.auxDef_10513 j) (t.aux_le_lem_648 hj) ≫
    eqToHom (congrArg s.auxDef_136 (h_step_33586 j)), h1, h2, h3⟩

private theorem of_scheme_lem_149 {X : Scheme.{u}} {B B' : AuxStruct71 X}
    (h : B.AuxNs202 B') : AuxNs1146 (𝟙 X) B B' := by
  unfold AuxStruct71.AuxNs202 at h
  unfold AuxNs1146
  obtain ⟨hlen, e, aux_sym_6647, aux_sym_5024, aux_sym_4296⟩ := h
  refine ⟨hlen, fun i hi => (e i hi).hom, ?_, ?_, ?_⟩
  · rw [Category.comp_id]
    exact aux_sym_6647
  · intro i hi
    exact IsPullback.of_horiz_isIso ⟨aux_sym_5024 i hi⟩
  · intro i hi
    exact (aux_sym_4296 i hi).symm

theorem AuxStruct71.AuxNs202.aux_decl_619 {X : Scheme.{u}} {t₁ t₂ : AuxStruct71 X}
    (h : t₁.AuxNs202 t₂) : t₁.aux_decl_619.AuxNs202 t₂.aux_decl_619 :=
  ((of_scheme_lem_149 h).aux_decl_619).aux_lem_392
    (of_scheme_lem_149 (AuxStruct71.of_scheme_lem_83 t₂.aux_decl_619))

end AuxNs6572
