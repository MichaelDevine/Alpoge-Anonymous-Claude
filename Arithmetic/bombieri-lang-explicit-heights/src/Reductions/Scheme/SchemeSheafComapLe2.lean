import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace AuxNs6572

private theorem aux_le_lem_1088 (L L' : ℕ) (r : ℕ → ℕ)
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
      have aux_sym_5024 := h2 n (n + 1) hn (Nat.lt_succ_self n)
      have h_step_22851 := ih (Nat.le_of_succ_le hn)
      omega
  have key : ∀ i, (∀ j, j < i → j ≤ L' → r j ≤ j) → i ≤ L' → r i ≤ i := by
    intro i ih hi
    by_contra hcon
    have hlt : i < r i := by omega
    have hle : r i ≤ L := by
      rcases Nat.lt_or_ge i L' with hc | hc
      · exact le_of_lt (h1 i hc)
      · have h_step_12015 : i = L' := le_antisymm hi hc
        subst h_step_12015
        exact le_of_eq h3
    obtain ⟨j, h_step_316, hrj⟩ := hsurj i (by omega)
    have h_step_3397 : j ≤ r j := hA j (le_of_lt h_step_316)
    rcases Nat.lt_or_ge j i with hji | hji
    · have hij := ih j hji (le_of_lt h_step_316)
      omega
    · have h_step_12015 : j = i := by omega
      subst h_step_12015
      omega
  have hB' : ∀ n i, i ≤ n → i ≤ L' → r i ≤ i := by
    intro n
    induction n with
    | zero =>
      intro i hi h_step_52682
      exact key i (fun j hj _ => by omega) h_step_52682
    | succ n ih =>
      intro i hi h_step_52682
      exact key i (fun j _ h_step_316 => ih j (by omega) h_step_316) h_step_52682
  intro i hi
  exact le_antisymm (hB' i i le_rfl hi) (hA i hi)

private theorem of_scheme_lem_225 {X X' : Scheme.{u}} (s : AuxStruct71 X)
    (φ : X' ⟶ X) (i j j' : ℕ) (hj : j = i) (hj' : j' = i + 1) (hjj' : j ≤ j')
    (hij : i ≤ j) (hij' : i + 1 ≤ j') :
    IsPullback (pullback.snd φ (s.aux_sym_535 j') ≫ s.aux_decl_44 hij')
      (s.schemeDef_5 φ hjj') (s.aux_sym_1013 i)
      (pullback.snd φ (s.aux_sym_535 j) ≫ s.aux_decl_44 hij) := by
  subst hj
  subst hj'
  simp only [AuxStruct71.aux_eq_lem_14093, Category.comp_id]
  exact s.of_scheme_lem_299 φ _

private theorem comap_eq_of_scheme_lem_42 {X W V : Scheme.{u}} (s : AuxStruct71 X) {i j : ℕ}
    (hij : i ≤ j) (hji : j = i) (f : W ⟶ V) (g : V ⟶ s.auxDef_136 j) :
    (s.center j).comap (f ≫ g) = (s.center i).comap (f ≫ g ≫ s.aux_decl_44 hij) := by
  subst hji
  rw [AuxStruct71.aux_eq_lem_14093, Category.comp_id]

private theorem nonempty_of_scheme_sheaf_lem_3 {Y : Scheme.{u}} (I : Y.IdealSheafData) (h : I ≠ ⊤) :
    ((I.support : Set ↥Y)).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro he
  apply h
  have hbot : I.support = ⊥ := SetLike.ext' (by rw [he]; rfl)
  exact (Scheme.IdealSheafData.support_eq_bot_iff I).mp hbot

theorem comap_lt_of_scheme_lem_4 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : AuxStruct71 X)
    (aux_sym_8036 : ∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.auxDef_136 i))).Nonempty)
    (h_step_4819 : ∀ i : ℕ, i < s.length → ∀ x ∈ ((s.center i).support : Set ↥(s.auxDef_136 i)),
      (s.aux_sym_535 i).base x ∈ Set.range (⇑φ.base)) :
    ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.aux_sym_535 i))).support :
        Set ↥(pullback φ (s.aux_sym_535 i)))).Nonempty := by
  intro i hi
  obtain ⟨x, hx⟩ := aux_sym_8036 i hi
  obtain ⟨y, hy⟩ := h_step_4819 i hi x hx
  obtain ⟨z, aux_sym_10234, hz2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := φ) (g := s.aux_sym_535 i) y x hy
  refine ⟨z, ?_⟩
  have hmem : (pullback.snd φ (s.aux_sym_535 i)) z ∈ ((s.center i).support : Set ↥(s.auxDef_136 i)) := by
    rw [hz2]; exact hx
  rw [Scheme.IdealSheafData.support_comap]
  exact hmem

theorem AuxNs3978.eq_of_scheme_lem_4 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : AuxStruct71 X'}
    {s : AuxStruct71 X} (h : AuxNs3978 φ s' s)
    (h_step_17290 : ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.aux_sym_535 i))).support :
        Set ↥(pullback φ (s.aux_sym_535 i)))).Nonempty) :
    s'.length = s.length := by
  obtain ⟨r, _, h1, h2, h3, h4, _, _, _⟩ := h
  have hsurj : ∀ i, i < s.length → ∃ j, j < s'.length ∧ r j = i := by
    intro i hi
    obtain ⟨x, hx⟩ := h_step_17290 i hi
    exact (h4 i hi).mp ⟨x, hx⟩
  have aux_sym_8526 := aux_le_lem_1088 s.length s'.length r h1 h2 h3 hsurj
  have hfin := aux_sym_8526 s'.length le_rfl
  omega

theorem AuxNs3978.aux_sym_4903 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : AuxStruct71 X'}
    {s : AuxStruct71 X} (h : AuxNs3978 φ s' s)
    (h_step_17290 : ∀ i : ℕ, i < s.length →
      ((((s.center i).comap (pullback.snd φ (s.aux_sym_535 i))).support :
        Set ↥(pullback φ (s.aux_sym_535 i)))).Nonempty) :
    AuxNs1146 φ s' s := by
  obtain ⟨r, e, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := h
  have hsurj : ∀ i, i < s.length → ∃ j, j < s'.length ∧ r j = i := by
    intro i hi
    obtain ⟨x, hx⟩ := h_step_17290 i hi
    exact (h4 i hi).mp ⟨x, hx⟩
  have aux_sym_8526 : ∀ i, i ≤ s'.length → r i = i :=
    aux_le_lem_1088 s.length s'.length r h1 h2 h3 hsurj
  have hlen : s'.length = s.length := by
    have hfin := aux_sym_8526 s'.length le_rfl
    omega
  refine ⟨hlen, fun i hi => (e i hi).hom ≫ pullback.snd φ (s.aux_sym_535 (r i)) ≫
      s.aux_decl_44 (le_of_eq (aux_sym_8526 i hi).symm), ?_, ?_, ?_⟩
  · have h0 := h5 0 (Nat.zero_le s'.length)
    simp only [Category.assoc]
    rw [← s.aux_eq_lem_621, s.aux_eq_lem_4611, ← pullback.condition,
      ← Category.assoc, h0, s'.aux_eq_lem_621]
  · intro i hi
    have h_step_55437 : i ≤ s'.length := le_of_lt hi
    have hi1 : i + 1 ≤ s'.length := hi
    have h_step_48368 : r i ≤ r (i + 1) := le_of_lt (h2 i (i + 1) hi1 (Nat.lt_succ_self i))
    have aux_sym_10582 : IsPullback (e (i + 1) hi).hom (s'.aux_sym_1013 i) (s.schemeDef_5 φ h_step_48368)
        (e i h_step_55437).hom := by
      refine IsPullback.of_horiz_isIso ⟨?_⟩
      exact (aux_sym_10106 i hi h_step_48368).symm
    have aux_sym_1410 : IsPullback
        (pullback.snd φ (s.aux_sym_535 (r (i + 1))) ≫ s.aux_decl_44 (le_of_eq (aux_sym_8526 (i + 1) hi1).symm))
        (s.schemeDef_5 φ h_step_48368) (s.aux_sym_1013 i)
        (pullback.snd φ (s.aux_sym_535 (r i)) ≫ s.aux_decl_44 (le_of_eq (aux_sym_8526 i h_step_55437).symm)) :=
      of_scheme_lem_225 s φ i (r i) (r (i + 1)) (aux_sym_8526 i h_step_55437) (aux_sym_8526 (i + 1) hi1) h_step_48368
        (le_of_eq (aux_sym_8526 i h_step_55437).symm) (le_of_eq (aux_sym_8526 (i + 1) hi1).symm)
    exact aux_sym_10582.paste_horiz aux_sym_1410
  · intro i hi
    have h_step_55437 : i ≤ s'.length := le_of_lt hi
    rw [h7 i hi]
    exact comap_eq_of_scheme_lem_42 s (le_of_eq (aux_sym_8526 i h_step_55437).symm) (aux_sym_8526 i h_step_55437) (e i h_step_55437).hom
      (pullback.snd φ (s.aux_sym_535 (r i)))

theorem AuxNs3978.eq_of_scheme_lem_402 {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Surjective φ] {s' : AuxStruct71 X'} {s : AuxStruct71 X}
    (h : AuxNs3978 φ s' s) (hc : ∀ i : ℕ, i < s.length → s.center i ≠ ⊤) :
    s'.length = s.length := by
  refine h.eq_of_scheme_lem_4 ?_
  refine comap_lt_of_scheme_lem_4 φ s
    (fun i hi => nonempty_of_scheme_sheaf_lem_3 (s.center i) (hc i hi)) ?_
  intro i _ x _
  exact φ.surjective _

theorem AuxNs3978.of_scheme_lem_375 {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Surjective φ] {s' : AuxStruct71 X'} {s : AuxStruct71 X}
    (h : AuxNs3978 φ s' s) (hc : ∀ i : ℕ, i < s.length → s.center i ≠ ⊤) :
    AuxNs1146 φ s' s := by
  refine h.aux_sym_4903 ?_
  refine comap_lt_of_scheme_lem_4 φ s
    (fun i hi => nonempty_of_scheme_sheaf_lem_3 (s.center i) (hc i hi)) ?_
  intro i _ x _
  exact φ.surjective _

end AuxNs6572
