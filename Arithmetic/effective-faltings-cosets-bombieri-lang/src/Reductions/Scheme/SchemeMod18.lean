import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmodule5
import Reductions.Scheme.SchemeSheafComapEq15
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafSubmoduleMem
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace AuxNs6572

private theorem of_scheme_lem_156 {A B C D : Scheme.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    (sq : IsPullback a b c d) (hd : AlgebraicGeometry.Flat d) :
    AlgebraicGeometry.Flat a := by
  have := hd
  have : AlgebraicGeometry.Flat (pullback.snd d c) := inferInstance
  rw [← sq.flip.isoPullback_hom_snd]
  infer_instance

private theorem of_scheme_lem_111 {A B C D : Scheme.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    (sq : IsPullback a b c d) (hd : IsClosedImmersion d) : IsClosedImmersion a := by
  have := hd
  have : IsClosedImmersion (pullback.snd d c) := inferInstance
  rw [← sq.flip.isoPullback_hom_snd]
  infer_instance

theorem le_of_scheme_lem_43 {S X : Scheme.{u}} (s : AuxStruct71 S) (t : AuxStruct71 X)
    (L : ℕ) (j : S ⟶ X) (σ : ∀ i : ℕ, i ≤ L → (s.auxDef_136 i ⟶ t.auxDef_136 i))
    (aux_sym_6647 : σ 0 (Nat.zero_le _) ≫ t.isoZero.hom = s.isoZero.hom ≫ j)
    (aux_sym_5024 : ∀ i : ℕ, ∀ hi : i < L,
      σ (i + 1) hi ≫ t.aux_sym_1013 i = s.aux_sym_1013 i ≫ σ i hi.le) :
    ∀ b : ℕ, ∀ hb : b ≤ L, σ b hb ≫ t.aux_sym_535 b = s.aux_sym_535 b ≫ j := by
  intro b
  induction b with
  | zero =>
    intro hb
    rw [AuxStruct71.aux_eq_lem_621, AuxStruct71.aux_eq_lem_621]
    exact aux_sym_6647
  | succ n ih =>
    intro hb
    have hn : n < L := hb
    have h1 := aux_sym_5024 n hn
    rw [AuxStruct71.aux_eq_lem_14680, AuxStruct71.aux_eq_lem_14680, ← Category.assoc, h1,
      Category.assoc, ih hn.le, Category.assoc]

namespace AuxNs6746

theorem of_scheme_lem_434 {S X S' X' : Scheme.{u}}
    (j : S ⟶ X) (j' : S' ⟶ X') (g : X' ⟶ X) (p : S' ⟶ S)
    [IsClosedImmersion j] [IsClosedImmersion j'] [AlgebraicGeometry.Flat g]
    (hsq : IsPullback j' p g j)
    (s : AuxStruct71 S) (t : AuxStruct71 X) (s' : AuxStruct71 S') (t' : AuxStruct71 X')
    (h_step_16721 : ∀ i : ℕ, i ≤ t.length → IsLocallyNoetherian (t.auxDef_136 i))
    (h_step_24007 : ∀ i : ℕ, i ≤ t'.length → IsLocallyNoetherian (t'.auxDef_136 i))
    (h_step_27571 : AuxNs6746 j s t)
    (hs' : AuxNs1146 p s' s)
    (ht' : AuxNs1146 g t' t) :
    AuxNs6746 j' s' t' := by
  obtain ⟨h_step_1900, σ, h_step_54581, h_step_41279, h_step_3733, h_step_47356, h_step_20376⟩ := h_step_27571
  obtain ⟨h_step_20847, τ, h_step_31128, h_step_23036, h_step_38683⟩ := hs'
  obtain ⟨h_step_31864, ρ, h_step_22640, h_step_12150, h_step_5252⟩ := ht'
  have hA : ∀ i : ℕ, i ≤ s'.length → i ≤ s.length := fun i hi => by omega
  have hB : ∀ i : ℕ, i ≤ s'.length → i ≤ t'.length := fun i hi => by omega
  have aux_sym_3628 := le_of_scheme_lem_16 g t' t t'.length ρ h_step_22640 h_step_12150
  have Ps := le_of_scheme_lem_16 p s' s s'.length τ h_step_31128 h_step_23036
  have h_step_23319 := le_of_scheme_lem_43 s t s.length j σ h_step_41279 h_step_3733
  have h_step_35725 : ∀ i : ℕ, ∀ hi : i ≤ t'.length, AlgebraicGeometry.Flat (ρ i hi) := fun i hi =>
    of_scheme_lem_156 (aux_sym_3628 i hi) inferInstance
  have hw : ∀ i : ℕ, ∀ hi : i ≤ s'.length,
      (τ i hi ≫ σ i (hA i hi)) ≫ t.aux_sym_535 i = (s'.aux_sym_535 i ≫ j') ≫ g := by
    intro i hi
    rw [Category.assoc, h_step_23319 i (hA i hi), ← Category.assoc, (Ps i hi).w, Category.assoc,
      ← hsq.w, Category.assoc]
  obtain ⟨σ', h_step_24565, h_step_31094⟩ :
      ∃ σ' : ∀ i : ℕ, i ≤ s'.length → (s'.auxDef_136 i ⟶ t'.auxDef_136 i),
        (∀ i : ℕ, ∀ hi : i ≤ s'.length,
          σ' i hi ≫ ρ i (hB i hi) = τ i hi ≫ σ i (hA i hi)) ∧
        (∀ i : ℕ, ∀ hi : i ≤ s'.length,
          σ' i hi ≫ t'.aux_sym_535 i = s'.aux_sym_535 i ≫ j') :=
    ⟨fun i hi => (aux_sym_3628 i (hB i hi)).lift (τ i hi ≫ σ i (hA i hi)) (s'.aux_sym_535 i ≫ j') (hw i hi),
      fun i hi => (aux_sym_3628 i (hB i hi)).lift_fst _ _ (hw i hi),
      fun i hi => (aux_sym_3628 i (hB i hi)).lift_snd _ _ (hw i hi)⟩
  have aux_sym_7316 : ∀ i : ℕ, ∀ hi : i ≤ s'.length,
      IsPullback (σ' i hi) (τ i hi) (ρ i (hB i hi)) (σ i (hA i hi)) := by
    intro i hi
    refine IsPullback.of_right ?_ (h_step_24565 i hi) (aux_sym_3628 i (hB i hi)).flip
    rw [h_step_31094 i hi, h_step_23319 i (hA i hi)]
    exact ((Ps i hi).flip).paste_horiz hsq
  have h_step_40871 : ∀ i : ℕ, ∀ hi : i ≤ s'.length, IsClosedImmersion (σ' i hi) := fun i hi =>
    of_scheme_lem_111 (aux_sym_7316 i hi) (h_step_54581 i (hA i hi))
  have hzero' : σ' 0 (Nat.zero_le _) ≫ t'.isoZero.hom = s'.isoZero.hom ≫ j' := by
    have h := h_step_31094 0 (Nat.zero_le _)
    rwa [AuxStruct71.aux_eq_lem_621, AuxStruct71.aux_eq_lem_621] at h
  have h_step_8220 : ∀ i : ℕ, ∀ hi : i < s'.length,
      σ' (i + 1) hi ≫ t'.aux_sym_1013 i = s'.aux_sym_1013 i ≫ σ' i hi.le := by
    intro i hi
    have aux_sym_6565 : i < t'.length := by omega
    have his : i < s.length := by omega
    refine (aux_sym_3628 i (hB i hi.le)).hom_ext ?_ ?_
    · simp only [Category.assoc]
      rw [← (h_step_12150 i aux_sym_6565).w, h_step_24565 i hi.le, ← Category.assoc, h_step_24565 (i + 1) hi,
        Category.assoc, h_step_3733 i his, ← Category.assoc, (h_step_23036 i hi).w, Category.assoc]
    · simp only [Category.assoc]
      rw [← AuxStruct71.aux_eq_lem_14680, h_step_31094 (i + 1) hi, h_step_31094 i hi.le,
        AuxStruct71.aux_eq_lem_14680, Category.assoc]
  have h_step_52288 : ∀ i : ℕ, ∀ hi : i < s'.length,
      t'.center i = schemeSheafDef_75 (σ' i hi.le) (s'.center i) := by
    intro i hi
    have aux_sym_6565 : i < t'.length := by omega
    have his : i < s.length := by omega
    have := h_step_54581 i (hA i hi.le)
    have : QuasiCompact (σ i (hA i hi.le)) := inferInstance
    have := h_step_35725 i (hB i hi.le)
    rw [h_step_5252 i aux_sym_6565, h_step_38683 i hi, h_step_47356 i his, ← eq_of_scheme_sheaf_lem_104, ← eq_of_scheme_sheaf_lem_104]
    exact comap_eq_of_scheme_sheaf_lem_211 (aux_sym_7316 i hi.le).flip (s.center i)
  have h_step_42838 : ∀ i : ℕ, ∀ hi : i < s'.length,
      (σ' (i + 1) hi).ker =
        schemeSheafDef_9 (t'.aux_sym_1013 i) (t'.center i) (σ' i hi.le).ker := by
    intro i hi
    have aux_sym_6565 : i < t'.length := by omega
    have his : i < s.length := by omega
    have h_step_39733 : i < t.length := by omega
    have := h_step_54581 i (hA i hi.le)
    have := h_step_54581 (i + 1) (hA (i + 1) hi)
    have := h_step_40871 i hi.le
    have := h_step_40871 (i + 1) hi
    have := h_step_35725 i (hB i hi.le)
    have := h_step_35725 (i + 1) (hB (i + 1) hi)
    have : IsLocallyNoetherian (t.auxDef_136 (i + 1)) := h_step_16721 (i + 1) (by omega)
    have : IsLocallyNoetherian (t'.auxDef_136 (i + 1)) := h_step_24007 (i + 1) (by omega)
    rw [comap_eq_of_scheme_lem_39 (aux_sym_7316 (i + 1) hi).flip,
      comap_eq_of_scheme_lem_39 (aux_sym_7316 i hi.le).flip, h_step_20376 i his, h_step_5252 i aux_sym_6565]
    exact comap_eq_of_scheme_sheaf_lem_159 (t.aux_sym_1013 i)
      (ρ i (hB i hi.le)) (t'.aux_sym_1013 i) (ρ (i + 1) (hB (i + 1) hi)) (h_step_12150 i aux_sym_6565)
      (t.center i) (σ i (hA i hi.le)).ker (t.aux_lem_28122 i h_step_39733)
  have hlen : s'.length = t'.length := by omega
  exact And.intro hlen (Exists.intro σ' ⟨h_step_40871, hzero', h_step_8220, h_step_52288, h_step_42838⟩)

end AuxNs6746

end AuxNs6572
