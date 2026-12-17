import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafComapEq17
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

structure AuxNs3758 {S X : Scheme.{u}} (j : S ⟶ X) (aux_sym_2288 : AuxStruct71 S) (B : AuxStruct71 X) where
  fld_1466 : aux_sym_2288.length = B.length
  σ : ∀ i : ℕ, i ≤ B.length → (aux_sym_2288.auxDef_136 i ⟶ B.auxDef_136 i)
  fld_171 : ∀ (i : ℕ) (hi : i ≤ B.length), IsClosedImmersion (σ i hi)
  zero : σ 0 (Nat.zero_le B.length) ≫ B.isoZero.hom = aux_sym_2288.isoZero.hom ≫ j
  square : ∀ (i : ℕ) (hi : i < B.length),
    σ (i + 1) hi ≫ B.aux_sym_1013 i = aux_sym_2288.aux_sym_1013 i ≫ σ i hi.le
  center : ∀ (i : ℕ) (hi : i < B.length),
    B.center i = schemeSheafDef_75 (σ i hi.le) (aux_sym_2288.center i)

private theorem eq_of_scheme_lem_69 {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) :
    (g ≫ w).ker = schemeSheafDef_75 w g.ker :=
  Scheme.Hom.ker_comp g w

private theorem comap_eq_of_scheme_sheaf_lem_221 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    (schemeSheafDef_75 f J).comap f = J := by
  rw [show schemeSheafDef_75 f J = J.map f from eq_of_scheme_sheaf_lem_104 ..]
  exact comap_eq_of_scheme_sheaf_lem_158 f J

private theorem eq_of_scheme_comap_lem_5 {X : Scheme.{u}} (B B' : AuxStruct71 X) (i : ℕ)
    (hi : i < B.length) (hi' : i < B'.length) (f : B.auxDef_136 i ≅ B'.auxDef_136 i)
    (hf : (B'.center i).comap f.hom = B.center i) :
    ∃ g : B.auxDef_136 (i + 1) ≅ B'.auxDef_136 (i + 1),
      g.hom ≫ B'.aux_sym_1013 i = B.aux_sym_1013 i ≫ f.hom := by
  have hB := B.aux_lem_28122 i hi
  have hB' := B'.aux_lem_28122 i hi'
  have aux_sym_519 : AuxNs5008 ((B.center i).comap (B.aux_sym_1013 i)) := hB.1
  have h_step_10525 : AuxNs5008 ((B'.center i).comap (B'.aux_sym_1013 i)) := hB'.1
  have hinv : (B.center i).comap f.inv = B'.center i := by
    rw [← hf, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  have c1 : AuxNs5008 ((B'.center i).comap (B.aux_sym_1013 i ≫ f.hom)) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hf]
    exact aux_sym_519
  have c2 : AuxNs5008 ((B.center i).comap (B'.aux_sym_1013 i ≫ f.inv)) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hinv]
    exact h_step_10525
  obtain ⟨a, ha⟩ := (hB'.2 _ (B.aux_sym_1013 i ≫ f.hom) c1).exists
  obtain ⟨b, hb⟩ := (hB.2 _ (B'.aux_sym_1013 i ≫ f.inv) c2).exists
  have hab : a ≫ b = 𝟙 _ := by
    refine (hB.2 _ (B.aux_sym_1013 i) aux_sym_519).unique ?_ ?_
    · rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    · rw [Category.id_comp]
  have hba : b ≫ a = 𝟙 _ := by
    refine (hB'.2 _ (B'.aux_sym_1013 i) h_step_10525).unique ?_ ?_
    · rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    · rw [Category.id_comp]
  exact ⟨⟨a, b, hab, hba⟩, ha⟩

private theorem comap_eq_of_scheme_lem_19 {S X : Scheme.{u}} {j : S ⟶ X}
    {aux_sym_2288 : AuxStruct71 S} {B B' : AuxStruct71 X}
    (d : AuxNs3758 j aux_sym_2288 B) (d' : AuxNs3758 j aux_sym_2288 B')
    (i : ℕ) (hi : i < B.length) (hi' : i < B'.length)
    (f : B.auxDef_136 i ≅ B'.auxDef_136 i) (hf : d.σ i hi.le ≫ f.hom = d'.σ i hi'.le) :
    (B'.center i).comap f.hom = B.center i := by
  rw [d'.center i hi', ← hf, eq_of_scheme_sheaf_lem_282, comap_eq_of_scheme_sheaf_lem_221, d.center i hi]

namespace AuxNs3758

theorem aux_nonempty_lem {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {aux_sym_2288 : AuxStruct71 S} {B : AuxStruct71 X} (h : AuxNs6746 j aux_sym_2288 B) :
    Nonempty (AuxNs3758 j aux_sym_2288 B) := by
  obtain ⟨hlen, σ, hci, h0, aux_sym_5024, h_step_53513, aux_sym_5181⟩ := h
  refine ⟨⟨hlen, fun i hi => σ i (by omega), fun i hi => hci i _, ?_, ?_, ?_⟩⟩
  · exact h0
  · intro i hi
    exact aux_sym_5024 i (by omega)
  · intro i hi
    exact h_step_53513 i (by omega)

theorem eq_of_scheme_lem_161 {S X : Scheme.{u}} {j : S ⟶ X}
    {aux_sym_2288 : AuxStruct71 S} {B B' : AuxStruct71 X}
    (d : AuxNs3758 j aux_sym_2288 B) (d' : AuxNs3758 j aux_sym_2288 B') :
    B.length = B'.length :=
  d.fld_1466 ▸ d'.fld_1466

theorem aux_decl_377 {S X : Scheme.{u}} {j : S ⟶ X} [IsClosedImmersion j]
    {aux_sym_2288 : AuxStruct71 S} {B B' : AuxStruct71 X}
    (d : AuxNs3758 j aux_sym_2288 B) (d' : AuxNs3758 j aux_sym_2288 B') :
    B.AuxNs202 B' := by
  have h_step_14446 : B.length = B'.length := eq_of_scheme_lem_161 d d'
  have aux_sym_9614 : aux_sym_2288.length = B.length := d.fld_1466
  have key : ∀ n : ℕ, n ≤ B.length →
      ∃ e : ∀ i : ℕ, i ≤ n → (B.auxDef_136 i ≅ B'.auxDef_136 i),
        (∀ (i : ℕ) (hi : i ≤ n) (h1 : i ≤ B.length) (h2 : i ≤ B'.length),
            d.σ i h1 ≫ (e i hi).hom = d'.σ i h2) ∧
        ((e 0 (Nat.zero_le n)).hom ≫ B'.isoZero.hom = B.isoZero.hom) ∧
        (∀ (i : ℕ) (hi : i + 1 ≤ n),
            (e (i + 1) hi).hom ≫ B'.aux_sym_1013 i
              = B.aux_sym_1013 i ≫ (e i (Nat.le_of_succ_le hi)).hom) := by
    intro n
    induction n with
    | zero =>
        intro _
        refine ⟨fun i hi => eqToIso (congrArg B.auxDef_136 (Nat.le_zero.mp hi)) ≪≫
          (B.isoZero ≪≫ B'.isoZero.symm) ≪≫
          eqToIso (congrArg B'.auxDef_136 (Nat.le_zero.mp hi).symm), ?_, ?_, ?_⟩
        · intro i hi h1 h2
          obtain rfl : i = 0 := Nat.le_zero.mp hi
          have hz : d.σ 0 h1 ≫ B.isoZero.hom = d'.σ 0 h2 ≫ B'.isoZero.hom :=
            d.zero.trans d'.zero.symm
          have hgoal : d.σ 0 h1 ≫ B.isoZero.hom ≫ B'.isoZero.inv = d'.σ 0 h2 := by
            rw [← Category.assoc, hz, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          simpa using hgoal
        · simp
        · intro i hi
          exact absurd hi (Nat.not_succ_le_zero i)
    | succ n ih =>
        intro hn1
        obtain ⟨e, hσ, h0, hsq⟩ := ih (by omega)
        have hnB : n < B.length := by omega
        have h_step_6435 : n < B'.length := by omega
        have hnS : n < aux_sym_2288.length := by omega
        have aux_sym_4296 : (B'.center n).comap (e n le_rfl).hom = B.center n :=
          comap_eq_of_scheme_lem_19 d d' n hnB h_step_6435 (e n le_rfl)
            (hσ n le_rfl hnB.le h_step_6435.le)
        obtain ⟨g, hg⟩ := eq_of_scheme_comap_lem_5 B B' n hnB h_step_6435 (e n le_rfl) aux_sym_4296
        refine ⟨fun i hi => if aux_sym_7472 : i ≤ n then e i aux_sym_7472 else
            eqToIso (congrArg B.auxDef_136 (by omega : i = n + 1)) ≪≫ g ≪≫
              eqToIso (congrArg B'.auxDef_136 (by omega : n + 1 = i)), ?_, ?_, ?_⟩
        · intro i hi h1 h2
          by_cases aux_sym_7472 : i ≤ n
          · simp only [dif_pos aux_sym_7472]
            exact hσ i aux_sym_7472 h1 h2
          · have h_step_15621 : i = n + 1 := by omega
            subst h_step_15621
            simp only [dif_neg aux_sym_7472, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            have h_step_12820 : (B'.center n).comap (d'.σ n h_step_6435.le) = aux_sym_2288.center n := by
              have := d'.fld_171            n h_step_6435.le
              rw [d'.center n h_step_6435, show schemeSheafDef_75 (d'.σ n h_step_6435.le) (aux_sym_2288.center n)
                  = (aux_sym_2288.center n).map (d'.σ n h_step_6435.le) from eq_of_scheme_sheaf_lem_104 ..,
                comap_eq_of_scheme_sheaf_lem_158]
            have h_step_47782 : AuxNs5008
                ((B'.center n).comap (aux_sym_2288.aux_sym_1013 n ≫ d'.σ n h_step_6435.le)) := by
              rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, h_step_12820]
              exact (aux_sym_2288.aux_lem_28122        n hnS).1
            have aux_sym_5024 : (d.σ (n + 1) hnB ≫ g.hom) ≫ B'.aux_sym_1013 n
                = aux_sym_2288.aux_sym_1013 n ≫ d'.σ  n h_step_6435.le := by
              rw [Category.assoc, hg, ←     Category.assoc, d.square n hnB, Category.assoc,
                hσ n le_rfl hnB.le h_step_6435.le]
            exact ((B'.aux_lem_28122              n h_step_6435).2 _
              (aux_sym_2288.aux_sym_1013 n ≫ d'.σ n h_step_6435.le) h_step_47782).unique aux_sym_5024 (d'.square n h_step_6435)
        · have h_step_45611 : (0 : ℕ) ≤ n := Nat.zero_le n
          simp only [dif_pos h_step_45611]
          exact h0
        · intro i hi
          by_cases aux_sym_7472 : i + 1 ≤ n
          · have h_step_715 : i ≤ n := Nat.le_of_succ_le aux_sym_7472
            simp only [dif_pos aux_sym_7472, dif_pos h_step_715]
            exact hsq i aux_sym_7472
          · have h_step_42238 : i = n := by omega
            have h_step_55437 : i ≤ n := le_of_eq h_step_42238
            subst h_step_42238
            simp only [dif_neg aux_sym_7472, dif_pos h_step_55437, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            exact hg
  obtain ⟨e, hσ, h0, hsq⟩ := key B.length le_rfl
  refine ⟨h_step_14446, e, h0, ?_, ?_⟩
  · intro i hi
    exact hsq i hi
  · intro i hi
    exact comap_eq_of_scheme_lem_19 d d' i hi (by omega) (e i hi.le)
      (hσ i hi.le hi.le (by omega))

end AuxNs3758

theorem AuxNs6746.of_scheme_lem_167 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {aux_sym_2288 : AuxStruct71 S} {B B' : AuxStruct71 X}
    (h : AuxNs6746 j aux_sym_2288 B) (h' : AuxNs6746 j aux_sym_2288 B') :
    B.AuxNs202 B' := by
  obtain ⟨d⟩ := AuxNs3758.aux_nonempty_lem j h
  obtain ⟨d'⟩ := AuxNs3758.aux_nonempty_lem j h'
  exact d.aux_decl_377 d'

end AuxNs6572
