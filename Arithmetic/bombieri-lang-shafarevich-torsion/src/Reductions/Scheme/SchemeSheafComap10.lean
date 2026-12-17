import Mathlib
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafFinsetEq2
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

namespace AuxNs2948

def auxDef_13524 {X : Scheme.{u}} (d : AuxStruct155 X) (B : (d.obj 0).IdealSheafData) (t : ℕ) :
    (d.obj t).IdealSheafData :=
  Nat.rec (motive := fun n => (d.obj n).IdealSheafData) B
    (fun n ih => ih.comap (d.map n)) t

@[simp]
theorem eq_of_scheme_sheaf_lem_137 {X : Scheme.{u}} (d : AuxStruct155 X) (B : (d.obj 0).IdealSheafData) :
    auxDef_13524 d B 0 = B := rfl

@[simp]
theorem comap_eq_of_scheme_sheaf_lem_100 {X : Scheme.{u}} (d : AuxStruct155 X) (B : (d.obj 0).IdealSheafData)
    (t : ℕ) : auxDef_13524 d B (t + 1) = (auxDef_13524 d B t).comap (d.map t) := rfl

theorem subset_of_scheme_sheaf_lem_11 {Y Y' : Scheme.{u}} [IsLocallyNoetherian Y']
    (π : Y' ⟶ Y) (Z D : Y.IdealSheafData) :
    ((schemeSheafDef_9 π Z D).support : Set Y') ⊆ ⇑π.base ⁻¹' (D.support : Set Y) := by
  have h2 : (((D.comap π).support : Closeds Y') : Set Y') = ⇑π.base ⁻¹' (D.support : Set Y) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have aux_sym_446 : IsClosed (((D.comap π).support : Closeds Y') : Set Y') :=
    (D.comap π).support.2
  rw [comap_of_scheme_sheaf_lem_16 π Z D, ← h2]
  exact closure_minimal Set.sdiff_subset aux_sym_446

theorem le_of_scheme_sheaf_lem_33 {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (d : AuxStruct155 X) (L : ℕ) (hL : L ≤ d.length)
    (aux_sym_4595 : ∀ t, t ≤ L → AlgebraicGeometry.Smooth (AuxStruct155.proj d t ≫ p))
    (B₀ : (d.obj 0).IdealSheafData)
    (hB₀ : schemeSheafDef_14 (AuxStruct155.proj d 0 ≫ p) B₀)
    (h_step_53513 : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((auxDef_13524 d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L → schemeSheafDef_14 (AuxStruct155.proj d t ≫ p) (auxDef_13524 d B₀ t) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact hB₀
  | succ n ih =>
    intro hn
    have aux_sym_6924 : n < L := Nat.lt_of_succ_le hn
    have hnle : n ≤ L := le_of_lt aux_sym_6924
    have h1 : AlgebraicGeometry.Smooth (AuxStruct155.proj d n ≫ p) := aux_sym_4595 n hnle
    have hcomp : AuxStruct155.proj d (n + 1) ≫ p = d.map n ≫ AuxStruct155.proj d n ≫ p := by
      rw [AuxStruct155.aux_sym_4439, Category.assoc]
    have h2 : AlgebraicGeometry.Smooth (d.map n ≫ AuxStruct155.proj d n ≫ p) := by
      rw [← hcomp]
      exact aux_sym_4595 (n + 1) hn
    have hbl : AuxNs5124 (d.map n) (d.center n) := d.fld_1324 n (lt_of_lt_of_le aux_sym_6924 hL)
    have hres := comap_of_scheme_sheaf_lem_17 (AuxStruct155.proj d n ≫ p) (d.map n)
      (d.center n) (auxDef_13524 d B₀ n) hbl (ih hnle) (h_step_53513 n aux_sym_6924)
    rw [comap_eq_of_scheme_sheaf_lem_100, hcomp]
    exact hres

theorem le_of_scheme_sheaf_lem {X : Scheme.{u}} (d : AuxStruct155 X) (L : ℕ)
    (h_step_16721 : ∀ t, t ≤ L → IsLocallyNoetherian (d.obj t))
    (K A : ∀ t : ℕ, (d.obj t).IdealSheafData) (B₀ : (d.obj 0).IdealSheafData)
    (hK0 : K 0 = A 0 * B₀)
    (h_step_33100 : Disjoint ((A 0).support : Set (d.obj 0)) ((B₀).support : Set (d.obj 0)))
    (h_step_13771 : ∀ t, t < L → K (t + 1) = schemeSheafDef_9 (d.map t) (d.center t) (K t))
    (h_step_364 : ∀ t, t < L → A (t + 1) = schemeSheafDef_9 (d.map t) (d.center t) (A t))
    (h_step_53513 : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((auxDef_13524 d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L →
      K t = A t * auxDef_13524 d B₀ t ∧
        Disjoint ((A t).support : Set (d.obj t))
          ((auxDef_13524 d B₀ t).support : Set (d.obj t)) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨hK0, h_step_33100⟩
  | succ n ih =>
    intro hn
    have aux_sym_6924 : n < L := Nat.lt_of_succ_le hn
    have hnle : n ≤ L := le_of_lt aux_sym_6924
    obtain ⟨h_step_21385, hdn⟩ := ih hnle
    have h_step_27135 : IsLocallyNoetherian (d.obj (n + 1)) := h_step_16721 (n + 1) hn
    have hmul : K (n + 1) = A (n + 1) * auxDef_13524 d B₀ (n + 1) := by
      rw [h_step_13771 n aux_sym_6924, h_step_21385, comap_eq_of_scheme_sheaf_lem_43 (d.map n) (d.center n)
        (A n) (auxDef_13524 d B₀ n) (h_step_53513 n aux_sym_6924).symm, h_step_364 n aux_sym_6924, comap_eq_of_scheme_sheaf_lem_100]
    refine ⟨hmul, ?_⟩
    have h_step_32753 : ((A (n + 1)).support : Set (d.obj (n + 1))) ⊆
        ⇑(d.map n).base ⁻¹' ((A n).support : Set (d.obj n)) := by
      rw [h_step_364 n aux_sym_6924]
      exact subset_of_scheme_sheaf_lem_11 (d.map n) (d.center n) (A n)
    have h_step_54640 : ((((auxDef_13524 d B₀ n).comap (d.map n)).support : Closeds (d.obj (n + 1))) :
          Set (d.obj (n + 1))) =
        ⇑(d.map n).base ⁻¹' ((auxDef_13524 d B₀ n).support : Set (d.obj n)) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    rw [comap_eq_of_scheme_sheaf_lem_100, h_step_54640]
    rw [Set.disjoint_left] at hdn ⊢
    intro x hx hx'
    exact hdn (h_step_32753 hx) hx'

theorem le_of_scheme_sheaf_lem_86 {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (d : AuxStruct155 X) (L : ℕ) (hL : L ≤ d.length)
    (h_step_16721 : ∀ t, t ≤ L → IsLocallyNoetherian (d.obj t))
    (aux_sym_4595 : ∀ t, t ≤ L → AlgebraicGeometry.Smooth (AuxStruct155.proj d t ≫ p))
    (K A : ∀ t : ℕ, (d.obj t).IdealSheafData) (B₀ : (d.obj 0).IdealSheafData)
    (hK0 : K 0 = A 0 * B₀)
    (h_step_33100 : Disjoint ((A 0).support : Set (d.obj 0)) ((B₀).support : Set (d.obj 0)))
    (h_step_13771 : ∀ t, t < L → K (t + 1) = schemeSheafDef_9 (d.map t) (d.center t) (K t))
    (h_step_364 : ∀ t, t < L → A (t + 1) = schemeSheafDef_9 (d.map t) (d.center t) (A t))
    (hB₀ : schemeSheafDef_14 (AuxStruct155.proj d 0 ≫ p) B₀)
    (hA : ∀ t, t ≤ L → schemeSheafDef_14 (AuxStruct155.proj d t ≫ p) (A t))
    (h_step_53513 : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((auxDef_13524 d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L → schemeSheafDef_14 (AuxStruct155.proj d t ≫ p) (K t) := by
  intro t ht
  have hst : AlgebraicGeometry.Smooth (AuxStruct155.proj d t ≫ p) := aux_sym_4595 t ht
  have hf := le_of_scheme_sheaf_lem d L h_step_16721 K A B₀ hK0 h_step_33100 h_step_13771 h_step_364 h_step_53513 t ht
  have hB := le_of_scheme_sheaf_lem_33 p d L hL aux_sym_4595 B₀ hB₀ h_step_53513 t ht
  rw [hf.1]
  exact of_scheme_sheaf_lem_61 (AuxStruct155.proj d t ≫ p) (A t)
    (auxDef_13524 d B₀ t) (hA t ht) hB hf.2

end AuxNs2948

end AuxNs6572

end
