import Mathlib
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafList28
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafComapEq13
import Reductions.Scheme.SchemeSheafList27
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def schemeSheafListDef_32 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X₁ : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p]
      (π : X₁ ⟶ X) (Z : X.IdealSheafData) (E : List X.IdealSheafData),
      AuxNs3933 p Z E → AuxNs5124 π Z →
      ∀ [AlgebraicGeometry.IsLocallyNoetherian X₁] [AlgebraicGeometry.Smooth (π ≫ p)]
        [AlgebraicGeometry.LocallyOfFiniteType (π ≫ p)]
        (A : X.IdealSheafData) (μ : ℕ), 1 ≤ μ → A ≤ Z ^ μ →
      ∀ A₁ : X₁.IdealSheafData,
        schemeSheafComapDef_21 π Z ^ μ * A₁ = A.comap π →
        (sheafDef_2 k p A μ).comap π ≤
          schemeSheafComapDef_21 π Z * sheafDef_2 k (π ≫ p) A₁ μ

theorem aux_lem_30926 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth q] {A : V.IdealSheafData}
    {μ : ℕ} {E : List V.IdealSheafData} (u : AuxNs4161 q A μ E) (i : ℕ)
    (hi : i ≤ u.length) : AlgebraicGeometry.Smooth (u.aux_sym_535 i ≫ q) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have h0 : u.aux_sym_535 0 ≫ q = u.isoZero.hom ≫ q := by
      rw [AuxStruct71.aux_eq_lem_621]
    rw [h0]
    infer_instance
  | succ j ih =>
    intro hj1
    have hj : j < u.length := hj1
    have := ih hj.le
    have hsucc : u.aux_sym_535 (j + 1) ≫ q = u.aux_sym_1013 j ≫ (u.aux_sym_535 j ≫ q) := by
      rw [AuxStruct71.aux_eq_lem_14680, Category.assoc]
    rw [hsucc]
    exact aux_lem_11688 (u.aux_sym_2162 j hj) (u.aux_lem_28122 j hj)

private theorem le_of_scheme_sheaf_lem_21 {X : Scheme.{u}} {b Z : X.IdealSheafData} (h : b ≤ Z) :
    b ≤ Z ^ 1 := by
  rw [pow_one]; exact h

private theorem eq_of_scheme_sheaf_lem_384 {k : Type u} [Field k] {X : Scheme.{u}}
    (p p' : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType p']
    (hp : p = p') (I J : X.IdealSheafData) (hI : I = J) (m : ℕ) :
    sheafDef_2 k p I m = sheafDef_2 k p' J m := by
  subst hp
  subst hI
  rfl

namespace AuxNs4161

def schemeSheafListDef_20 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : AuxNs4161 q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.auxDef_136 j))
    (i : ℕ) (hi : i < u.length) (b : (u.auxDef_136 i).IdealSheafData) (hb : b ≤ u.center i) :
    (u.auxDef_136 (i + 1)).IdealSheafData :=
  haveI : AlgebraicGeometry.IsLocallyNoetherian (u.auxDef_136 (i + 1)) := hN (i + 1) hi
  sheafComapDef_6 (u.aux_sym_1013 i) (u.center i) b 1 (u.aux_lem_28122 i hi)
    (le_of_scheme_sheaf_lem_21 hb)

theorem comap_of_scheme_sheaf_lem_26 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : AuxNs4161 q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.auxDef_136 j))
    (i : ℕ) (hi : i < u.length) (b : (u.auxDef_136 i).IdealSheafData) (hb : b ≤ u.center i) :
    schemeSheafComapDef_21 (u.aux_sym_1013 i) (u.center i) * u.schemeSheafListDef_20 hN i hi b hb =
      b.comap (u.aux_sym_1013 i) := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.auxDef_136 (i + 1)) := hN (i + 1) hi
  have h := comap_eq_of_sheaf_lem_7 (u.aux_sym_1013 i) (u.center i) b 1
    (u.aux_lem_28122 i hi) (le_of_scheme_sheaf_lem_21 hb)
  rw [pow_one] at h
  exact h

theorem eq_of_scheme_sheaf_lem_102 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (u : AuxNs4161 q A μ E)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.auxDef_136 j))
    (i : ℕ) (hi : i < u.length) (b : (u.auxDef_136 i).IdealSheafData) (hb : b ≤ u.center i)
    (c : (u.auxDef_136 (i + 1)).IdealSheafData)
    (hc : schemeSheafComapDef_21 (u.aux_sym_1013 i) (u.center i) * c = b.comap (u.aux_sym_1013 i)) :
    c = u.schemeSheafListDef_20 hN i hi b hb := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.auxDef_136 (i + 1)) := hN (i + 1) hi
  have h : schemeSheafComapDef_21 (u.aux_sym_1013 i) (u.center i) ^ 1 * c = b.comap (u.aux_sym_1013 i) := by
    rw [pow_one]; exact hc
  exact eq_of_sheaf_comap_lem (u.aux_sym_1013 i) (u.center i) b 1 (u.aux_lem_28122 i hi)
    (le_of_scheme_sheaf_lem_21 hb) c h

theorem le_of_scheme_sheaf_lem_60 {k : Type u} [Field k] [CharZero k]
    {V : Scheme.{u}} {q : V ⟶ Spec (CommRingCat.of k)} {A : V.IdealSheafData} {μ : ℕ}
    {E : List V.IdealSheafData} (aux_sym_5024 : schemeSheafListDef_32.{u})
    (u : AuxNs4161 q A μ E) (hμ : 1 ≤ μ)
    (hN : ∀ j : ℕ, j ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.auxDef_136 j))
    (i : ℕ) (hi : i < u.length)
    [AlgebraicGeometry.Smooth (u.aux_sym_535 i ≫ q)]
    [AlgebraicGeometry.LocallyOfFiniteType (u.aux_sym_535 i ≫ q)]
    [AlgebraicGeometry.Smooth (u.aux_sym_535 (i + 1) ≫ q)]
    [AlgebraicGeometry.LocallyOfFiniteType (u.aux_sym_535 (i + 1) ≫ q)]
    (b : (u.auxDef_136 i).IdealSheafData) (hb : b ≤ u.center i)
    (aux_sym_4348 : b ≤ sheafDef_2 k (u.aux_sym_535 i ≫ q) (u.ideal i) μ) :
    u.schemeSheafListDef_20 hN i hi b hb ≤
      sheafDef_2 k (u.aux_sym_535 (i + 1) ≫ q) (u.ideal (i + 1)) μ := by
  have : AlgebraicGeometry.IsLocallyNoetherian (u.auxDef_136 (i + 1)) := hN (i + 1) hi
  have h_step_45794 : u.aux_sym_1013 i ≫ (u.aux_sym_535 i ≫ q) = u.aux_sym_535 (i + 1) ≫ q := by
    rw [← Category.assoc, ← AuxStruct71.aux_eq_lem_14680]
  have : AlgebraicGeometry.Smooth (u.aux_sym_1013 i ≫ (u.aux_sym_535 i ≫ q)) := by
    rw [h_step_45794]; infer_instance
  have : AlgebraicGeometry.LocallyOfFiniteType (u.aux_sym_1013 i ≫ (u.aux_sym_535 i ≫ q)) := by
    rw [h_step_45794]; infer_instance
  have h_step_590 : u.ideal i ≤ u.center i ^ μ :=
    le_of_scheme_sheaf_lem_56 (u.aux_sym_535 i ≫ q) (u.center i) (u.ideal i) (u.boundary i)
      (u.aux_sym_2162 i hi) μ (u.fld_1330 i hi)
  have h_step_8220 := aux_sym_5024 k (u.auxDef_136 i) (u.auxDef_136 (i + 1)) (u.aux_sym_535 i ≫ q) (u.aux_sym_1013 i)
    (u.center i) (u.boundary i) (u.aux_sym_2162 i hi) (u.aux_lem_28122 i hi)
    (u.ideal i) μ hμ h_step_590 (u.ideal (i + 1)) (u.fld_2193 i hi)
  have hM : sheafDef_2 k (u.aux_sym_1013 i ≫ (u.aux_sym_535 i ≫ q)) (u.ideal (i + 1)) μ =
      sheafDef_2 k (u.aux_sym_535 (i + 1) ≫ q) (u.ideal (i + 1)) μ :=
    eq_of_scheme_sheaf_lem_384 _ _ h_step_45794 _ _ rfl μ
  rw [hM] at h_step_8220
  have h1 : schemeSheafComapDef_21 (u.aux_sym_1013 i) (u.center i) * u.schemeSheafListDef_20 hN i hi b hb =
      b.comap (u.aux_sym_1013 i) := comap_of_scheme_sheaf_lem_26 u hN i hi b hb
  have hF : AuxNs5008 (schemeSheafComapDef_21 (u.aux_sym_1013 i) (u.center i)) :=
    ((iff_of_scheme_sheaf_lem_36 (u.aux_sym_1013 i ≫ (u.aux_sym_535 i ≫ q)) _).1
      (aux_lem_12866 (u.aux_sym_2162 i hi) (u.aux_lem_28122 i hi))).1
  refine hF.le_of_sheaf_lem_25 ?_
  rw [h1]
  exact le_trans (Scheme.IdealSheafData.comap_mono (u.aux_sym_1013 i) aux_sym_4348) h_step_8220

end AuxNs4161

private def schemeSheafListDef_15 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : AuxNs4161 q A' μ E')
    (hN : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.auxDef_136 i)) :
    ∀ i : ℕ, (u.auxDef_136 i).IdealSheafData := fun i =>
  Nat.rec (motive := fun j => (u.auxDef_136 j).IdealSheafData)
    ((sheafDef_2 k q A' μ).comap u.isoZero.hom)
    (fun j aux_sym_4629 =>
      if h : j + 1 ≤ u.length then
        @sheafDef_17 (u.auxDef_136 (j + 1)) (hN (j + 1) h) (aux_sym_4629.comap (u.aux_sym_1013 j))
          (schemeSheafComapDef_21 (u.aux_sym_1013 j) (u.center j))
      else ⊤) i

private theorem comap_le_of_scheme_sheaf_lem_5 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : AuxNs4161 q A' μ E')
    (hN : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.auxDef_136 i)) (i : ℕ) :
    schemeSheafListDef_15 u hN (i + 1) =
      if h : i + 1 ≤ u.length then
        @sheafDef_17 (u.auxDef_136 (i + 1)) (hN (i + 1) h)
          ((schemeSheafListDef_15 u hN i).comap (u.aux_sym_1013 i))
          (schemeSheafComapDef_21 (u.aux_sym_1013 i) (u.center i))
      else ⊤ := rfl

private def schemeSheafListDef_30 {k : Type u} [Field k] {V : Scheme.{u}}
    {q : V ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth q]
    {A' : V.IdealSheafData} {μ : ℕ} {E' : List V.IdealSheafData}
    (u : AuxNs4161 q A' μ E') (i : ℕ) (hi : i ≤ u.length) : (u.auxDef_136 i).IdealSheafData :=
  haveI := aux_lem_30926 u i hi
  sheafDef_2 k (u.aux_sym_535 i ≫ q) (u.ideal i) μ

theorem aux_lem_2998 (h : schemeSheafListDef_32.{u}) :
    schemeSheafListDef_39.{u} := by
  intro k _ _ V q _ _ A' μ hμ E' u hN aux_sym_4296
  have aux_sym_10448 : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.Smooth (u.aux_sym_535 i ≫ q) :=
    fun i hi => aux_lem_30926 u i hi
  have h_step_47782 : ∀ i : ℕ, i < u.length →
      AuxNs5008 (schemeSheafComapDef_21 (u.aux_sym_1013 i) (u.center i)) := by
    intro i hi
    have := aux_sym_10448 i hi.le
    exact ((iff_of_scheme_sheaf_lem_36 (u.aux_sym_1013 i ≫ (u.aux_sym_535 i ≫ q)) _).1
      (aux_lem_12866 (u.aux_sym_2162 i hi) (u.aux_lem_28122 i hi))).1
  have h_step_52288 : ∀ i : ℕ, (hi : i < u.length) →
      schemeSheafListDef_15 u hN i ≤ schemeSheafListDef_30 u i hi.le → schemeSheafListDef_15 u hN i ≤ u.center i := by
    intro i hi hM
    have := aux_sym_10448 i hi.le
    refine aux_sym_4296 i hi (schemeSheafListDef_15 u hN i) ?_
    have h1 : (((u.center i).support : Set ↥(u.auxDef_136 i))) ⊆ aux_sym_2398 (u.ideal i) μ :=
      u.fld_1330 i hi
    have h2 : (((schemeSheafListDef_30 u i hi.le).support : Set ↥(u.auxDef_136 i))) = aux_sym_2398 (u.ideal i) μ := by
      show (((sheafDef_2 k (u.aux_sym_535 i ≫ q) (u.ideal i) μ).support :
        Set ↥(u.auxDef_136 i))) = _
      rw [eq_of_sheaf_lem_46]
      exact eq_of_scheme_sheaf_lem_42 k (u.aux_sym_535 i ≫ q) (u.ideal i) hμ
    have h3 : (((schemeSheafListDef_30 u i hi.le).support : Set ↥(u.auxDef_136 i))) ⊆
        (((schemeSheafListDef_15 u hN i).support : Set ↥(u.auxDef_136 i))) := by
      exact_mod_cast Scheme.IdealSheafData.support_antitone hM
    rw [h2] at h3
    exact fun x hx => h3 (h1 hx)
  have heq' : ∀ i : ℕ, i < u.length → schemeSheafListDef_15 u hN i ≤ u.center i →
      schemeSheafComapDef_21 (u.aux_sym_1013 i) (u.center i) * schemeSheafListDef_15 u hN (i + 1) =
        (schemeSheafListDef_15 u hN i).comap (u.aux_sym_1013 i) := by
    intro i hi hb
    have hi' : i + 1 ≤ u.length := hi
    have : AlgebraicGeometry.IsLocallyNoetherian (u.auxDef_136 (i + 1)) := hN (i + 1) hi'
    have hI : (schemeSheafListDef_15 u hN i).comap (u.aux_sym_1013 i) ≤
        schemeSheafComapDef_21 (u.aux_sym_1013 i) (u.center i) ^ 1 :=
      comap_le_of_sheaf_lem_2 (u.aux_sym_1013 i) (le_of_scheme_sheaf_lem_21 hb)
    rw [pow_one] at hI
    have hc : schemeSheafListDef_15 u hN (i + 1) =
        @sheafDef_17 (u.auxDef_136 (i + 1)) (hN (i + 1) hi')
          ((schemeSheafListDef_15 u hN i).comap (u.aux_sym_1013 i))
          (schemeSheafComapDef_21 (u.aux_sym_1013 i) (u.center i)) := by
      rw [comap_le_of_scheme_sheaf_lem_5, dif_pos hi']
    rw [hc]
    exact (h_step_47782 i hi).eq_of_sheaf_lem_22 hI
  have main : ∀ i : ℕ, (hi : i ≤ u.length) → schemeSheafListDef_15 u hN i ≤ schemeSheafListDef_30 u i hi := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := aux_sym_10448 0 hi
      have : AlgebraicGeometry.Smooth u.isoZero.hom := inferInstance
      have : AlgebraicGeometry.Smooth (u.isoZero.hom ≫ q) := inferInstance
      show schemeSheafListDef_15 u hN 0 ≤ sheafDef_2 k (u.aux_sym_535 0 ≫ q) (u.ideal 0) μ
      have e1 : sheafDef_2 k (u.aux_sym_535 0 ≫ q) (u.ideal 0) μ =
          sheafDef_2 k (u.isoZero.hom ≫ q) (A'.comap u.isoZero.hom) μ :=
        eq_of_scheme_sheaf_lem_384 _ _ (by rw [AuxStruct71.aux_eq_lem_621]) _ _ u.aux_sym_3230 μ
      have e2 : sheafDef_2 k (u.isoZero.hom ≫ q) (A'.comap u.isoZero.hom) μ =
          (sheafDef_2 k q A' μ).comap u.isoZero.hom := by
        simp only [eq_of_sheaf_lem_46]
        exact comap_eq_of_scheme_sheaf_lem_13 k q u.isoZero.hom (μ - 1) A'
      rw [e1, e2]
      exact le_rfl
    | succ j ih =>
      intro hj1
      have hj : j < u.length := hj1
      have h_step_37141 := ih hj.le
      have hb := h_step_52288 j hj h_step_37141
      have hw : schemeSheafListDef_15 u hN (j + 1) = u.schemeSheafListDef_20 hN j hj (schemeSheafListDef_15 u hN j) hb :=
        AuxNs4161.eq_of_scheme_sheaf_lem_102 u hN j hj (schemeSheafListDef_15 u hN j) hb
          (schemeSheafListDef_15 u hN (j + 1)) (heq' j hj hb)
      have := aux_sym_10448 j hj.le
      have := aux_sym_10448 (j + 1) hj1
      rw [hw]
      exact AuxNs4161.le_of_scheme_sheaf_lem_60 h u hμ hN j hj
        (schemeSheafListDef_15 u hN j) hb h_step_37141
  exact ⟨schemeSheafListDef_15 u hN, rfl, fun i hi => heq' i hi (h_step_52288 i hi (main i hi.le)),
    fun i hi => h_step_52288 i hi (main i hi.le)⟩

end AuxNs6572

end
