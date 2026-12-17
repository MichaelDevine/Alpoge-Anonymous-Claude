import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafMvpolyEq8
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Scheme.SchemeSheafComapLe2
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafIdealLe2
import Reductions.Scheme.SchemeSheafComapEq13
import Reductions.Scheme.SchemeSheafList27
import Reductions.Scheme.SchemeSheafIdealLe5
import Reductions.Scheme.SchemeSheafList36
import Reductions.Scheme.SchemeSheafRingHomLe2
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafFinsetEq6
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace SchemeSheafNs18

theorem aux_sym_7585 : schemeSheafComapDef_22.{u} := aux_lem_12125

theorem scheme_sheaf_le_lem_5 : ∀ (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData),
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
    ∀ J : X.IdealSheafData,
      (((Z.support : Set ↥X)) ⊆ ((J.support : Set ↥X))) → J ≤ Z :=
  aux_lem_10754

theorem aux_sym_9691 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ (s : T.AuxNs274) (i : ℕ),
    i ≤ s.length → AlgebraicGeometry.IsLocallyNoetherian (s.auxDef_136 i) := by
  intro T hT s i hi
  have : AlgebraicGeometry.IsNoetherian (s.auxDef_136 i) :=
    AuxNs4161.aux_lem_2317 aux_lem_22218 hT s i hi
  infer_instance

theorem aux_sym_2201 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
    ∀ [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
      [AlgebraicGeometry.LocallyOfFiniteType q],
    AuxNs2537 T.base T.aux_sym_535 T.ideal T.mult →
    AuxNs2537 T.base q (T.ideal.comap h) T.mult := by
  intro T hT Y q f _ hq _ _ h_step_43223
  subst hq
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := hT.smooth
  refine of_sheaf_lem_11 T.base (f ≫ T.aux_sym_535) ?_
  intro i hi
  rw [comap_eq_of_scheme_sheaf_lem_13 T.base T.aux_sym_535 f i T.ideal,
    ← Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, ← Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2]
  exact Scheme.IdealSheafData.comap_mono f (AuxNs2537.aux_sym_32 T.base T.aux_sym_535 h_step_43223 hi)

theorem aux_lem_33430 : schemeSheafListDef_32.{u} := by
  intro k _ _ X X₁ p _ _ π Z E aux_sym_5944 hπ _ _ _ A μ hμ hA A₁ hA₁
  have hct : A₁ = sheafComapDef_6 π Z A μ hπ hA :=
    eq_of_sheaf_comap_lem π Z A μ hπ hA A₁ hA₁
  have key := of_scheme_sheaf_lem_293 k p π Z E aux_sym_5944 hπ A μ hA
    (μ - 1) (Nat.sub_le μ 1)
  have hsub : μ - (μ - 1) = 1 := by omega
  rw [hsub, pow_one] at key
  simp only [eq_of_sheaf_lem_46]
  rw [hct]
  exact key

theorem aux_lem_28474 : schemeSheafListDef_39.{u} :=
  aux_lem_2998 aux_lem_33430

theorem aux_le_lem_1662 :
    ∀ (T : AuxNs6492.{u}) (s : T.AuxNs274) (i : ℕ), i ≤ s.length → ∀ x : ↥(s.auxDef_136 i),
      x ∈ aux_sym_2398 (s.ideal i) T.mult →
      (s.aux_sym_535 i).base x ∈ aux_sym_2398 T.ideal T.mult := by
  intro T s i
  induction i with
  | zero =>
      intro _ x hx
      rw [s.aux_sym_3230, comap_eq_of_scheme_sheaf_lem_22] at hx
      rw [AuxStruct71.aux_eq_lem_621]
      exact hx
  | succ n ih =>
      intro hn x hx
      have hn' : n < s.length := hn
      have h1 : (s.aux_sym_1013 n).base x ∈ aux_sym_2398 (s.ideal n) T.mult :=
        SchemeSheafNs2.subset_of_scheme_sheaf_lem_20 (s.aux_sym_1013 n) (s.center n)
          (s.aux_lem_28122 n hn') (s.ideal n) (s.ideal (n + 1)) T.mult
          (s.fld_2193 n hn') (s.fld_1330 n hn') hx
      have h2 := ih (le_of_lt hn') _ h1
      rw [AuxNs4161.aux_lem_5189]
      exact h2

theorem aux_sym_6798 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ (s : T.AuxNs274) (i : ℕ),
    i < s.length → ∀ x : ↥(s.auxDef_136 i),
      x ∈ (((s.center i).support : Set ↥(s.auxDef_136 i))) →
      (s.aux_sym_535 i).base x ∈ aux_sym_2398 T.ideal T.mult := by
  intro T hT s i hi x hx
  exact aux_le_lem_1662 T s i (le_of_lt hi) x (s.fld_1330 i hi hx)

theorem aux_sym_4903 : ∀ (X' X : Scheme.{u}) (φ : X' ⟶ X) (s' : AuxStruct71 X')
    (s : AuxStruct71 X), AuxNs3978 φ s' s →
    (∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.auxDef_136 i))).Nonempty) →
    (∀ i : ℕ, i < s.length → ∀ x ∈ (((s.center i).support : Set ↥(s.auxDef_136 i))),
      (s.aux_sym_535 i).base x ∈ Set.range φ.base) →
    AuxNs1146 φ s' s := by
  intro X' X φ s' s hpb aux_sym_8036 h_step_4819
  exact hpb.aux_sym_4903 (comap_lt_of_scheme_lem_4 φ s aux_sym_8036 h_step_4819)

end SchemeSheafNs18

end AuxNs6572

end
