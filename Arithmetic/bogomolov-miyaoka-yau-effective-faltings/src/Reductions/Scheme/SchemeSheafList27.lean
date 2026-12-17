import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafComapEq13
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def schemeSheafListDef_27 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    AuxNs5816 k p A μ →
    (∀ x : ↥P, aux_sym_9990 A x ≤ (μ : ℕ∞)) →
    ∀ (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData),
      AuxNs918 p (H₁ :: N) → AuxNs918 p (H₂ :: N) →
      AuxNs4589 k p A μ H₁ → AuxNs4589 k p A μ H₂ →
      ∃ (V : Scheme.{u}) (ψ₁ ψ₂ : V ⟶ P) (_ : AlgebraicGeometry.Etale ψ₁)
        (_ : AlgebraicGeometry.Etale ψ₂)
        (_ : AlgebraicGeometry.QuasiCompact (ψ₁ ≫ p))
        (hft : AlgebraicGeometry.LocallyOfFiniteType (ψ₁ ≫ p)),
        ψ₁ ≫ p = ψ₂ ≫ p ∧
        aux_sym_2398 A μ ⊆ Set.range ψ₁.base ∧
        aux_sym_2398 A μ ⊆ Set.range ψ₂.base ∧
        A.comap ψ₁ = A.comap ψ₂ ∧
        H₁.comap ψ₁ = H₂.comap ψ₂ ∧
        N.map (fun D => D.comap ψ₁) = N.map (fun D => D.comap ψ₂) ∧
        (@sheafDef_2 k _ _ V (ψ₁ ≫ p) hft (A.comap ψ₁) μ).subschemeι ≫ ψ₁ =
          (@sheafDef_2 k _ _ V (ψ₁ ≫ p) hft (A.comap ψ₁) μ).subschemeι ≫ ψ₂

def schemeSheafListDef_39 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (V : Scheme.{u})
      (q : V ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
      [AlgebraicGeometry.LocallyOfFiniteType q]
      (A' : V.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    ∀ (E' : List V.IdealSheafData) (u : AuxNs4161 q A' μ E'),
      (∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.auxDef_136 i)) →
      (∀ i : ℕ, i < u.length → ∀ J : (u.auxDef_136 i).IdealSheafData,
        (((u.center i).support : Set ↥(u.auxDef_136 i)) ⊆ ((J.support : Set ↥(u.auxDef_136 i)))) →
        J ≤ u.center i) →
      ∃ c : ∀ i : ℕ, (u.auxDef_136 i).IdealSheafData,
        c 0 = (sheafDef_2 k q A' μ).comap u.isoZero.hom ∧
        (∀ i : ℕ, i < u.length →
          schemeSheafComapDef_21 (u.aux_sym_1013 i) (u.center i) * c (i + 1) =
            (c i).comap (u.aux_sym_1013 i)) ∧
        (∀ i : ℕ, i < u.length → c i ≤ u.center i)

namespace AuxNs6528

structure AuxNs1972 : Prop where
  fld_2505 : schemeSheafListDef_39.{u}
  aux_sym_6798 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ (s : T.AuxNs274) (i : ℕ),
    i < s.length → ∀ x : ↥(s.auxDef_136 i),
      x ∈ (((s.center i).support : Set ↥(s.auxDef_136 i))) →
      (s.aux_sym_535 i).base x ∈ aux_sym_2398 T.ideal T.mult
  aux_sym_2201 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
      ∀ [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
        [AlgebraicGeometry.LocallyOfFiniteType q],
      AuxNs2537 T.base T.aux_sym_535 T.ideal T.mult →
      AuxNs2537 T.base q (T.ideal.comap h) T.mult
  aux_sym_6173 : ∀ (V P : Scheme.{u}) (f : V ⟶ P) [AlgebraicGeometry.Etale f]
      [AlgebraicGeometry.IsLocallyNoetherian P],
      topologicalKrullDim ↥P < ⊤ → schemeDef_59 V ≤ schemeDef_59 P
  aux_sym_9691 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ (s : T.AuxNs274) (i : ℕ),
    i ≤ s.length → AlgebraicGeometry.IsLocallyNoetherian (s.auxDef_136 i)
  aux_sym_7585 : schemeSheafComapDef_22.{u}
  scheme_fld_12 : ∀ (k : Type u) [Field k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData),
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
      ∀ J : X.IdealSheafData,
        (((Z.support : Set ↥X)) ⊆ ((J.support : Set ↥X))) → J ≤ Z
  fld_697 : schemeSheafListDef_27.{u}
  aux_sym_4903 : ∀ (X' X : Scheme.{u}) (φ : X' ⟶ X) (s' : AuxStruct71 X')
      (s : AuxStruct71 X), AuxNs3978 φ s' s →
      (∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.auxDef_136 i))).Nonempty) →
      (∀ i : ℕ, i < s.length → ∀ x ∈ (((s.center i).support : Set ↥(s.auxDef_136 i))),
        (s.aux_sym_535 i).base x ∈ Set.range φ.base) →
      AuxNs1146 φ s' s
  scheme_fld_9 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.aux_sym_535 = q → (T.aux_sym_1880 Y q h).AuxNs91

end AuxNs6528

end AuxNs6572

end
