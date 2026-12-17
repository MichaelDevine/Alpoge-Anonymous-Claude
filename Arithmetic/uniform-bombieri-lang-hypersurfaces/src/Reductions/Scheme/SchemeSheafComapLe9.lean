import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdealMem2
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafIdealIff3
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafFinsetDefs3
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem scheme_sheaf_le_lem_2 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535) →
          AuxNs3933 T.aux_sym_535 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), AuxNs5124 π Z →
              ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
                (∀ x ∈ Z.support, aux_sym_9990 J x = (c : ℕ∞)) →
                  ∀ (J' : X'.IdealSheafData),
                    schemeSheafComapDef_21 π Z ^ c * J' = J.comap π →
                      ∀ x' ∈ (schemeSheafComapDef_21 π Z).support, aux_sym_9990 J' x' ≤ (c : ℕ∞) := by
  intro T hT Z h_step_14597 h_step_32371 X' π hπ J c aux_sym_5952 J' hJ' x' hx'
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := hT.smooth
  have hN : AlgebraicGeometry.IsNoetherian T.scheme := hT.aux_lem_606
  have h_step_48183 : AlgebraicGeometry.IsLocallyNoetherian T.scheme := inferInstance
  have h_step_11252 : AlgebraicGeometry.IsLocallyNoetherian X' :=
    of_scheme_sheaf_lem_124 π Z hπ
  have hsub : (Z.support : Set ↥T.scheme) ⊆ aux_sym_2398 J c := by
    intro x hx
    exact (iff_of_sheaf_lem_16 J c x).2 (aux_sym_5952 x hx).ge
  have hI : J ≤ Z ^ c :=
    le_of_scheme_sheaf_lem_56 T.aux_sym_535 Z J T.boundary h_step_32371 c hsub
  have h_step_36675 : J' = sheafComapDef_6 π Z J c hπ hI :=
    eq_of_sheaf_comap_lem π Z J c hπ hI J' hJ'
  rw [h_step_36675]
  refine le_of_scheme_sheaf_lem_39 T.base T.aux_sym_535 π Z T.boundary
    h_step_32371 hπ J c hI x' ?_
  have h1 : π x' ∈ (Z.support : Set ↥T.scheme) :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21.1
      (by rw [← comap_eq_of_scheme_sheaf_lem_77 π Z]; exact hx')
  exact le_of_eq (aux_sym_5952 _ h1)

structure SchemeSheafStruct2 : Prop where
  fld_621 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535) →
          AuxNs3933 T.aux_sym_535 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), AuxNs5124 π Z →
              ∀ D ∈ T.boundary,
                ∀ C' : Set ↥X',
                  AuxNs1347 C' ((schemeSheafDef_9 π Z D).support : Set ↥X') →
                    ∃ (aux_sym_444 : ↥X') (C : Set ↥T.scheme),
                      C' = closure ({aux_sym_444} : Set ↥X') ∧
                        aux_sym_444 ∉ (schemeSheafComapDef_21 π Z).support ∧
                          AuxNs1347 C (D.support : Set ↥T.scheme) ∧
                            ¬ C ⊆ (Z.support : Set ↥T.scheme) ∧
                              C = closure ({π aux_sym_444} : Set ↥T.scheme)
  monomial : SchemeSheafFinsetStruct.{u}

theorem AuxNs5955.aux_lem_16230 (h : SchemeSheafStruct2.{u}) :
    AuxNs5955.{u} where
  fld_2352 := scheme_sheaf_le_lem_2
  fld_621 := h.fld_621
  monomial := h.monomial

theorem aux_le_lem_3441
    (h : SchemeSheafStruct2.{u}) (hres : AuxNs5746.{u})
    (n : ℕ) (A B : AuxNs588.{u})
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) :
    AuxStruct255 (fun d => d ≤ n) ((auxDef_8794 hres).auxDef_14051 A) A :=
  aux_le_lem_8159
    (AuxNs5955.aux_lem_16230 h) hres n A B hspec

end AuxNs6572

end
