import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafComap16
import Reductions.Scheme.SchemeSheafFinsetDefs3
import Reductions.Scheme.SchemeSheafComapLe9
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafIdealEq15
import Reductions.Scheme.SchemeSheafFinsetLt
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafComapEq12
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

namespace SchemeSheafNs10

structure AuxStruct276 : Prop where
  aux_sym_4760 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ aux_decl_433 T.boundary J,
          ∀ (aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            AlgebraicGeometry.Smooth
              ((schemeSheafFinsetDef_4 T.boundary J 𝒞 aux_sym_9255).subschemeι ≫ T.aux_sym_535)
  aux_sym_2162 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ aux_decl_433 T.boundary J,
          ∀ (aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            AuxNs3933 T.aux_sym_535 (schemeSheafFinsetDef_4 T.boundary J 𝒞 aux_sym_9255) T.boundary
  fld_1704 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535) →
          AuxNs3933 T.aux_sym_535 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), AuxNs5124 π Z →
              ∀ D ∈ T.boundary,
                ∀ x' : ↥X',
                  ∃ (U' : X'.Opens) (ε : ℕ),
                    x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
                      (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
                        (Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)
                          ⊆ (D.support : Set ↥T.scheme)) ∧
                      (D.comap π).comap U'.ι =
                        (schemeSheafDef_9 π Z D).comap U'.ι *
                          (schemeSheafComapDef_21 π Z).comap U'.ι ^ ε
  aux_sym_3488 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ C ∈ aux_decl_433 T.boundary J,
          ∀ i : Fin T.boundary.length,
            C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J
  fld_1489 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ aux_decl_433 T.boundary J₀,
          ∀ (aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞))
            (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
            AuxNs5124 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ aux_decl_433
                    (schemeSheafListDef_23 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) T.boundary)
                    (Finset.image
                      (schemeSheafListDef_12 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) T.boundary) J),
                  ∀ aux_sym_444 : ↥X', IsGenericPoint aux_sym_444 C' →
                    aux_sym_444 ∉ (schemeSheafComapDef_21 π
                        (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255)).support ∧
                      ∃ C ∈ aux_decl_433 T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((schemeSheafComapDef_21 π
                                (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255)).support :
                                  Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π aux_sym_444 = ξ

theorem aux_lem_21036 (h : AuxStruct276.{u}) : SchemeSheafFinsetStruct.{u} where
  fld_1278 := SchemeSheafNs15.card_lt_of_finset_lem_2
  aux_sym_4760 := h.aux_sym_4760
  aux_sym_2162 := h.aux_sym_2162
  fld_1704 := h.fld_1704
  aux_sym_3488 := h.aux_sym_3488
  fld_1489 := h.fld_1489
  aux_sym_10052 := SchemeSheafNs8.aux_sym_10052
  fld_2101 := fun T hT X' π Z hπ x' hx' A =>
    comap_eq_of_scheme_sheaf_lem_103 T hT Z X' π hπ x' hx' A
  aux_sym_8383 := SchemeSheafNs8.aux_sym_8383

end SchemeSheafNs10

namespace SchemeSheafNs4

structure AuxStruct276 : Prop extends SchemeSheafNs10.AuxStruct276.{u} where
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

theorem aux_lem_28630 (h : AuxStruct276.{u}) : SchemeSheafStruct2.{u} where
  fld_621 := h.fld_621
  monomial := SchemeSheafNs10.aux_lem_21036 h.toAuxStruct276

theorem aux_le_lem_2713 (h : AuxStruct276.{u})
    (hres : AuxNs5746.{u})
    (n : ℕ) (A B : AuxNs588.{u})
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) :
    AuxStruct255 (fun d => d ≤ n) ((auxDef_8794 hres).auxDef_14051 A) A :=
  aux_le_lem_3441
    (aux_lem_28630 h) hres n A B hspec

end SchemeSheafNs4

end AuxNs6572
