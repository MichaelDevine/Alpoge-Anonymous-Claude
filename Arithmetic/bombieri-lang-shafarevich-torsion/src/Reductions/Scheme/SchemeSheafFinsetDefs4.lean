import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafFinsetIff
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafFinsetDefs
import Reductions.Scheme.SchemeSheafFinsetDefs3
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset9
import Reductions.Scheme.SchemeSheafMvpolyIff
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs4871

structure AuxStruct276 : Prop where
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

theorem aux_lem_24989 (h : AuxStruct276.{u}) :
    SchemeSheafNs4.AuxStruct276.{u} where
  aux_sym_4760 := SchemeSheafNs23.aux_sym_4760
  aux_sym_2162 := SchemeSheafNs23.aux_sym_2162
  fld_1704 := _root_.AuxNs6572.scheme_sheaf_iff_lem
  aux_sym_3488 := _root_.AuxNs6572.aux_sym_3488
  fld_1489 := h.fld_1489
  fld_621 := h.fld_621

theorem aux_le_lem_2713 (h : AuxStruct276.{u})
    (hres : AuxNs5746.{u})
    (n : ℕ) (A B : AuxNs588.{u})
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) :
    AuxStruct255 (fun d => d ≤ n) ((auxDef_8794 hres).auxDef_14051 A) A :=
  SchemeSheafNs4.aux_le_lem_2713
    (aux_lem_24989 h) hres n A B hspec

end AuxNs4871

end AuxNs6572

end
