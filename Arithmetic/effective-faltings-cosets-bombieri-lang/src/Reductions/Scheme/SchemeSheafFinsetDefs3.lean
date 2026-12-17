import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdealMem2
import Reductions.Scheme.SchemeSheafMvpolyEq7
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq9
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOption
import Reductions.General.AuxDefs
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafComap16
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafIdealEq15
import Reductions.Scheme.SchemeSheafFinsetIff2
import Reductions.Scheme.SchemeSheafContinuousEq
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafSubmoduleMem5
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafFinsetEq8
import Reductions.Scheme.SchemeSheafSubmoduleEq9
import Reductions.Scheme.SchemeSheafSubmoduleEq5
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafListEq4
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

structure SchemeSheafFinsetStruct : Prop where
  fld_1278 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (J : Finset (Fin T.boundary.length)),
        (aux_decl_433 T.boundary J).Nonempty → J.card < schemeDef_59 T.scheme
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
              ∀ D ∈ T.boundary, ∀ (x' : ↥X'),
                ∃ (U' : X'.Opens) (ε : ℕ),
                  x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
                    (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
                      (Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme) ⊆
                        (D.support : Set ↥T.scheme)) ∧
                    (D.comap π).comap U'.ι =
                      (schemeSheafDef_9 π Z D).comap U'.ι *
                        (schemeSheafComapDef_21 π Z).comap U'.ι ^ ε
  aux_sym_3488 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ C ∈ aux_decl_433 T.boundary J,
          ∀ (i : Fin T.boundary.length),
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
                  ∀ (aux_sym_444 : ↥X'), IsGenericPoint aux_sym_444 C' →
                    aux_sym_444 ∉ (schemeSheafComapDef_21 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255)).support ∧
                      ∃ C ∈ aux_decl_433 T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((schemeSheafComapDef_21 π
                                (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255)).support :
                                  Set ↥X')) ∧
                            ∀ (ξ : ↥T.scheme), IsGenericPoint ξ C → π aux_sym_444 = ξ
  aux_sym_10052 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (J : Finset (Fin T.boundary.length)),
        AlgebraicGeometry.Smooth ((sheafFinsetListDef T.boundary J).subschemeι ≫ T.aux_sym_535)
  fld_2101 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData),
        AuxNs5124 π Z →
          ∀ x' ∉ (schemeSheafComapDef_21 π Z).support,
            ∀ (A : T.scheme.IdealSheafData), aux_sym_9990 (A.comap π) x' = aux_sym_9990 A (π x')
  aux_sym_8383 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ D ∈ T.boundary, ∀ x ∈ D.support, aux_sym_9990 D x = 1

theorem aux_lem_2682 (hR : SchemeSheafFinsetStruct.{u}) :
    AuxNs4130.{u} where
  fld_1278 := hR.fld_1278
  aux_sym_3365 := by
    intro T hT Y k' hk q g hg hT' J 𝒞 h𝒞 aux_sym_9255
    exact AuxNs6572.aux_sym_3365 T hT Y k' q g hT' J 𝒞 h𝒞 aux_sym_9255
  aux_sym_4760 := hR.aux_sym_4760
  aux_sym_2162 := hR.aux_sym_2162
  fld_1014 := by
    intro T hT J 𝒞 h𝒞 aux_sym_9255
    exact AuxNs6572.i_union_eq_of_finset_lem_4 T hT J 𝒞 h𝒞 aux_sym_9255
  fld_1704 := hR.fld_1704
  aux_sym_9355 := by
    intro T hT Y k' hk q g hg hT' J C' hC'
    exact AuxNs6572.aux_sym_9355 T hT Y k' q g hT' J C' hC'
  aux_sym_9783 := by
    intro T hT Y k' hk q g hg hT' J C hC y hy
    exact AuxNs6572.aux_sym_9783 T hT Y k' q g hT' J C hC y hy
  fld_1209 := by
    intro T hT Y q h aux_sym_4595 hq hV J C' hC'
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.aux_sym_4451 Y T.base q h).AuxNs91 := by
      rw [AuxNs6492.eq_of_scheme_lem_452]
      exact hV
    have e : schemeDef_32 T Y T.base q h = schemeDef_286 T Y q h := by
      funext j
      apply Fin.ext
      rw [eq_of_scheme_lem_264, eq_of_scheme_lem_506]
    have hC'' : C' ∈ aux_decl_433 (T.aux_sym_4451 Y T.base q h).boundary
        (Finset.image (schemeDef_32 T Y T.base q h) J) := by
      rw [e]
      exact hC'
    exact AuxNs6572.aux_sym_9355 T hT Y T.base q h hV' J C' hC''
  fld_1118 := by
    intro T hT Y q h aux_sym_4595 hq hV J C hC y hy
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.aux_sym_4451 Y T.base q h).AuxNs91 := by
      rw [AuxNs6492.eq_of_scheme_lem_452]
      exact hV
    have e : schemeDef_32 T Y T.base q h = schemeDef_286 T Y q h := by
      funext j
      apply Fin.ext
      rw [eq_of_scheme_lem_264, eq_of_scheme_lem_506]
    obtain ⟨C', h_step_9386, h_step_50458, hgen⟩ :=
      AuxNs6572.aux_sym_9783 T hT Y T.base q h hV' J C hC y hy
    refine ⟨C', ?_, h_step_50458, hgen⟩
    rw [← e]
    exact h_step_9386
  aux_sym_1748 := by
    intro T hT J C hC C' hC' aux_sym_8036
    exact AuxNs6572.of_finset_lem_232 T J (hR.aux_sym_10052 T hT J) C C' hC hC' aux_sym_8036
  aux_sym_3284 := by
    intro T hT J
    exact AuxNs6572.aux_sym_3284 T hT J
  aux_sym_3488 := hR.aux_sym_3488
  fld_1489 := hR.fld_1489
  fld_87 := by
    intro T hT s i hi
    have h := AuxNs6492.aux_le_lem_3043 AuxNs6572.aux_lem_19825 hT s i hi
    rwa [AuxNs6492.aux_eq_lem_7898] at h
  aux_sym_10052 := hR.aux_sym_10052
  fld_2573 := by
    intro T hT s i hi
    exact AuxNs6492.AuxNs91.aux_sym_217 AuxNs6572.aux_lem_22218 hT s i hi
  fld_2402 := by
    intro T hT I hI
    exact AuxNs6572.le_of_sheaf_lem_11 T hT I hI
  fld_2101 := hR.fld_2101
  aux_sym_8383 := hR.aux_sym_8383
  fld_816 := by
    intro T hT J 𝒞 h𝒞
    exact AuxNs6572.i_union_of_finset_lem_2 T hT J (hR.aux_sym_10052 T hT J) 𝒞 h𝒞
  fld_2172 := by
    intro T hT E' hE
    apply AuxNs6492.aux_lem_28706 <;> assumption

structure AuxNs5955 : Prop where
  fld_2352 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535) →
          AuxNs3933 T.aux_sym_535 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), AuxNs5124 π Z →
              ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
                (∀ x ∈ Z.support, aux_sym_9990 J x = (c : ℕ∞)) →
                  ∀ (J' : X'.IdealSheafData),
                    schemeSheafComapDef_21 π Z ^ c * J' = J.comap π →
                      ∀ x' ∈ (schemeSheafComapDef_21 π Z).support, aux_sym_9990 J' x' ≤ (c : ℕ∞)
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

theorem aux_lem_30522 (hR : AuxNs5955.{u}) : AuxNs4678.{u} where
  aux_sym_958 := AuxNs6572.aux_sym_958
  fld_1045 := by
    intro T hT Z h_step_14597 h_step_32371 X' π hπ J c h_step_26621 J' aux_sym_6778 C' hC'
    have := hT.charZero
    have := hT.smooth
    have := hT.aux_lem_606
    have := AuxNs6572.of_scheme_sheaf_lem_124 π Z hπ
    refine AuxNs6572.subset_of_scheme_sheaf_lem_32 T.aux_sym_535 Z T.boundary h_step_32371 π hπ
      J c h_step_26621 J' aux_sym_6778 C' hC'.1 hC'.2.1 ?_
    intro S hirr hsub hsup
    exact hC'.2.2 S hirr hsup hsub
  fld_576 := by
    intro T hT L hL h_step_51729 f I y
    have := hT.charZero
    have := hT.smooth
    exact AuxNs6572.scheme_comap_of_sheaf_lem_17 T.aux_sym_535 (CommRingCat.ofHom f) I y
  fld_2352 := hR.fld_2352
  fld_1603 := by
    intro T hT L hL h_step_51729 f hV M N hs
    exact AuxNs6572.sheaf_comap_of_list_lem_2
      (CategoryTheory.Limits.pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) hs
  fld_1250 := by
    intro T hT Y q h aux_sym_4595 hq hV M N hs
    exact AuxNs6572.sheaf_comap_of_list_lem h hs
  fld_1749 := by
    intro T hT
    have := hT.charZero
    have := hT.smooth
    have := hT.fld_2769
    have := hT.fld_16
    have := hT.aux_lem_606
    exact AuxNs6572.sheaf_exists_of_scheme_list_lem T.aux_sym_535 T.boundary hT.aux_sym_2968 T.ideal
      hT.fld_1223
  fld_909 := by
    intro T hT M N M' N' hs hs'
    have := hT.charZero
    have := hT.smooth
    have := hT.fld_2769
    have := hT.fld_16
    have := hT.aux_lem_606
    exact AuxNs6572.eq_of_scheme_sheaf_lem_372 T.aux_sym_535 T.boundary hT.aux_sym_2968
      hT.fld_1223 hs hs'
  fld_621 := hR.fld_621
  fld_1983 := aux_lem_2682 hR.monomial

theorem aux_le_lem_8159 (hR : AuxNs5955.{u})
    (hres : AuxNs5746.{u}) (n : ℕ) (A B : AuxNs588.{u})
    (hspec : AuxNs3079 (fun d => d ≤ n) A B) :
    AuxStruct255 (fun d => d ≤ n) ((auxDef_8794 hres).auxDef_14051 A) A :=
  SchemeSheafNs7.aux_le_lem_2713 (aux_lem_30522 hR) hres n A B hspec

end AuxNs6572

end
