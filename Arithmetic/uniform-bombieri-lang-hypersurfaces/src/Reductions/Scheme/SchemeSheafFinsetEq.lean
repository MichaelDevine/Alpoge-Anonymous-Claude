import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafFinsetIff
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafSubmoduleSurjective
import Reductions.Scheme.SchemeSheafListEq21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeISupMem
import Reductions.Scheme.SchemeSheafContinuousMem
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafContinuousSubset
import Reductions.Scheme.SchemeSheafFinset9
import Reductions.Scheme.SchemeSheafIdealEq15
import Reductions.Scheme.SchemeSheafFinsetIff2
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem eq_of_scheme_sheaf_lem_60 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (i : ℕ) (hi : i < L.length)
    (hi' : i < (L.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z]).length) :
    (L.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z])[i]'hi'
      = schemeSheafDef_9 π Z (L[i]'hi) := by
  have h1 : i < (L.map (schemeSheafDef_9 π Z)).length := by
    rw [List.length_map]; exact hi
  exact (List.getElem_append_left h1).trans (List.getElem_map _)

private theorem eq_of_scheme_sheaf_lem_9 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (hi' : L.length < (L.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z]).length) :
    (L.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z])[L.length]'hi'
      = schemeSheafComapDef_21 π Z := by
  simp [List.getElem_append_right]

theorem eq_of_scheme_sheaf_lem_218 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    (schemeSheafListDef_23 π Z L).get (schemeSheafListDef_12 π Z L j) = schemeSheafDef_9 π Z (L.get j) := by
  simp only [List.get_eq_getElem]
  exact eq_of_scheme_sheaf_lem_60 π Z L (j : ℕ) j.isLt _

theorem iff_of_scheme_sheaf_lem_38 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (y : ↥Y) :
    y ∈ (sheafFinsetListDef L J).support ↔ ∀ j ∈ J, y ∈ (L.get j).support := by
  have hsup : ∀ A B : Y.IdealSheafData,
      y ∈ (A ⊔ B).support ↔ y ∈ A.support ∧ y ∈ B.support := by
    intro A B
    rw [Scheme.IdealSheafData.support_sup]
    exact Iff.rfl
  rw [i_sup_eq_of_sheaf_finset_lem]
  induction J using Finset.induction_on with
  | empty =>
      have hbot : (⨆ j ∈ (∅ : Finset (Fin L.length)), L.get j) = ⊥ := by simp
      rw [hbot]
      constructor
      · intro _ j hj
        exact absurd hj (Finset.notMem_empty j)
      · intro _
        rw [local_ring_iff_of_sheaf_lem, sheaf_eq_lem_7]
        exact bot_le
  | insert a s _ ih =>
      rw [Finset.iSup_insert, hsup, Finset.forall_mem_insert]
      exact and_congr_right fun _ => ih

theorem iff_of_scheme_sheaf_lem_34 {X X' : Scheme.{u}}
    [IsLocallyNoetherian X'] (π : X' ⟶ X) (Z D : X.IdealSheafData) (x' : ↥X')
    (hx' : π x' ∉ Z.support) :
    x' ∈ (schemeSheafDef_9 π Z D).support ↔ π x' ∈ D.support := by
  have hsupp : ((schemeSheafDef_9 π Z D).support : Set ↥X') =
      closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X))) :=
    of_scheme_sheaf_lem_252 π Z D
  constructor
  · intro hx
    have h1 : x' ∈ closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X))) := by
      have h0 : x' ∈ ((schemeSheafDef_9 π Z D).support : Set ↥X') := hx
      rw [hsupp] at h0
      exact h0
    have h2 : closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X)))
        ⊆ ⇑π.base ⁻¹' ((D.support : Set ↥X)) := by
      refine closure_minimal (fun y hy => hy.1) ?_
      exact (Scheme.IdealSheafData.support D).isClosed.preimage π.base.hom.continuous
    exact h2 h1
  · intro hx
    have h3 : x' ∈ ⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X)) := ⟨hx, hx'⟩
    have h4 := subset_closure h3
    rw [← hsupp] at h4
    exact h4

theorem finset_iff_of_scheme_sheaf_lem_2 (T : AuxNs6492.{u}) (X' : Scheme.{u})
    (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (J : Finset (Fin T.boundary.length)) (x' : ↥X') :
    x' ∈ (sheafFinsetListDef (schemeSheafListDef_23 π Z T.boundary)
            (Finset.image (schemeSheafListDef_12 π Z T.boundary) J)).support ↔
      ∀ j ∈ J, x' ∈ (schemeSheafDef_9 π Z (T.boundary.get j)).support := by
  rw [iff_of_scheme_sheaf_lem_38]
  constructor
  · intro h j hj
    have h1 := h (schemeSheafListDef_12 π Z T.boundary j) (Finset.mem_image_of_mem _ hj)
    rwa [eq_of_scheme_sheaf_lem_218] at h1
  · intro h j' hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [eq_of_scheme_sheaf_lem_218]
    exact h j hj

private theorem iff_of_scheme_sheaf_lem_26 {X X' : Scheme.{u}} [IsLocallyNoetherian X']
    (π : X' ⟶ X) (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J : Finset (Fin L.length)) (x' : ↥X') (hx' : π x' ∉ Z.support) :
    x' ∈ (sheafFinsetListDef (schemeSheafListDef_23 π Z L) (J.image (schemeSheafListDef_12 π Z L))).support ↔
      π x' ∈ (sheafFinsetListDef L J).support := by
  rw [iff_of_scheme_sheaf_lem_38, iff_of_scheme_sheaf_lem_38]
  constructor
  · intro h j hj
    have h1 := h (schemeSheafListDef_12 π Z L j) (Finset.mem_image_of_mem _ hj)
    rw [eq_of_scheme_sheaf_lem_218] at h1
    exact (iff_of_scheme_sheaf_lem_34 π Z (L.get j) x' hx').mp h1
  · intro h j' hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [eq_of_scheme_sheaf_lem_218]
    exact (iff_of_scheme_sheaf_lem_34 π Z (L.get j) x' hx').mpr (h j hj)

private theorem of_scheme_sheaf_lem_207
    (T : AuxNs6492.{u}) (Z : T.scheme.IdealSheafData)
    (h_step_42468 : AuxNs3933 T.aux_sym_535 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : AuxNs5124 π Z)
    [IsLocallyNoetherian X'] [NoetherianSpace ↥X']
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥X')
    (h_step_21357 : IsIrreducible C')
    (h_step_9847 : C' ⊆ (↑(sheafFinsetListDef (schemeSheafListDef_23 π Z T.boundary)
        (J.image (schemeSheafListDef_12 π Z T.boundary))).support : Set ↥X'))
    (h_step_16302 : ∀ D : Set ↥X', IsIrreducible D → C' ⊆ D →
        D ⊆ (↑(sheafFinsetListDef (schemeSheafListDef_23 π Z T.boundary)
          (J.image (schemeSheafListDef_12 π Z T.boundary))).support : Set ↥X') → D = C')
    (aux_sym_444 : ↥X') (h_step_26704 : IsGenericPoint aux_sym_444 C') :
    aux_sym_444 ∉ (schemeSheafComapDef_21 π Z).support := by
  intro hmem
  have h_step_18753 : π aux_sym_444 ∈ Z.support := by
    have h0 : aux_sym_444 ∈ (↑(Z.comap π).support : Set ↥X') := hmem
    rw [comap_eq_of_scheme_sheaf_lem_187 π Z] at h0
    exact h0
  have h_step_15139 : aux_sym_444 ∈ (sheafFinsetListDef (schemeSheafListDef_23 π Z T.boundary)
      (J.image (schemeSheafListDef_12 π Z T.boundary))).support := h_step_9847 h_step_26704.mem
  have hpos := of_scheme_sheaf_lem_93
    T.aux_sym_535 π Z T.boundary hπ h_step_42468 aux_sym_444 h_step_18753
  obtain ⟨U, h_step_15269, m, c, a, hinj, hnone, hsome⟩ := hpos
  have hlen : (T.boundary.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z]).length
      = T.boundary.length + 1 := by simp
  have hnlt : T.boundary.length
      < (T.boundary.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z]).length := by
    rw [hlen]; exact Nat.lt_succ_self _
  have h_step_8472 :
      (T.boundary.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z])[T.boundary.length]'hnlt
        = schemeSheafComapDef_21 π Z := eq_of_scheme_sheaf_lem_9 π Z T.boundary hnlt
  have hexists : ∃ t : Fin m, a T.boundary.length = some t := by
    cases hh : a T.boundary.length with
    | none =>
        exfalso
        have h0 := hnone T.boundary.length hnlt hh
        rw [h_step_8472] at h0
        exact of_scheme_sheaf_lem_238 (schemeSheafComapDef_21 π Z) U aux_sym_444 h_step_15269 h0 hmem
    | some t => exact ⟨t, rfl⟩
  obtain ⟨t₀, h_step_31671⟩ := hexists
  have h_step_28846 : schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z) U = c.finsetDef_119 {t₀} := by
    have h0 := hsome T.boundary.length hnlt t₀ h_step_31671
    rwa [h_step_8472] at h0
  have h_step_43947 : ∀ j : Fin T.boundary.length, ∃ t : Fin m,
      j ∈ J → (a (j : ℕ) = some t ∧
        schemeSheafComapDef_13 (schemeSheafDef_9 π Z (T.boundary.get j)) U = c.finsetDef_119 {t}) := by
    intro j
    by_cases hj : j ∈ J
    · have h_step_19727 : (j : ℕ)
          < (T.boundary.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z]).length := by
        rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
      have h_step_51467 : (T.boundary.map (schemeSheafDef_9 π Z)
            ++ [schemeSheafComapDef_21 π Z])[(j : ℕ)]'h_step_19727
          = schemeSheafDef_9 π Z (T.boundary.get j) := by
        rw [List.get_eq_getElem]
        exact eq_of_scheme_sheaf_lem_60 π Z T.boundary (j : ℕ) j.isLt h_step_19727
      have h_step_30484 : aux_sym_444 ∈ (schemeSheafDef_9 π Z (T.boundary.get j)).support :=
        (finset_iff_of_scheme_sheaf_lem_2 T X' π Z J aux_sym_444).mp h_step_15139 j hj
      cases hh : a (j : ℕ) with
      | none =>
          exfalso
          have h0 := hnone (j : ℕ) h_step_19727 hh
          rw [h_step_51467] at h0
          exact of_scheme_sheaf_lem_238 _ U aux_sym_444 h_step_15269 h0 h_step_30484
      | some t =>
          refine ⟨t, fun _ => ⟨rfl, ?_⟩⟩
          have h0 := hsome (j : ℕ) h_step_19727 t hh
          rwa [h_step_51467] at h0
    · exact ⟨t₀, fun h => absurd h hj⟩
  choose h_step_2704 h_step_12097 using h_step_43947
  have h_step_35220 : t₀ ∉ J.image h_step_2704 := by
    intro hcon
    obtain ⟨j, hj, h_step_15035⟩ := Finset.mem_image.mp hcon
    have h1 : a (j : ℕ) = some t₀ := by rw [(h_step_12097 j hj).1, h_step_15035]
    have h_step_19727 : (j : ℕ)
        < (T.boundary.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z]).length := by
      rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
    have h2 := hinj (j : ℕ) h_step_19727 T.boundary.length hnlt t₀ h1 h_step_31671
    exact absurd h2 (Nat.ne_of_lt j.isLt)
  have h_step_31760 : schemeSheafComapDef_13 (sheafFinsetListDef (schemeSheafListDef_23 π Z T.boundary)
        (J.image (schemeSheafListDef_12 π Z T.boundary))) U
      = ⨆ j' ∈ J.image (schemeSheafListDef_12 π Z T.boundary),
          schemeSheafComapDef_13 ((schemeSheafListDef_23 π Z T.boundary).get j') U := by
    rw [i_sup_eq_of_sheaf_finset_lem]
    exact SchemeSheafNs8.i_sup_eq_of_scheme_sheaf_lem U
      (fun j' => (schemeSheafListDef_23 π Z T.boundary).get j') _
  have h_step_48856 : (⨆ j' ∈ J.image (schemeSheafListDef_12 π Z T.boundary),
          schemeSheafComapDef_13 ((schemeSheafListDef_23 π Z T.boundary).get j') U)
      = ⨆ j ∈ J, schemeSheafComapDef_13
          ((schemeSheafListDef_23 π Z T.boundary).get (schemeSheafListDef_12 π Z T.boundary j)) U :=
    Finset.iSup_finset_image
  have h_step_40778 : (⨆ j ∈ J, schemeSheafComapDef_13
          ((schemeSheafListDef_23 π Z T.boundary).get (schemeSheafListDef_12 π Z T.boundary j)) U)
      = ⨆ j ∈ J, c.finsetDef_119 {h_step_2704 j} := by
    refine iSup_congr fun j => iSup_congr fun hj => ?_
    rw [eq_of_scheme_sheaf_lem_218]
    exact (h_step_12097 j hj).2
  have h_step_38081 : (⨆ j ∈ J, c.finsetDef_119 {h_step_2704 j}) = c.finsetDef_119 (J.image h_step_2704) := by
    rw [SchemeSheafNs8.i_sup_eq_of_scheme_finset_lem, Finset.iSup_finset_image]
  have hZU : schemeSheafComapDef_13 (sheafFinsetListDef (schemeSheafListDef_23 π Z T.boundary)
        (J.image (schemeSheafListDef_12 π Z T.boundary))) U = c.finsetDef_119 (J.image h_step_2704) :=
    h_step_31760.trans (h_step_48856.trans (h_step_40778.trans h_step_38081))
  obtain ⟨O, h_step_23690, h_step_17529, h_step_51658⟩ := aux_subset_lem_178
    ((↑(sheafFinsetListDef (schemeSheafListDef_23 π Z T.boundary)
        (J.image (schemeSheafListDef_12 π Z T.boundary))).support : Set ↥X'))
    (Scheme.IdealSheafData.support (sheafFinsetListDef (schemeSheafListDef_23 π Z T.boundary)
      (J.image (schemeSheafListDef_12 π Z T.boundary)))).isClosed C' h_step_21357 h_step_9847 h_step_16302
  have h_step_29925 : aux_sym_444 ∈ O := by
    obtain ⟨y, h_step_33697, hyA⟩ := h_step_17529
    exact (h_step_26704.mem_open_set_iff h_step_23690).mpr ⟨y, h_step_51658 ⟨h_step_33697, hyA⟩, h_step_33697⟩
  obtain ⟨V, h_step_27327, h_step_29619⟩ :=
    AlgebraicGeometry.Scheme.le_of_scheme_lem_33 (X := X') (x := aux_sym_444)
      (U := U ⊓ ⟨O, h_step_23690⟩) ⟨h_step_15269, h_step_29925⟩
  have hVU : (V : X'.Opens) ≤ U := le_trans h_step_29619 inf_le_left
  have h_step_14523 : schemeSheafComapDef_13 (sheafFinsetListDef (schemeSheafListDef_23 π Z T.boundary)
        (J.image (schemeSheafListDef_12 π Z T.boundary))) (V : X'.Opens)
      = (c.aux_decl_105 hVU).finsetDef_119 (J.image h_step_2704) :=
    eq_of_sheaf_finset_lem_3 hVU c _ _ hZU
  have h_step_41553 : schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z) (V : X'.Opens)
      = (c.aux_decl_105 hVU).finsetDef_119 {t₀} :=
    eq_of_sheaf_finset_lem_3 hVU c _ _ h_step_28846
  refine subset_of_scheme_sheaf_lem_18 (π ≫ T.aux_sym_535) V.2
    (c.aux_decl_105 hVU) _ _ (J.image h_step_2704) t₀ h_step_35220 h_step_14523 h_step_41553 aux_sym_444 h_step_27327 h_step_15139 ?_
  rintro x ⟨hxA, hxV⟩
  have h_step_52958 := h_step_29619 hxV
  have h_step_30374 : x ∈ O := h_step_52958.2
  have hCE : C' ⊆ (↑(schemeSheafComapDef_21 π Z).support : Set ↥X') :=
    (h_step_26704.mem_closed_set_iff
      (Scheme.IdealSheafData.support (schemeSheafComapDef_21 π Z)).isClosed).mp hmem
  exact hCE (h_step_51658 ⟨h_step_30374, hxA⟩)

theorem scheme_finset_eq_lem_3 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ aux_decl_433 T.boundary J₀,
          ∀ (aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞)) (X' : Scheme.{u})
            (π : X' ⟶ T.scheme),
            AuxNs5124 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ aux_decl_433
                      (schemeSheafListDef_23 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) T.boundary)
                      (Finset.image
                        (schemeSheafListDef_12 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) T.boundary) J),
                  ∀ aux_sym_444 : ↥X', IsGenericPoint aux_sym_444 C' →
                    aux_sym_444 ∉ (schemeSheafComapDef_21 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255)).support ∧
                      ∃ C ∈ aux_decl_433 T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              (↑(schemeSheafComapDef_21 π
                                  (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255)).support : Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π aux_sym_444 = ξ := by
  intro T hT J₀ 𝒞 h𝒞 aux_sym_9255 X' π hπ J C' hC' aux_sym_444 h_step_26704
  have : IsNoetherian T.scheme := hT.aux_lem_606
  have : IsNoetherian X' := of_scheme_sheaf_lem_34 hπ
  have : IsLocallyNoetherian X' := inferInstance
  have : NoetherianSpace ↥X' := inferInstance
  obtain ⟨h_step_21357, h_step_9847, h_step_16302⟩ := hC'
  have h_step_42468 : AuxNs3933 T.aux_sym_535 (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) T.boundary :=
    SchemeSheafNs23.aux_sym_2162 T hT J₀ 𝒞 h𝒞 aux_sym_9255
  have h_step_29443 : aux_sym_444 ∉ (schemeSheafComapDef_21 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255)).support :=
    of_scheme_sheaf_lem_207 T _ h_step_42468 X' π hπ J C' h_step_21357 h_step_9847 h_step_16302 aux_sym_444 h_step_26704
  have h_step_47410 : π aux_sym_444 ∉ (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255).support := by
    intro hcon
    apply h_step_29443
    have h0 : aux_sym_444 ∈ (↑((schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255).comap π).support : Set ↥X') := by
      rw [comap_eq_of_scheme_sheaf_lem_187]
      exact hcon
    exact h0
  have h_step_15139 : aux_sym_444 ∈ (sheafFinsetListDef
      (schemeSheafListDef_23 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) T.boundary)
      (J.image (schemeSheafListDef_12 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) T.boundary))).support :=
    h_step_9847 h_step_26704.mem
  have h_step_50307 : π aux_sym_444 ∈ (sheafFinsetListDef T.boundary J).support :=
    (iff_of_scheme_sheaf_lem_26 π _ T.boundary J aux_sym_444 h_step_47410).mp h_step_15139
  have h_step_47280 : IsClosed ((sheafFinsetListDef T.boundary J).support : Set ↥T.scheme) :=
    (Scheme.IdealSheafData.support (sheafFinsetListDef T.boundary J)).isClosed
  have h_step_14011 : closure ({π aux_sym_444} : Set ↥T.scheme)
      ⊆ ((sheafFinsetListDef T.boundary J).support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_step_50307) h_step_47280
  have hmax : ∀ D : Set ↥T.scheme, IsIrreducible D → closure ({π aux_sym_444} : Set ↥T.scheme) ⊆ D →
      D ⊆ ((sheafFinsetListDef T.boundary J).support : Set ↥T.scheme) →
      D = closure ({π aux_sym_444} : Set ↥T.scheme) := by
    intro D h_step_1131 hCD hDA
    obtain ⟨η, h_step_47693⟩ : ∃ η : ↥T.scheme, IsGenericPoint η (closure D) :=
      QuasiSober.sober (IsIrreducible.closure h_step_1131) isClosed_closure
    have h_step_3191 : π aux_sym_444 ∈ closure D :=
      subset_closure (hCD (subset_closure (Set.mem_singleton _)))
    have h_step_16725 : η ∉ (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255).support := by
      intro hcon
      apply h_step_47410
      have h1 : closure D
          ⊆ (↑(schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255).support : Set ↥T.scheme) := by
        rw [← h_step_47693]
        exact closure_minimal (Set.singleton_subset_iff.mpr hcon)
          (Scheme.IdealSheafData.support (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255)).isClosed
      exact h1 h_step_3191
    have hs : π aux_sym_444 ∈ closure ({η} : Set ↥T.scheme) := by
      rw [h_step_47693]; exact h_step_3191
    obtain ⟨x, h_step_19527, h_step_9858⟩ := eq_of_scheme_sheaf_lem_277 π
      (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) hπ η h_step_16725 aux_sym_444 h_step_47410 hs
    have h_step_8226 : π x ∉ (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255).support := by
      rw [h_step_19527]; exact h_step_16725
    have h_step_44455 : x ∈ (sheafFinsetListDef
        (schemeSheafListDef_23 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) T.boundary)
        (J.image (schemeSheafListDef_12 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) T.boundary))).support := by
      refine (iff_of_scheme_sheaf_lem_26 π _ T.boundary J x h_step_8226).mpr ?_
      have h1 : π x ∈ closure D := by
        rw [h_step_19527]; exact h_step_47693.mem
      exact (closure_minimal hDA h_step_47280) h1
    have h_step_50121 : closure ({x} : Set ↥X') ⊆ (↑(sheafFinsetListDef
        (schemeSheafListDef_23 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) T.boundary)
        (J.image (schemeSheafListDef_12 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) T.boundary))).support
          : Set ↥X') :=
      closure_minimal (Set.singleton_subset_iff.mpr h_step_44455)
        (Scheme.IdealSheafData.support (sheafFinsetListDef
          (schemeSheafListDef_23 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) T.boundary)
          (J.image (schemeSheafListDef_12 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) T.boundary)))).isClosed
    have h_step_4504 : C' ⊆ closure ({x} : Set ↥X') :=
      (h_step_26704.mem_closed_set_iff isClosed_closure).mp h_step_9858
    have h_step_26810 : closure ({x} : Set ↥X') = C' :=
      h_step_16302 _ (IsIrreducible.closure isIrreducible_singleton) h_step_4504 h_step_50121
    have h_step_16718 : x ∈ C' := by
      rw [← h_step_26810]; exact subset_closure (Set.mem_singleton x)
    have h_step_41676 : x ∈ closure ({aux_sym_444} : Set ↥X') := by
      rw [h_step_26704.def]
      exact h_step_16718
    have h_step_20601 : π x ∈ closure ({π aux_sym_444} : Set ↥T.scheme) := by
      have hsub : closure ({aux_sym_444} : Set ↥X')
          ⊆ ⇑π.base ⁻¹' closure ({π aux_sym_444} : Set ↥T.scheme) := by
        refine closure_minimal (Set.singleton_subset_iff.mpr ?_) ?_
        · exact subset_closure (Set.mem_singleton _)
        · exact isClosed_closure.preimage π.base.hom.continuous
      exact hsub h_step_41676
    refine Set.Subset.antisymm ?_ hCD
    have h2 : closure D ⊆ closure ({π aux_sym_444} : Set ↥T.scheme) := by
      rw [← h_step_47693]
      refine closure_minimal (Set.singleton_subset_iff.mpr ?_) isClosed_closure
      rw [← h_step_19527]; exact h_step_20601
    exact fun z hz => h2 (subset_closure hz)
  have h_step_54506 : closure ({π aux_sym_444} : Set ↥T.scheme) ∈ aux_decl_433 T.boundary J :=
    ⟨IsIrreducible.closure isIrreducible_singleton, h_step_14011, hmax⟩
  have h_step_16600 : closure ({π aux_sym_444} : Set ↥T.scheme) ∉ 𝒞 := by
    intro hcon
    apply h_step_47410
    have h1 : π aux_sym_444 ∈ ⋃₀ 𝒞 := ⟨_, hcon, subset_closure (Set.mem_singleton _)⟩
    rw [← i_union_eq_of_finset_lem_4 T hT J₀ 𝒞 h𝒞 aux_sym_9255] at h1
    exact h1
  have h_step_44749 : C' = closure ((⇑π ⁻¹' closure ({π aux_sym_444} : Set ↥T.scheme)) \
      (↑(schemeSheafComapDef_21 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255)).support : Set ↥X')) := by
    apply Set.Subset.antisymm
    · rw [← h_step_26704.def]
      refine closure_mono (Set.singleton_subset_iff.mpr ?_)
      exact ⟨subset_closure (Set.mem_singleton _), h_step_29443⟩
    · refine closure_minimal ?_ ?_
      · rintro x ⟨hx1, hx2⟩
        have h_step_8226 : π x ∉ (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255).support := by
          intro hcon
          apply hx2
          have h0 : x ∈ (↑((schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255).comap π).support
              : Set ↥X') := by
            rw [comap_eq_of_scheme_sheaf_lem_187]
            exact hcon
          exact h0
        obtain ⟨x₀, hx₀, hxx₀⟩ := eq_of_scheme_sheaf_lem_277 π
          (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) hπ (π aux_sym_444) h_step_47410 x h_step_8226 hx1
        have h_step_42150 : x₀ = aux_sym_444 :=
          eq_of_scheme_sheaf_lem_64 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) hπ x₀ aux_sym_444
            (by rw [hx₀]; exact h_step_47410) h_step_47410 hx₀
        rw [h_step_42150] at hxx₀
        rw [← h_step_26704.def]
        exact hxx₀
      · rw [← h_step_26704.def]
        exact isClosed_closure
  refine ⟨h_step_29443, closure ({π aux_sym_444} : Set ↥T.scheme), h_step_54506, h_step_16600, h_step_44749, ?_⟩
  intro ξ hgen
  have h0 : IsGenericPoint (π aux_sym_444) (closure ({π aux_sym_444} : Set ↥T.scheme)) := rfl
  exact IsGenericPoint.eq h0 hgen

end AuxNs6572

end
