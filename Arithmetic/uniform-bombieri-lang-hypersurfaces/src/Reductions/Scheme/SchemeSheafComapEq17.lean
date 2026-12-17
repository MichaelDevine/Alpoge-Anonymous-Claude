import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafComap14
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem scheme_comap_eq_of_sheaf_lem_10 {U V : Scheme.{u}} (j : U ⟶ V) [Mono j]
    (I : V.IdealSheafData) (lam : I.subscheme ⟶ U) (aux_sym_6910 : lam ≫ j = I.subschemeι) :
    I.comap j = Scheme.Hom.ker lam := by
  have hc : I.comap j = Scheme.Hom.ker (Limits.pullback.fst j I.subschemeι) := rfl
  have hcomm : lam ≫ j = 𝟙 I.subscheme ≫ I.subschemeι := by rw [aux_sym_6910, Category.id_comp]
  obtain ⟨e, h_step_49009, h_step_33864⟩ : ∃ e : I.subscheme ⟶ Limits.pullback j I.subschemeι,
      e ≫ Limits.pullback.fst j I.subschemeι = lam ∧
        e ≫ Limits.pullback.snd j I.subschemeι = 𝟙 I.subscheme :=
    ⟨Limits.pullback.lift lam (𝟙 I.subscheme) hcomm, Limits.pullback.lift_fst _ _ _,
      Limits.pullback.lift_snd _ _ _⟩
  have h_step_17979 : Limits.pullback.snd j I.subschemeι ≫ lam
      = Limits.pullback.fst j I.subschemeι := by
    rw [← cancel_mono j, Category.assoc, aux_sym_6910, ← Limits.pullback.condition]
  have : IsIso e := by
    refine ⟨Limits.pullback.snd j I.subschemeι, h_step_33864, ?_⟩
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, h_step_49009, h_step_17979, Category.id_comp]
    · rw [Category.assoc, h_step_33864, Category.comp_id, Category.id_comp]
  rw [hc]
  exact (eq_of_scheme_lem_370 lam (Limits.pullback.fst j I.subschemeι) e h_step_49009).symm

theorem scheme_eq_of_sheaf_lem_4 {U V : Scheme.{u}} (j : U ⟶ V) (K : U.IdealSheafData) :
    K.map j = Scheme.Hom.ker (K.subschemeι ≫ j) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]

theorem scheme_eq_of_sheaf_comap_lem_2 {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) (K : U.IdealSheafData)
    (hK : K = L.comap j) :
    Scheme.Hom.ker (K.subschemeι ≫ j) = L := by
  have hle : Scheme.Hom.ker j ≤ Scheme.Hom.ker L.subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact hL
  have hfac : IsClosedImmersion.lift j L.subschemeι hle ≫ j = L.subschemeι := by
    rw [IsClosedImmersion.lift_fac]
  have hcomap : L.comap j = Scheme.Hom.ker (IsClosedImmersion.lift j L.subschemeι hle) :=
    scheme_comap_eq_of_sheaf_lem_10 j L (IsClosedImmersion.lift j L.subschemeι hle) hfac
  rw [hK, hcomap, Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    ← Scheme.Hom.ker_comp, hfac, Scheme.IdealSheafData.ker_subschemeι]

theorem comap_eq_of_scheme_sheaf_lem_189 {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) :
    (L.comap j).map j = L := by
  rw [scheme_eq_of_sheaf_lem_4 j (L.comap j),
    scheme_eq_of_sheaf_comap_lem_2 j L hL (L.comap j) rfl]

theorem eq_of_scheme_sheaf_lem_213 {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) (K : U.IdealSheafData)
    (hK : K = L.comap j) : K.map j = L := by
  rw [scheme_eq_of_sheaf_lem_4 j K, scheme_eq_of_sheaf_comap_lem_2 j L hL K hK]

theorem scheme_comap_of_sheaf_lem_24 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    schemeSheafDef_9 π Z D =
      Scheme.Hom.ker
        (((D.comap π).comap (Scheme.Opens.ι (schemeSheafComapDef_12 π Z))).subschemeι ≫
          Scheme.Opens.ι (schemeSheafComapDef_12 π Z)) := by
  rw [eq_of_scheme_sheaf_lem_95, comap_of_scheme_sheaf_lem_108, comap_of_scheme_sheaf_lem_27,
    ← comap_eq_of_scheme_sheaf_lem_29]
  exact scheme_comap_of_sheaf_lem_12 (D.comap π) (schemeSheafComapDef_12 π Z)

theorem scheme_of_sheaf_lem {A A' A₁ h_step_46697 : Scheme.{u}} (j : A ⟶ A') [IsClosedImmersion j]
    (Z : A.IdealSheafData) (π : A₁ ⟶ A) (π' : h_step_46697 ⟶ A') (j₁ : A₁ ⟶ h_step_46697)
    (hsq : j₁ ≫ π' = π ≫ j) :
    (Opens.map j₁.base).obj (schemeSheafComapDef_12 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) =
      schemeSheafComapDef_12 π Z := by
  have key : ((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').comap j₁ = Z.comap π := by
    rw [← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp,
      ← scheme_eq_of_sheaf_lem_4, comap_eq_of_scheme_sheaf_lem_158]
  have h2 : ((Z.comap π).support : Set A₁)
      = ⇑j₁.base ⁻¹'
        ((((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').support : Set h_step_46697)) := by
    rw [← key, Scheme.IdealSheafData.support_comap
      ((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π') j₁]
    rfl
  apply TopologicalSpace.Opens.ext
  have h1 : (((Opens.map j₁.base).obj
        (schemeSheafComapDef_12 π' (Scheme.Hom.ker (Z.subschemeι ≫ j)))) : Set A₁)
      = ⇑j₁.base ⁻¹' (((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').support : Set h_step_46697)ᶜ := rfl
  rw [h1, comap_eq_of_scheme_sheaf_lem_109, h2, Set.preimage_compl]

private theorem scheme_comap_eq_of_sheaf_lem_5 {A A' A₁ h_step_46697 : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j]
    (D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : h_step_46697 ⟶ A') (j₁ : A₁ ⟶ h_step_46697) [IsClosedImmersion j₁]
    (hsq : j₁ ≫ π' = π ≫ j) (V' : h_step_46697.Opens) [IsClosedImmersion (j₁ ∣_ V')]
    (h_step_48521 : Scheme.Hom.ker (j₁ ∣_ V') ≤
      ((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι) :
    (Scheme.Hom.ker (((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ⁻¹ᵁ V').ι)).map j₁
      = Scheme.Hom.ker
          ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).subschemeι ≫ V'.ι) := by
  have hm : (j₁ ∣_ V') ≫ V'.ι ≫ π' = (j₁ ⁻¹ᵁ V').ι ≫ π ≫ j := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hsq]
  have h_step_48993 :
      ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).comap (j₁ ∣_ V'))
        = (D.comap π).comap (j₁ ⁻¹ᵁ V').ι := by
    calc ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).comap (j₁ ∣_ V'))
        = (Scheme.Hom.ker (D.subschemeι ≫ j)).comap ((j₁ ∣_ V') ≫ V'.ι ≫ π') := by
          rw [Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j))
              (j₁ ∣_ V') (V'.ι ≫ π'),
            Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j)) V'.ι π']
      _ = (Scheme.Hom.ker (D.subschemeι ≫ j)).comap ((j₁ ⁻¹ᵁ V').ι ≫ π ≫ j) := by rw [hm]
      _ = (D.comap π).comap (j₁ ⁻¹ᵁ V').ι := by
          rw [Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j))
              (j₁ ⁻¹ᵁ V').ι (π ≫ j),
            Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j)) π j,
            ← scheme_eq_of_sheaf_lem_4 j D, comap_eq_of_scheme_sheaf_lem_158 j D]
  have h_step_30233 : ((((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ⁻¹ᵁ V').ι) ≫ j₁)
      = ((((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ∣_ V')) ≫ V'.ι) := by
    simp only [Category.assoc, morphismRestrict_ι]
  rw [← Scheme.Hom.ker_comp, h_step_30233,
    Scheme.Hom.ker_comp (((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ∣_ V')) V'.ι,
    scheme_eq_of_sheaf_comap_lem_2 (j₁ ∣_ V')
      (((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι) h_step_48521
      ((D.comap π).comap (j₁ ⁻¹ᵁ V').ι) h_step_48993.symm,
    Scheme.Hom.ker_comp
      ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).subschemeι) V'.ι,
    Scheme.IdealSheafData.ker_subschemeι]

theorem scheme_of_sheaf_lem_2 {A A' A₁ h_step_46697 : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j] (Z D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : h_step_46697 ⟶ A') (j₁ : A₁ ⟶ h_step_46697)
    [IsClosedImmersion j₁] [IsNoetherian A₁] [IsNoetherian h_step_46697]
    (hsq : j₁ ≫ π' = π ≫ j)
    (aux_sym_5181 : Scheme.Hom.ker j₁ =
      schemeSheafDef_9 π' (Scheme.Hom.ker (Z.subschemeι ≫ j)) (Scheme.Hom.ker j)) :
    Scheme.Hom.ker ((schemeSheafDef_9 π Z D).subschemeι ≫ j₁) =
      schemeSheafDef_9 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
        (Scheme.Hom.ker (D.subschemeι ≫ j)) := by
  have : IsClosedImmersion
      (j₁ ∣_ schemeSheafComapDef_12 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) := inferInstance
  have h_step_19628 : Scheme.Hom.ker j ≤ Scheme.Hom.ker (D.subschemeι ≫ j) := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      ← Scheme.IdealSheafData.map_bot j]
    exact Scheme.IdealSheafData.map_mono j bot_le
  have h_step_21540 : j₁ ⁻¹ᵁ schemeSheafComapDef_12 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
      = schemeSheafComapDef_12 π Z := scheme_of_sheaf_lem j Z π π' j₁ hsq
  have h_step_48521 : Scheme.Hom.ker (j₁ ∣_ schemeSheafComapDef_12 π' (Scheme.Hom.ker (Z.subschemeι ≫ j)))
      ≤ ((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap
          (schemeSheafComapDef_12 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))).ι := by
    rw [← scheme_comap_eq_lem_5 j₁
        (schemeSheafComapDef_12 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))), aux_sym_5181,
      scheme_comap_of_sheaf_lem_19 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
        (Scheme.Hom.ker j)]
    exact Scheme.IdealSheafData.comap_mono
      (schemeSheafComapDef_12 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))).ι
      (Scheme.IdealSheafData.comap_mono π' h_step_19628)
  have h_step_53791 : Scheme.Hom.ker ((schemeSheafDef_9 π Z D).subschemeι ≫ j₁)
      = (schemeSheafDef_9 π Z D).map j₁ := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]
  rw [h_step_53791, scheme_comap_of_sheaf_lem_24 π Z D, ← h_step_21540,
    scheme_comap_eq_of_sheaf_lem_5 j D π π' j₁ hsq
      (schemeSheafComapDef_12 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) h_step_48521]
  exact (scheme_comap_of_sheaf_lem_24 π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
    (Scheme.Hom.ker (D.subschemeι ≫ j))).symm

theorem eq_of_scheme_sheaf_lem_347 {A A' A₁ h_step_46697 : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j] (Z D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : h_step_46697 ⟶ A') (j₁ : A₁ ⟶ h_step_46697)
    [IsClosedImmersion j₁] [IsNoetherian A₁] [IsNoetherian h_step_46697]
    (hsq : j₁ ≫ π' = π ≫ j)
    (aux_sym_5181 : Scheme.Hom.ker j₁ = schemeSheafDef_9 π' (Z.map j) (Scheme.Hom.ker j)) :
    (schemeSheafDef_9 π Z D).map j₁ = schemeSheafDef_9 π' (Z.map j) (D.map j) := by
  have aux_sym_5944 : Z.map j = Scheme.Hom.ker (Z.subschemeι ≫ j) := scheme_eq_of_sheaf_lem_4 j Z
  have hD : D.map j = Scheme.Hom.ker (D.subschemeι ≫ j) := scheme_eq_of_sheaf_lem_4 j D
  have hT : (schemeSheafDef_9 π Z D).map j₁
      = Scheme.Hom.ker ((schemeSheafDef_9 π Z D).subschemeι ≫ j₁) :=
    scheme_eq_of_sheaf_lem_4 j₁ (schemeSheafDef_9 π Z D)
  rw [hT, hD, aux_sym_5944]
  exact scheme_of_sheaf_lem_2 j Z D π π' j₁ hsq (by rw [aux_sym_5181, aux_sym_5944])

end AuxNs6572
