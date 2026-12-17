import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeFinsetCard
import Reductions.Scheme.SchemeFinsetComap
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList54
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafListEq9
import Reductions.Scheme.SchemeSheafComapEq21
import Reductions.Scheme.SchemeSheafComapDefs
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeMod9
import Reductions.Scheme.SchemeDefs3
import Reductions.Scheme.SchemeSheaf4
import Reductions.Scheme.SchemeSheafSubmoduleMem
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private def schemeDef_40 (k : Type u) [Field k] {N M : Type u} (σ : N ≃ M) :
    schemeDef_223 k M ≅ schemeDef_223 k N where
  hom := AffineSpace.reindex σ (Spec (CommRingCat.of k))
  inv := AffineSpace.reindex σ.symm (Spec (CommRingCat.of k))
  hom_inv_id := by
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.reindex_appTop_coord, Equiv.apply_symm_apply]
      simp
  inv_hom_id := by
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.reindex_appTop_coord, Equiv.symm_apply_apply]
      simp

private def auxDef_2358 (n m : ℕ) :
    ULift.{u, 0} (Fin (n + m)) ≃ ULift.{u, 0} (Fin n ⊕ Fin m) :=
  Equiv.ulift.trans (finSumFinEquiv.symm.trans Equiv.ulift.symm)

private theorem aux_lem_22282 (k : Type u) [Field k] (N : Type u)
    [Finite N] : AlgebraicGeometry.LocallyOfFiniteType (schemeDef_189 k N) := by
  unfold schemeDef_189
  infer_instance

private theorem aux_lem_30610 (k : Type u) [Field k] (N : Type u) :
    AlgebraicGeometry.QuasiCompact (schemeDef_189 k N) := by
  unfold schemeDef_189
  infer_instance

private theorem aux_lem_9737 (k : Type u) [Field k] (N : Type u) :
    IrreducibleSpace ↥(schemeDef_223 k N) := by
  have : IrreducibleSpace ↥(Spec (CommRingCat.of k)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum k))
  infer_instance

private theorem of_scheme_lem_55 {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : CategoryTheory.IsIso f) :
    AlgebraicGeometry.Flat f := by
  have := hf
  have : AlgebraicGeometry.IsOpenImmersion f := inferInstance
  infer_instance

private theorem eq_of_scheme_sheaf_lem_32 (aux_sym_9507 : schemeSheafListDef_50.{u}) (k : Type u) [Field k]
    [CharZero k] (X : Scheme.{u}) (q : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (I J : X.IdealSheafData) (hI : AuxNs2963 I)
    (aux_sym_5952 : AuxNs2963 J) (E F : List X.IdealSheafData) (hE : AuxNs918 q E)
    (hF : AuxNs918 q F) (hIJ : I = J) (hEF : E = F) :
    (aux_sym_9507 k X q I hI E hE).toAuxStruct71 = (aux_sym_9507 k X q J aux_sym_5952 F hF).toAuxStruct71 := by
  subst hIJ
  subst hEF
  rfl

theorem aux_lem_708 (aux_sym_4595 : auxDef_9415.{u}) (k : Type u)
    [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (schemeDef_189 k (ULift.{u, 0} (Fin n ⊕ Fin m))) := by
  have hs : AlgebraicGeometry.Smooth (schemeDef_189 k (ULift.{u, 0} (Fin (n + m)))) :=
    aux_sym_4595 k (n + m)
  have h : AffineSpace.reindex (auxDef_2358 n m) (Spec (CommRingCat.of k)) ≫
      schemeDef_189 k (ULift.{u, 0} (Fin (n + m))) =
      schemeDef_189 k (ULift.{u, 0} (Fin n ⊕ Fin m)) := by
    simp [schemeDef_189]
  have : CategoryTheory.IsIso (AffineSpace.reindex (auxDef_2358 n m) (Spec (CommRingCat.of k))) :=
    ⟨AffineSpace.reindex (auxDef_2358 n m).symm (Spec (CommRingCat.of k)),
      (schemeDef_40 k (auxDef_2358 n m)).hom_inv_id,
      (schemeDef_40 k (auxDef_2358 n m)).inv_hom_id⟩
  have hiso : AlgebraicGeometry.Smooth
      (AffineSpace.reindex (auxDef_2358 n m) (Spec (CommRingCat.of k))) :=
    inferInstance
  rw [← h]
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth) _ _ hiso hs

theorem of_scheme_lem_269 (aux_sym_9507 : schemeSheafListDef_50.{u}) (hAlg : AuxNs6718 aux_sym_9507)
    (hw : schemeDef_197 aux_sym_9507) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] (D D' : AuxNs5119 k Y p)
    (Φ : D.aux_sym_2645 ≅ D'.aux_sym_2645) (hΦ : Φ.hom ≫ D'.aux_sym_4708 = D.aux_sym_4708)
    (h_step_13798 : D.emb ≫ Φ.hom = D'.emb) :
    (auxDef_4747 aux_sym_9507 hw k Y p D).AuxNs202 (auxDef_4747 aux_sym_9507 hw k Y p D') := by
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact D'.emb := inferInstance
  have hiso : CategoryTheory.IsIso Φ.inv := ⟨Φ.hom, Φ.inv_hom_id, Φ.hom_inv_id⟩
  have : AlgebraicGeometry.Flat Φ.inv := of_scheme_lem_55 Φ.inv hiso
  have : AlgebraicGeometry.Smooth Φ.inv := inferInstance
  have hsq : D'.emb ≫ Φ.inv = D.emb := by
    rw [← h_step_13798, Category.assoc, Φ.hom_inv_id, Category.comp_id]
  have h_step_19623 : IsPullback (𝟙 Y) D'.emb D.emb Φ.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, hsq]⟩
  have aux_sym_5181 : D'.emb.ker = D.emb.ker.comap Φ.inv := comap_eq_of_scheme_lem_39 h_step_19623
  have h_step_7634 : Φ.inv ≫ D.aux_sym_4708 = D'.aux_sym_4708 := by
    rw [← hΦ, ← Category.assoc, Φ.inv_hom_id, Category.id_comp]
  have hI' : AuxNs2963 (D.emb.ker.comap Φ.inv) := by
    rw [← aux_sym_5181]
    exact D'.fld_1829
  have h_step_41422 := hAlg.fld_2714 k D.aux_sym_2645 D.aux_sym_4708 D.emb.ker
    D.fld_1829 ([] : List D.aux_sym_2645.IdealSheafData) D.sheaf_list_fld
    D'.aux_sym_2645 D'.aux_sym_4708 Φ.inv h_step_7634 hI' D'.sheaf_list_fld
  have hseq : (aux_sym_9507 k D'.aux_sym_2645 D'.aux_sym_4708 D'.emb.ker D'.fld_1829
        ([] : List D'.aux_sym_2645.IdealSheafData) D'.sheaf_list_fld).toAuxStruct71 =
      (aux_sym_9507 k D'.aux_sym_2645 D'.aux_sym_4708 (D.emb.ker.comap Φ.inv) hI'
        (List.map (fun Z => Z.comap Φ.inv) ([] : List D.aux_sym_2645.IdealSheafData))
        D'.sheaf_list_fld).toAuxStruct71 :=
    eq_of_scheme_sheaf_lem_32 aux_sym_9507 k D'.aux_sym_2645 D'.aux_sym_4708 _ _ _ _ _ _ _ _ aux_sym_5181 rfl
  have h_step_29717 : AuxNs3978 Φ.inv (D'.auxDef_5775 aux_sym_9507).aux_sym_5623
      (D.auxDef_5775 aux_sym_9507).aux_sym_5623 := by
    rw [AuxNs5119.aux_lem_33061, AuxNs5119.aux_lem_33061, hseq]
    exact h_step_41422
  have h_step_4668 : IsPullback (𝟙 Y) (D'.auxDef_5775 aux_sym_9507).emb (D.auxDef_5775 aux_sym_9507).emb Φ.inv :=
    h_step_19623
  have h_step_10371 : CategoryTheory.IsIso
      (show (D'.auxDef_5775 aux_sym_9507).aux_sym_2645 ⟶ (D.auxDef_5775 aux_sym_9507).aux_sym_2645 from Φ.inv) :=
    ⟨Φ.hom, Φ.inv_hom_id, Φ.hom_inv_id⟩
  have h_step_11719 : AlgebraicGeometry.Flat
      (show (D'.auxDef_5775 aux_sym_9507).aux_sym_2645 ⟶ (D.auxDef_5775 aux_sym_9507).aux_sym_2645 from Φ.inv) :=
    of_scheme_lem_55 _ h_step_10371
  have hres : AuxNs3978 (𝟙 Y) (auxDef_4747 aux_sym_9507 hw k Y p D')
      (auxDef_4747 aux_sym_9507 hw k Y p D) :=
    AuxNs2897.aux_lem_6122
      (auxDef_2460 (D.auxDef_5775 aux_sym_9507) (D'.auxDef_5775 aux_sym_9507) Φ.inv (𝟙 Y)
        h_step_4668 h_step_29717) (hw k Y p D) (hw k Y p D')
  exact (of_scheme_lem_374 _ _ hres
    (aux_lem_17844 aux_sym_9507 hw k Y p D)).symm

def schemeDef_45 : Prop :=
  ∀ (k : Type u) [Field k] (X X' : Scheme.{u}) (q : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ] (c : ℕ),
    AuxNs2902 q τ c → schemeFinsetCardDef q τ c

def auxDef_11268 : Prop :=
  ∀ (k : Type u) [Field k] (n m : ℕ),
    AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin n ⊕ Fin m)))
        (auxDef_13159 k n m) m ∧
      AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin n ⊕ Fin m)))
        (auxDef_4390 k n m) n

theorem of_scheme_lem_500 (aux_sym_9507 : schemeSheafListDef_50.{u}) (hAlg : AuxNs6718 aux_sym_9507)
    (hw : schemeDef_197 aux_sym_9507) (aux_sym_4595 : auxDef_9415.{u})
    (hcmp : schemeDef_123.{u}) (h_step_49337 : schemeDef_45.{u})
    (aux_sym_8385 : auxDef_11268.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] (D D' : AuxNs5119 k Y p)
    (P : AuxNs3935 D) (P' : AuxNs3935 D') :
    (auxDef_4747 aux_sym_9507 hw k Y p D).AuxNs202 (auxDef_4747 aux_sym_9507 hw k Y p D') := by
  have hsA : AlgebraicGeometry.Smooth (schemeDef_189 k (ULift.{u, 0} (Fin P.dim))) :=
    aux_sym_4595 k P.dim
  have h_step_50775 : AlgebraicGeometry.Smooth (schemeDef_189 k (ULift.{u, 0} (Fin P'.dim))) :=
    aux_sym_4595 k P'.dim
  have hsB : AlgebraicGeometry.Smooth
      (schemeDef_189 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))) :=
    aux_lem_708 aux_sym_4595 k P.dim P'.dim
  have := aux_lem_22282 k (ULift.{u, 0} (Fin P.dim))
  have := aux_lem_22282 k (ULift.{u, 0} (Fin P'.dim))
  have := aux_lem_22282 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have := aux_lem_30610 k (ULift.{u, 0} (Fin P.dim))
  have := aux_lem_30610 k (ULift.{u, 0} (Fin P'.dim))
  have := aux_lem_30610 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have := aux_lem_9737 k (ULift.{u, 0} (Fin P.dim))
  have := aux_lem_9737 k (ULift.{u, 0} (Fin P'.dim))
  have := aux_lem_9737 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have h_step_24886 : AlgebraicGeometry.IsClosedImmersion (auxDef_13159 k P.dim P'.dim) :=
    aux_lem_11748 k P.dim P'.dim
  have h_step_39311 : AlgebraicGeometry.IsClosedImmersion (auxDef_4390 k P.dim P'.dim) :=
    aux_lem_22286 k P.dim P'.dim
  have : AlgebraicGeometry.IsClosedImmersion (D.emb ≫ P.toAffine) := inferInstance
  have : AlgebraicGeometry.IsClosedImmersion (D'.emb ≫ P'.toAffine) := inferInstance
  have h_step_9795 : AuxNs2963 (Scheme.Hom.ker (D.emb ≫ P.toAffine)) :=
    scheme_lem_40 D.emb P.toAffine D.fld_1829
  have h_step_37495 : AuxNs2963 (Scheme.Hom.ker (D'.emb ≫ P'.toAffine)) :=
    scheme_lem_40 D'.emb P'.toAffine D'.fld_1829
  have h_step_18532 : AuxNs918 (schemeDef_189 k (ULift.{u, 0} (Fin P.dim)))
      ([] : List (schemeDef_223 k (ULift.{u, 0} (Fin P.dim))).IdealSheafData) :=
    sheaf_list_of_scheme_lem (schemeDef_189 k (ULift.{u, 0} (Fin P.dim)))
  have h_step_17885 : AuxNs918 (schemeDef_189 k (ULift.{u, 0} (Fin P'.dim)))
      ([] : List (schemeDef_223 k (ULift.{u, 0} (Fin P'.dim))).IdealSheafData) :=
    sheaf_list_of_scheme_lem (schemeDef_189 k (ULift.{u, 0} (Fin P'.dim)))
  have h_step_35604 : AuxNs918 (schemeDef_189 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      ([] : List
        (schemeDef_223 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))).IdealSheafData) :=
    sheaf_list_of_scheme_lem (schemeDef_189 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
  have h_step_2509 : schemeFinsetCardDef (schemeDef_189 k (ULift.{u, 0} (Fin P.dim)))
      P.toAffine P.fld_1943 :=
    h_step_49337 k D.aux_sym_2645 (schemeDef_223 k (ULift.{u, 0} (Fin P.dim)))
      (schemeDef_189 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.fld_1943
      P.h_step_14464
  have h_step_12547 : schemeFinsetCardDef (schemeDef_189 k (ULift.{u, 0} (Fin P'.dim)))
      P'.toAffine P'.fld_1943 :=
    h_step_49337 k D'.aux_sym_2645 (schemeDef_223 k (ULift.{u, 0} (Fin P'.dim)))
      (schemeDef_189 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.fld_1943
      P'.h_step_14464
  have h_step_45807 : AuxNs2963
      (Scheme.Hom.ker ((D.emb ≫ P.toAffine) ≫ auxDef_13159 k P.dim P'.dim)) :=
    scheme_lem_40 (D.emb ≫ P.toAffine) (auxDef_13159 k P.dim P'.dim) h_step_9795
  have h_step_16084 : AuxNs2963
      (Scheme.Hom.ker ((D'.emb ≫ P'.toAffine) ≫ auxDef_4390 k P.dim P'.dim)) :=
    scheme_lem_40 (D'.emb ≫ P'.toAffine) (auxDef_4390 k P.dim P'.dim) h_step_37495
  have h_step_1945 : schemeFinsetCardDef
      (schemeDef_189 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (auxDef_13159 k P.dim P'.dim) P'.dim :=
    h_step_49337 k (schemeDef_223 k (ULift.{u, 0} (Fin P.dim)))
      (schemeDef_223 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (schemeDef_189 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (auxDef_13159 k P.dim P'.dim) P'.dim (aux_sym_8385 k P.dim P'.dim).1
  have h_step_56131 : schemeFinsetCardDef
      (schemeDef_189 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (auxDef_4390 k P.dim P'.dim) P.dim :=
    h_step_49337 k (schemeDef_223 k (ULift.{u, 0} (Fin P'.dim)))
      (schemeDef_223 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (schemeDef_189 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (auxDef_4390 k P.dim P'.dim) P.dim (aux_sym_8385 k P.dim P'.dim).2
  have h_step_17320 : AlgebraicGeometry.IsClosedImmersion
      (show (D.auxDef_178 (schemeDef_223 k (ULift.{u, 0} (Fin P.dim)))
            (schemeDef_189 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.fld_2025
            h_step_9795 h_step_18532).aux_sym_2645 ⟶
          schemeDef_223 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)) from
        auxDef_13159 k P.dim P'.dim) :=
    aux_lem_11748 k P.dim P'.dim
  have h_step_5289 : AlgebraicGeometry.IsClosedImmersion
      (show (D'.auxDef_178 (schemeDef_223 k (ULift.{u, 0} (Fin P'.dim)))
            (schemeDef_189 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.fld_2025
            h_step_37495 h_step_17885).aux_sym_2645 ⟶
          schemeDef_223 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)) from
        auxDef_4390 k P.dim P'.dim) :=
    aux_lem_22286 k P.dim P'.dim
  have e1 := D.of_scheme_sheaf_lem_298 aux_sym_9507 hAlg hw
    (schemeDef_223 k (ULift.{u, 0} (Fin P.dim)))
    (schemeDef_189 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.fld_2025 h_step_9795 h_step_18532
    P.fld_1943 P.fld_950 h_step_2509
  have e2 := (D.auxDef_178 (schemeDef_223 k (ULift.{u, 0} (Fin P.dim)))
      (schemeDef_189 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.fld_2025 h_step_9795
      h_step_18532).of_scheme_sheaf_lem_298 aux_sym_9507 hAlg hw
      (schemeDef_223 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (schemeDef_189 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (auxDef_13159 k P.dim P'.dim) (aux_lem_6014 k P.dim P'.dim) h_step_45807 h_step_35604
      P'.dim P'.aux_sym_10455 h_step_1945
  have h_step_44587 := D'.of_scheme_sheaf_lem_298 aux_sym_9507 hAlg hw
    (schemeDef_223 k (ULift.{u, 0} (Fin P'.dim)))
    (schemeDef_189 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.fld_2025 h_step_37495
    h_step_17885 P'.fld_1943 P'.fld_950 h_step_12547
  have h_step_21217 := (D'.auxDef_178 (schemeDef_223 k (ULift.{u, 0} (Fin P'.dim)))
      (schemeDef_189 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.fld_2025 h_step_37495
      h_step_17885).of_scheme_sheaf_lem_298 aux_sym_9507 hAlg hw
      (schemeDef_223 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (schemeDef_189 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (auxDef_4390 k P.dim P'.dim) (aux_lem_19340 k P.dim P'.dim) h_step_16084 h_step_35604
      P.dim P.aux_sym_10455 h_step_56131
  have hc1 : (D.emb ≫ P.toAffine) ≫ schemeDef_189 k (ULift.{u, 0} (Fin P.dim)) = p := by
    rw [Category.assoc, P.fld_2025, D.comp_eq]
  have aux_sym_514 : (D'.emb ≫ P'.toAffine) ≫ schemeDef_189 k (ULift.{u, 0} (Fin P'.dim)) = p := by
    rw [Category.assoc, P'.fld_2025, D'.comp_eq]
  obtain ⟨Φ, h_step_7447, h_step_30061⟩ :=
    hcmp k Y p P.dim P'.dim (D.emb ≫ P.toAffine) (D'.emb ≫ P'.toAffine) hc1 aux_sym_514
  have h_step_54451 : (D.emb ≫ P.toAffine) ≫ auxDef_13159 k P.dim P'.dim =
      AffineSpace.homOfVector p (schemeDef_96 P.dim P'.dim (D.emb ≫ P.toAffine)) :=
    eq_of_scheme_lem_378 P.dim P'.dim p (D.emb ≫ P.toAffine) hc1
  have h_step_20525 : (D'.emb ≫ P'.toAffine) ≫ auxDef_4390 k P.dim P'.dim =
      AffineSpace.homOfVector p (schemeDef_7 P.dim P'.dim (D'.emb ≫ P'.toAffine)) :=
    eq_of_scheme_lem_334 P.dim P'.dim p (D'.emb ≫ P'.toAffine) aux_sym_514
  have hfin : ((D.emb ≫ P.toAffine) ≫ auxDef_13159 k P.dim P'.dim) ≫ Φ.hom =
      (D'.emb ≫ P'.toAffine) ≫ auxDef_4390 k P.dim P'.dim := by
    rw [h_step_54451, h_step_20525]
    exact h_step_30061
  have aux_sym_7858 := of_scheme_lem_269 aux_sym_9507 hAlg hw k Y p
    ((D.auxDef_178 (schemeDef_223 k (ULift.{u, 0} (Fin P.dim)))
        (schemeDef_189 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.fld_2025 h_step_9795
        h_step_18532).auxDef_178 (schemeDef_223 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (schemeDef_189 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (auxDef_13159 k P.dim P'.dim) (aux_lem_6014 k P.dim P'.dim) h_step_45807 h_step_35604)
    ((D'.auxDef_178 (schemeDef_223 k (ULift.{u, 0} (Fin P'.dim)))
        (schemeDef_189 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.fld_2025 h_step_37495
        h_step_17885).auxDef_178 (schemeDef_223 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (schemeDef_189 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (auxDef_4390 k P.dim P'.dim) (aux_lem_19340 k P.dim P'.dim) h_step_16084 h_step_35604)
    Φ h_step_7447 hfin
  exact e1.trans (e2.trans (aux_sym_7858.trans (h_step_44587.trans h_step_21217).symm))

theorem aux_lem_2301 (aux_sym_9507 : schemeSheafListDef_50.{u}) (hAlg : AuxNs6718 aux_sym_9507)
    (hw : schemeDef_197 aux_sym_9507) (aux_sym_4595 : auxDef_9415.{u})
    (hcmp : schemeDef_123.{u}) (h_step_49337 : schemeDef_45.{u})
    (aux_sym_8385 : auxDef_11268.{u}) :
    (auxDef_4747 aux_sym_9507 hw).schemeDef_288 := by
  intro k _ _ Y p _ _ _ _ D D' P P'
  exact of_scheme_lem_500 aux_sym_9507 hAlg hw aux_sym_4595 hcmp h_step_49337 aux_sym_8385 k Y p D D' P P'

end AuxNs6572

end
