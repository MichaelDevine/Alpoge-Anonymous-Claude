module

public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open Arithmetic2.AbelianHeights.Dual Set IntermediateField AlgebraicIndependent

namespace ArtinGaloisMatroidNs

section Matroid

variable {α : Type*} {M : Matroid α}

theorem disjoint_prop_of_ncard_lem {S X Z : Set α} (hS : S.Finite) (hX : X.Finite) (IsConvexMeasureExistsPred82 : M.Indep Z)
    (h_subset_hyp_186 : Z ⊆ M.closure (S ∪ X)) (hle : S.encard + X.encard ≤ Z.encard) :
    M.Indep (S ∪ X) ∧ Disjoint S X := by
  have hrk : Z.encard ≤ M.eRk (S ∪ X) := by
    rw [← M.eRk_closure_eq]
    exact IsConvexMeasureExistsPred82.encard_le_eRk_of_subset h_subset_hyp_186
  have hsum : S.encard + X.encard ≤ (S ∪ X).encard :=
    hle.trans (hrk.trans (M.eRk_le_encard _))
  refine ⟨(M.indep_iff_eRk_eq_encard_of_finite (hS.union hX)).mpr
    (le_antisymm (M.eRk_le_encard _) ((encard_union_le S X).trans (hle.trans hrk))), ?_⟩
  have hfin : (S ∪ X).encard ≠ ⊤ := (hS.union hX).encard_lt_top.ne
  have h_exists_hyp_82 : (S ∪ X).encard + (S ∩ X).encard ≤ (S ∪ X).encard + 0 := by
    rw [encard_union_add_encard_inter, add_zero]
    exact hsum
  rw [disjoint_iff_inter_eq_empty, ← encard_eq_zero]
  exact nonpos_iff_eq_zero.mp ((WithTop.add_le_add_iff_left hfin).mp h_exists_hyp_82)

theorem disjoint_finite_lem {S U T : Set α} (hU : U.Finite) (hT : T.Finite)
    (hUT : M.Indep (U ∪ T)) (hd : Disjoint U T) (hS : M.Indep S) (hSU : S ⊆ M.closure U) :
    M.Indep (S ∪ T) ∧ Disjoint S T ∧ S.Finite := by
  have h_step_hyp_61630 : M.Indep U := hUT.subset subset_union_left
  obtain ⟨J, matrix_eq_zero_lem_168, h_disjoint_hyp_10⟩ :=
    hS.subset_isBasis_of_subset subset_union_left (union_subset hS.subset_ground h_step_hyp_61630.subset_ground)
  have h_ideal_le_hyp_2 : J.encard ≤ U.encard := by
    rw [matrix_eq_zero_lem_168.encard_eq_eRk, ← h_step_hyp_61630.eRk_eq_encard, ← M.eRk_closure_eq U]
    exact M.eRk_mono (union_subset hSU (M.subset_closure U h_step_hyp_61630.subset_ground))
  have h_finite_hyp_138 : J.Finite := encard_lt_top_iff.mp (h_ideal_le_hyp_2.trans_lt hU.encard_lt_top)
  have h_ne_zero_hyp_1558 : T ⊆ M.E := (hUT.subset subset_union_right).subset_ground
  have h_mem_hyp_2074 : U ∪ T ⊆ M.closure (J ∪ T) := union_subset
    ((matrix_eq_zero_lem_168.subset_closure.trans (M.closure_mono subset_union_left)).trans' subset_union_right)
    ((M.subset_closure (J ∪ T) (union_subset matrix_eq_zero_lem_168.indep.subset_ground h_ne_zero_hyp_1558)).trans'
      subset_union_right)
  obtain ⟨hind, hdis⟩ := disjoint_prop_of_ncard_lem h_finite_hyp_138 hT hUT h_mem_hyp_2074
    (by rw [encard_union_eq hd]; exact add_le_add_left h_ideal_le_hyp_2 _)
  exact ⟨hind.subset (union_subset_union_left T h_disjoint_hyp_10), hdis.mono_left h_disjoint_hyp_10, h_finite_hyp_138.subset h_disjoint_hyp_10⟩

end Matroid

variable [Algebra ArtinGaloisStruct462 ℂ]

theorem artin_galois_iff_lem_28 (s : Set ℂ) : s ⊆ (matroid ArtinGaloisStruct462 ℂ).E := by
  rw [matroid_e]
  exact subset_univ s

theorem artin_galois_iff_lem_24 {s : Set ℂ} {y : ℂ} :
    y ∈ (matroid ArtinGaloisStruct462 ℂ).closure s ↔ IsAlgebraic (IntermediateField.adjoin ArtinGaloisStruct462 s) y := by
  rw [matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  rfl

theorem artin_galois_prop_of_disjoint_lem_8 {B : IntermediateField ArtinGaloisStruct462 ℂ} {S X : Set ℂ} (hSB : S ⊆ B)
    (hBS : ∀ b ∈ B, b ∈ (matroid ArtinGaloisStruct462 ℂ).closure S) (h : (matroid ArtinGaloisStruct462 ℂ).Indep (S ∪ X))
    (hd : Disjoint S X) : AlgebraicIndependent B ((↑) : X → ℂ) := by
  have hsum : AlgebraicIndependent ArtinGaloisStruct462 (Sum.elim ((↑) : X → ℂ) ((↑) : S → ℂ)) := by
    have hinj : Function.Injective (Sum.elim (inclusion (subset_union_right : X ⊆ S ∪ X))
        (inclusion (subset_union_left : S ⊆ S ∪ X))) :=
      (Set.inclusion_injective _).sumElim (Set.inclusion_injective _)
        fun a b hab => hd.ne_of_mem b.2 a.2 (congrArg Subtype.val hab).symm
    have := (matroid_indep_iff.mp h).comp _ hinj
    convert this using 1
    ext (_ | _) <;> rfl
  have hadj := (AlgebraicIndependent.sumElim_iff.mp hsum).2
  rw [Subtype.range_coe] at hadj
  have hle : Algebra.adjoin ArtinGaloisStruct462 S ≤ B.toSubalgebra := Algebra.adjoin_le hSB
  let : Algebra (Algebra.adjoin ArtinGaloisStruct462 S) B := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin ArtinGaloisStruct462 S) B ℂ := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin ArtinGaloisStruct462 S) B := ⟨fun b => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin ArtinGaloisStruct462 S) B ℂ)
      Subtype.val_injective]
    have hb := hBS b b.2
    rw [matroid_closure_eq] at hb
    exact hb⟩
  exact hadj.extendScalars B

end ArtinGaloisMatroidNs

open ArtinGaloisMatroidNs in
public theorem artin_galois_eq_lem_4942 : WittSubspaceNs896 := by
  intro _ I J _ _ u t B hut
  have hinj := hut.injective
  have hu : Function.Injective u := hinj.comp Sum.inl_injective
  have ht : Function.Injective t := hinj.comp Sum.inr_injective
  have hUT : (matroid ArtinGaloisStruct462 ℂ).Indep (range u ∪ range t) := by
    rw [← Sum.elim_range]
    exact hut.to_subtype_range
  have hd : Disjoint (range u) (range t) := by
    rw [disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact Sum.inl_ne_inr (hinj (hj.symm : Sum.elim u t (.inl i) = Sum.elim u t (.inr j)))
  obtain ⟨S, hS⟩ := (matroid ArtinGaloisStruct462 ℂ).exists_isBasis (B : Set ℂ) (artin_galois_iff_lem_28 _)
  have hSB : S ⊆ B := hS.subset
  have hBS : ∀ b ∈ B, b ∈ (matroid ArtinGaloisStruct462 ℂ).closure S := fun b hb => hS.subset_closure hb
  refine ⟨fun h_ne_zero_hyp_2002 J' x hx hxt => ?_, fun hB h_step_hyp_48932 => ?_⟩
  · have hSU : S ⊆ (matroid ArtinGaloisStruct462 ℂ).closure (range u) := fun s hs =>
      artin_galois_iff_lem_24.mpr (h_ne_zero_hyp_2002 s (hSB hs))
    obtain ⟨h_step_hyp_15152, hST, h_finite_hyp_166⟩ :=
      disjoint_finite_lem (finite_range u) (finite_range t) hUT hd hS.indep hSU
    have h_le_hyp_470 : range x ⊆ (matroid ArtinGaloisStruct462 ℂ).closure (range t) := by
      rintro _ ⟨j, rfl⟩
      exact artin_galois_iff_lem_24.mpr (hxt j)
    obtain ⟨h_mem_hyp_1612, h_step_hyp_19480, -⟩ := disjoint_finite_lem (finite_range t) h_finite_hyp_166
      (by rwa [union_comm]) hST.symm hx.to_subtype_range h_le_hyp_470
    exact (algebraicIndependent_subtype_range hx.injective).mp
      (artin_galois_prop_of_disjoint_lem_8 hSB hBS (union_comm S _ ▸ h_mem_hyp_1612) h_step_hyp_19480.symm)
  · have h_card_le_hyp_104 : S.encard ≤ Fintype.card I := by
      by_contra hlt
      have hle : ((Fintype.card (Option I) : ℕ) : ℕ∞) ≤ S.encard := by
        rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
        exact Order.add_one_le_of_lt (not_le.mp hlt)
      obtain ⟨s, hsS, hs⟩ := exists_subset_encard_eq hle
      have hsfin : s.Finite := finite_of_encard_eq_coe hs
      have : Finite s := hsfin.to_subtype
      have hcard : Nat.card (Option I) = Nat.card s := by
        rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        exact_mod_cast (hs ▸ hsfin.cast_ncard_eq).symm
      obtain ⟨e⟩ := Finite.card_eq.mp hcard
      exact hB (fun o => ⟨e o, hSB (hsS (e o).2)⟩) (AlgebraicIndependent.of_comp B.val
        ((matroid_indep_iff.mp (hS.indep.subset hsS)).comp e e.injective))
    have h_finite_hyp_166 : S.Finite := finite_of_encard_le_coe h_card_le_hyp_104
    have h_mem_hyp_2074 : range u ∪ range t ⊆ (matroid ArtinGaloisStruct462 ℂ).closure (S ∪ range t) := by
      obtain ⟨A, h_sum_mem_hyp_72, h_step_hyp_36544⟩ :=
        matroid_isFlat_iff.mp ((matroid ArtinGaloisStruct462 ℂ).isFlat_closure (X := S ∪ range t))
      have hmem : ∀ r ∈ Algebra.adjoin B (range t), r ∈ A := fun r hr => by
        induction hr using Algebra.adjoin_induction with
        | mem y hy =>
          rw [← SetLike.mem_coe, h_sum_mem_hyp_72]
          exact (matroid ArtinGaloisStruct462 ℂ).subset_closure _ (artin_galois_iff_lem_28 _) (subset_union_right hy)
        | algebraMap b =>
          rw [← SetLike.mem_coe, h_sum_mem_hyp_72]
          exact (matroid ArtinGaloisStruct462 ℂ).closure_mono subset_union_left (hBS b b.2)
        | add y z _ _ hy hz => exact A.add_mem hy hz
        | mul y z _ _ hy hz => exact A.mul_mem hy hz
      rintro _ (⟨i, rfl⟩ | hy)
      · apply h_step_hyp_36544
        have hui := IntermediateField.isAlgebraic_adjoin_iff.mp (h_step_hyp_48932 i)
        let : Algebra (Algebra.adjoin B (range t)) A :=
          ((algebraMap (Algebra.adjoin B (range t)) ℂ).codRestrict A
            fun r => hmem r r.2).toAlgebra
        have : IsScalarTower (Algebra.adjoin B (range t)) A ℂ := .of_algebraMap_eq fun _ => rfl
        exact IsAlgebraic.extendScalars (R := Algebra.adjoin B (range t)) (S := A)
          (fun a b hab => Subtype.val_injective (congrArg (fun z : A => (z : ℂ)) hab)) hui
      · exact (matroid ArtinGaloisStruct462 ℂ).subset_closure _ (artin_galois_iff_lem_28 _) (subset_union_right hy)
    obtain ⟨hind, hdis⟩ := disjoint_prop_of_ncard_lem h_finite_hyp_166 (finite_range t) hUT h_mem_hyp_2074 (by
      rw [encard_union_eq hd, hu.encard_range, ht.encard_range, ENat.card_eq_coe_fintype_card,
        ENat.card_eq_coe_fintype_card]
      exact add_le_add_left h_card_le_hyp_104 _)
    exact (algebraicIndependent_subtype_range ht).mp (artin_galois_prop_of_disjoint_lem_8 hSB hBS hind hdis)

end Arithmetic2.AbelianHeights.RelativeForm
