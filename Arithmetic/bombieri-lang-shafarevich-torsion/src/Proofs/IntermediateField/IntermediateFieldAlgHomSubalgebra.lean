module

public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open aux_sym_5167.aux_sym_6953.Dual Set IntermediateField AlgebraicIndependent

namespace IntermediateFieldAlgHomNs

section Matroid

variable {α : Type*} {M : Matroid α}

theorem aux_lem_4580 {S X Z : Set α} (hS : S.Finite) (hX : X.Finite) (aux_sym_5944 : M.Indep Z)
    (h_step_38738 : Z ⊆ M.closure (S ∪ X)) (hle : S.encard + X.encard ≤ Z.encard) :
    M.Indep (S ∪ X) ∧ Disjoint S X := by
  have hrk : Z.encard ≤ M.eRk (S ∪ X) := by
    rw [← M.eRk_closure_eq]
    exact aux_sym_5944.encard_le_eRk_of_subset h_step_38738
  have hsum : S.encard + X.encard ≤ (S ∪ X).encard :=
    hle.trans (hrk.trans (M.eRk_le_encard _))
  refine ⟨(M.indep_iff_eRk_eq_encard_of_finite (hS.union hX)).mpr
    (le_antisymm (M.eRk_le_encard _) ((encard_union_le S X).trans (hle.trans hrk))), ?_⟩
  have hfin : (S ∪ X).encard ≠ ⊤ := (hS.union hX).encard_lt_top.ne
  have h_step_7444 : (S ∪ X).encard + (S ∩ X).encard ≤ (S ∪ X).encard + 0 := by
    rw [encard_union_add_encard_inter, add_zero]
    exact hsum
  rw [disjoint_iff_inter_eq_empty, ← encard_eq_zero]
  exact nonpos_iff_eq_zero.mp ((WithTop.add_le_add_iff_left hfin).mp h_step_7444)

theorem aux_lem_1868 {S U T : Set α} (hU : U.Finite) (hT : T.Finite)
    (hUT : M.Indep (U ∪ T)) (hd : Disjoint U T) (hS : M.Indep S) (hSU : S ⊆ M.closure U) :
    M.Indep (S ∪ T) ∧ Disjoint S T ∧ S.Finite := by
  have h_step_54534 : M.Indep U := hUT.subset subset_union_left
  obtain ⟨J, aux_sym_5952, h_step_8908⟩ :=
    hS.subset_isBasis_of_subset subset_union_left (union_subset hS.subset_ground h_step_54534.subset_ground)
  have h_step_4137 : J.encard ≤ U.encard := by
    rw [aux_sym_5952.encard_eq_eRk, ← h_step_54534.eRk_eq_encard, ← M.eRk_closure_eq U]
    exact M.eRk_mono (union_subset hSU (M.subset_closure U h_step_54534.subset_ground))
  have h_step_35004 : J.Finite := encard_lt_top_iff.mp (h_step_4137.trans_lt hU.encard_lt_top)
  have h_step_42701 : T ⊆ M.E := (hUT.subset subset_union_right).subset_ground
  have h_step_26873 : U ∪ T ⊆ M.closure (J ∪ T) := union_subset
    ((aux_sym_5952.subset_closure.trans (M.closure_mono subset_union_left)).trans' subset_union_right)
    ((M.subset_closure (J ∪ T) (union_subset aux_sym_5952.indep.subset_ground h_step_42701)).trans'
      subset_union_right)
  obtain ⟨hind, hdis⟩ := aux_lem_4580 h_step_35004 hT hUT h_step_26873
    (by rw [encard_union_eq hd]; exact add_le_add_left h_step_4137 _)
  exact ⟨hind.subset (union_subset_union_left T h_step_8908), hdis.mono_left h_step_8908, h_step_35004.subset h_step_8908⟩

end Matroid

variable [Algebra aux_sym_7787 ℂ]

theorem complex_subset_lem (s : Set ℂ) : s ⊆ (matroid aux_sym_7787 ℂ).E := by
  rw [matroid_e]
  exact subset_univ s

theorem aux_sym_315 {s : Set ℂ} {y : ℂ} :
    y ∈ (matroid aux_sym_7787 ℂ).closure s ↔ IsAlgebraic (IntermediateField.adjoin aux_sym_7787 s) y := by
  rw [matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  rfl

theorem complex_of_intermediate_field_lem_2 {B : IntermediateField aux_sym_7787 ℂ} {S X : Set ℂ} (hSB : S ⊆ B)
    (hBS : ∀ b ∈ B, b ∈ (matroid aux_sym_7787 ℂ).closure S) (h : (matroid aux_sym_7787 ℂ).Indep (S ∪ X))
    (hd : Disjoint S X) : AlgebraicIndependent B ((↑) : X → ℂ) := by
  have hsum : AlgebraicIndependent aux_sym_7787 (Sum.elim ((↑) : X → ℂ) ((↑) : S → ℂ)) := by
    have hinj : Function.Injective (Sum.elim (inclusion (subset_union_right : X ⊆ S ∪ X))
        (inclusion (subset_union_left : S ⊆ S ∪ X))) :=
      (Set.inclusion_injective _).sumElim (Set.inclusion_injective _)
        fun a b hab => hd.ne_of_mem b.2 a.2 (congrArg Subtype.val hab).symm
    have := (matroid_indep_iff.mp h).comp _ hinj
    convert this using 1
    ext (_ | _) <;> rfl
  have hadj := (AlgebraicIndependent.sumElim_iff.mp hsum).2
  rw [Subtype.range_coe] at hadj
  have hle : Algebra.adjoin aux_sym_7787 S ≤ B.toSubalgebra := Algebra.adjoin_le hSB
  let : Algebra (Algebra.adjoin aux_sym_7787 S) B := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin aux_sym_7787 S) B ℂ := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin aux_sym_7787 S) B := ⟨fun b => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin aux_sym_7787 S) B ℂ)
      Subtype.val_injective]
    have hb := hBS b b.2
    rw [matroid_closure_eq] at hb
    exact hb⟩
  exact hadj.extendScalars B

end IntermediateFieldAlgHomNs

open IntermediateFieldAlgHomNs in
public theorem aux_lem_15978 : AuxNs5180 := by
  intro _ I J _ _ u t B hut
  have hinj := hut.injective
  have hu : Function.Injective u := hinj.comp Sum.inl_injective
  have ht : Function.Injective t := hinj.comp Sum.inr_injective
  have hUT : (matroid aux_sym_7787 ℂ).Indep (range u ∪ range t) := by
    rw [← Sum.elim_range]
    exact hut.to_subtype_range
  have hd : Disjoint (range u) (range t) := by
    rw [disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact Sum.inl_ne_inr (hinj (hj.symm : Sum.elim u t (.inl i) = Sum.elim u t (.inr j)))
  obtain ⟨S, hS⟩ := (matroid aux_sym_7787 ℂ).exists_isBasis (B : Set ℂ) (complex_subset_lem _)
  have hSB : S ⊆ B := hS.subset
  have hBS : ∀ b ∈ B, b ∈ (matroid aux_sym_7787 ℂ).closure S := fun b hb => hS.subset_closure hb
  refine ⟨fun h_step_53770 J' x hx hxt => ?_, fun hB h_step_43296 => ?_⟩
  · have hSU : S ⊆ (matroid aux_sym_7787 ℂ).closure (range u) := fun s hs =>
      aux_sym_315.mpr (h_step_53770 s (hSB hs))
    obtain ⟨h_step_13383, hST, h_step_39743⟩ :=
      aux_lem_1868 (finite_range u) (finite_range t) hUT hd hS.indep hSU
    have h_step_1663 : range x ⊆ (matroid aux_sym_7787 ℂ).closure (range t) := by
      rintro _ ⟨j, rfl⟩
      exact aux_sym_315.mpr (hxt j)
    obtain ⟨h_step_20085, h_step_17237, -⟩ := aux_lem_1868 (finite_range t) h_step_39743
      (by rwa [union_comm]) hST.symm hx.to_subtype_range h_step_1663
    exact (algebraicIndependent_subtype_range hx.injective).mp
      (complex_of_intermediate_field_lem_2 hSB hBS (union_comm S _ ▸ h_step_20085) h_step_17237.symm)
  · have h_step_15706 : S.encard ≤ Fintype.card I := by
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
    have h_step_39743 : S.Finite := finite_of_encard_le_coe h_step_15706
    have h_step_26873 : range u ∪ range t ⊆ (matroid aux_sym_7787 ℂ).closure (S ∪ range t) := by
      obtain ⟨A, h_step_25880, h_step_32250⟩ :=
        matroid_isFlat_iff.mp ((matroid aux_sym_7787 ℂ).isFlat_closure (X := S ∪ range t))
      have hmem : ∀ r ∈ Algebra.adjoin B (range t), r ∈ A := fun r hr => by
        induction hr using Algebra.adjoin_induction with
        | mem y hy =>
          rw [← SetLike.mem_coe, h_step_25880]
          exact (matroid aux_sym_7787 ℂ).subset_closure _ (complex_subset_lem _) (subset_union_right hy)
        | algebraMap b =>
          rw [← SetLike.mem_coe, h_step_25880]
          exact (matroid aux_sym_7787 ℂ).closure_mono subset_union_left (hBS b b.2)
        | add y z _ _ hy hz => exact A.add_mem hy hz
        | mul y z _ _ hy hz => exact A.mul_mem hy hz
      rintro _ (⟨i, rfl⟩ | hy)
      · apply h_step_32250
        have hui := IntermediateField.isAlgebraic_adjoin_iff.mp (h_step_43296 i)
        let : Algebra (Algebra.adjoin B (range t)) A :=
          ((algebraMap (Algebra.adjoin B (range t)) ℂ).codRestrict A
            fun r => hmem r r.2).toAlgebra
        have : IsScalarTower (Algebra.adjoin B (range t)) A ℂ := .of_algebraMap_eq fun _ => rfl
        exact IsAlgebraic.extendScalars (R := Algebra.adjoin B (range t)) (S := A)
          (fun a b hab => Subtype.val_injective (congrArg (fun z : A => (z : ℂ)) hab)) hui
      · exact (matroid aux_sym_7787 ℂ).subset_closure _ (complex_subset_lem _) (subset_union_right hy)
    obtain ⟨hind, hdis⟩ := aux_lem_4580 h_step_39743 (finite_range t) hUT h_step_26873 (by
      rw [encard_union_eq hd, hu.encard_range, ht.encard_range, ENat.card_eq_coe_fintype_card,
        ENat.card_eq_coe_fintype_card]
      exact add_le_add_left h_step_15706 _)
    exact (algebraicIndependent_subtype_range ht).mp (complex_of_intermediate_field_lem_2 hSB hBS hind hdis)

end aux_sym_5167.aux_sym_6953.AuxNs108
