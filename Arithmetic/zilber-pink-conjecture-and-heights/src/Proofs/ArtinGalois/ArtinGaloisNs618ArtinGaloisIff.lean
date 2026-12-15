import Mathlib
import Proofs.ArtinGalois.SMatrixLinearLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.S.ArtinGaloisNs618

open AlgebraicIndependent

noncomputable section

section core_arithmetic_eq_lem_6186

variable {C F : Type} [Field C] [Field F] [Algebra C F]

theorem artin_galois_iff_lem_24 (S : Set F) (a : F) :
    a ∈ (AlgebraicIndependent.matroid C F).closure S ↔
      IsAlgebraic (IntermediateField.adjoin C S) a := by
  rw [AlgebraicIndependent.matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  exact Iff.rfl

theorem artin_galois_iff_lem_342 {ι : Type} (x : ι → F) (I : Set ι) :
    ((AlgebraicIndependent.matroid C F).comap x).Indep I ↔
      AlgebraicIndependent C (fun i : I => x i) := by
  rw [Matroid.comap_indep_iff, matroid_indep_iff]
  constructor
  · rintro ⟨h, hinj⟩
    exact (algebraicIndependent_image hinj).mpr h
  · intro h
    have hinj : Set.InjOn x I := fun a ha b hb hab =>
      congrArg Subtype.val (h.injective
        (show (fun i : I => x i) ⟨a, ha⟩ = (fun i : I => x i) ⟨b, hb⟩ from hab))
    exact ⟨(algebraicIndependent_image hinj).mp h, hinj⟩

theorem mvpoly_poly_eq_zero_lem_276 {ι : Type} (x : ι → F) (I : Set ι) :
    AlgebraicIndependent C (fun i : I => x i) ↔
      ∀ p : MvPolynomial I C, MvPolynomial.aeval x (MvPolynomial.rename Subtype.val p) = 0 →
        p = 0 := by
  rw [algebraicIndependent_iff]
  simp only [MvPolynomial.aeval_rename]
  exact Iff.rfl

end core_arithmetic_eq_lem_6186

theorem artin_galois_eq_lem_4218 : TensorLiouvilleNs66.S.ArtinGaloisStruct486 := by
  intro C F _ _ _ A B
  exact (AlgebraicIndependent.matroid C F).eRk_union_le_eRk_add_eRk A B

theorem artin_galois_subset_lem_48 : TensorLiouvilleNs66.S.ArtinGaloisStruct204 := by
  intro C F _ _ _ A B hA
  have hsub : A ∪ B ⊆ (AlgebraicIndependent.matroid C F).closure B :=
    Set.union_subset (fun a ha => (artin_galois_iff_lem_24 B a).2 (hA a ha))
      ((AlgebraicIndependent.matroid C F).subset_closure B (Set.subset_univ B))
  exact le_antisymm (((AlgebraicIndependent.matroid C F).eRk_mono hsub).trans
    ((AlgebraicIndependent.matroid C F).eRk_closure_eq B).le)
    ((AlgebraicIndependent.matroid C F).eRk_mono Set.subset_union_right)

theorem artin_galois_eq_lem_9940 : TensorLiouvilleNs66.S.ArtinGaloisStruct516 := by
  intro C F _ _ _ A B
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid C F).exists_isBasis' B
  obtain ⟨J, matrix_eq_zero_lem_168⟩ :=
    (AlgebraicIndependent.matroid (IntermediateField.adjoin C B) F).exists_isBasis' A
  have h_mem_hyp_1736 : AlgebraicIndependent C ((↑) : I → F) := matroid_indep_iff.mp hI.indep
  have hJi : AlgebraicIndependent (IntermediateField.adjoin C B) ((↑) : J → F) :=
    matroid_indep_iff.mp matrix_eq_zero_lem_168.indep
  have hIK : Set.range ((↑) : I → F) ⊆
      Set.range (algebraMap (IntermediateField.adjoin C B) F) := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact ⟨⟨x, IntermediateField.subset_adjoin C B (hI.subset hx)⟩, rfl⟩
  have hU := h_mem_hyp_1736.sumElim_of_tower hIK hJi
  have hrange : Set.range (Sum.elim ((↑) : J → F) ((↑) : I → F)) = J ∪ I := by
    rw [Set.Sum.elim_range, Subtype.range_coe, Subtype.range_coe]
  have hdisj : Disjoint J I := by
    rw [Set.disjoint_left]
    intro z hzJ hzI
    exact Sum.inl_ne_inr (hU.injective (show Sum.elim ((↑) : J → F) ((↑) : I → F)
      (Sum.inl ⟨z, hzJ⟩) = Sum.elim ((↑) : J → F) ((↑) : I → F) (Sum.inr ⟨z, hzI⟩) from rfl))
  have hind : (AlgebraicIndependent.matroid C F).Indep (J ∪ I) := by
    rw [matroid_indep_iff]
    exact hU.to_subtype_range' hrange
  have h_subset_hyp_220 : B ⊆ (AlgebraicIndependent.matroid C F).closure (J ∪ I) :=
    (((AlgebraicIndependent.matroid C F).subset_closure B (Set.subset_univ B)).trans
      hI.closure_eq_closure.symm.subset).trans
      ((AlgebraicIndependent.matroid C F).closure_subset_closure Set.subset_union_right)
  have h_subset_hyp_88 : A ⊆ (AlgebraicIndependent.matroid C F).closure (J ∪ I) := by
    intro a ha
    have h1 : IsAlgebraic (IntermediateField.adjoin (IntermediateField.adjoin C B) J) a :=
      (artin_galois_iff_lem_24 J a).1 (matrix_eq_zero_lem_168.closure_eq_closure.symm.subset
        ((AlgebraicIndependent.matroid (IntermediateField.adjoin C B) F).subset_closure A
          (Set.subset_univ A) ha))
    have h2 : IsAlgebraic (IntermediateField.adjoin C (B ∪ J)) a := by
      rw [← IntermediateField.adjoin_adjoin_left]
      exact h1
    have h3 : a ∈ (AlgebraicIndependent.matroid C F).closure (B ∪ J) :=
      (artin_galois_iff_lem_24 _ a).2 h2
    refine (AlgebraicIndependent.matroid C F).closure_subset_closure_of_subset_closure ?_ h3
    exact Set.union_subset h_subset_hyp_220 (Set.subset_union_left.trans
      ((AlgebraicIndependent.matroid C F).subset_closure _ (Set.subset_univ _)))
  have hsub : A ∪ B ⊆ (AlgebraicIndependent.matroid C F).closure (J ∪ I) :=
    Set.union_subset h_subset_hyp_88 h_subset_hyp_220
  have h_subset_hyp_128 : J ∪ I ⊆ A ∪ B := Set.union_subset_union matrix_eq_zero_lem_168.subset hI.subset
  have heq : (AlgebraicIndependent.matroid C F).eRk (A ∪ B) = (J ∪ I).encard :=
    le_antisymm ((((AlgebraicIndependent.matroid C F).eRk_mono hsub).trans
      ((AlgebraicIndependent.matroid C F).eRk_closure_eq _).le).trans hind.eRk_eq_encard.le)
      (hind.encard_le_eRk_of_subset h_subset_hyp_128)
  show (AlgebraicIndependent.matroid C F).eRk (A ∪ B) =
    (AlgebraicIndependent.matroid C F).eRk B +
      (AlgebraicIndependent.matroid (IntermediateField.adjoin C B) F).eRk A
  rw [heq, Set.encard_union_eq hdisj, ← hI.encard_eq_eRk, ← matrix_eq_zero_lem_168.encard_eq_eRk, add_comm]

theorem artin_galois_eq_lem_6276 : TensorLiouvilleNs66.S.IsArtinGaloisLePred54 := by
  intro C C' F _ _ _ _ _ _ _ A
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid C' F).exists_isBasis' A
  show (AlgebraicIndependent.matroid C' F).eRk A ≤ (AlgebraicIndependent.matroid C F).eRk A
  rw [← hI.encard_eq_eRk]
  have hind : (AlgebraicIndependent.matroid C F).Indep I := by
    rw [matroid_indep_iff]
    exact (matroid_indep_iff.mp hI.indep).restrictScalars (algebraMap C C').injective
  exact hind.encard_le_eRk_of_subset hI.subset

theorem artin_galois_eq_lem_8470 : TensorLiouvilleNs66.S.IsMvpolyPolyIffPred16 := by
  intro C F F' _ _ _ _ _ ι x y hxy S
  have hM : (AlgebraicIndependent.matroid C F).comap x =
      (AlgebraicIndependent.matroid C F').comap y := by
    refine Matroid.ext_indep rfl (fun I _ => ?_)
    rw [artin_galois_iff_lem_342, artin_galois_iff_lem_342, mvpoly_poly_eq_zero_lem_276, mvpoly_poly_eq_zero_lem_276]
    simp only [hxy]
  show (AlgebraicIndependent.matroid C F).eRk (x '' S) =
    (AlgebraicIndependent.matroid C F').eRk (y '' S)
  rw [← Matroid.eRk_comap, ← Matroid.eRk_comap, hM]

theorem mvpoly_poly_ideal_eq_lem_24 : TensorLiouvilleNs66.S.IsMvpolyPolyIdealEqPred20 := by
  intro n q _
  have mvpoly_poly_coeff_eq_lem_106 : ∀ p : MvPolynomial (Fin n) ℂ,
      algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
        (Ideal.Quotient.mk q p) =
      MvPolynomial.aeval (fun i : Fin n =>
        algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
          (Ideal.Quotient.mk q (MvPolynomial.X i))) p := by
    intro p
    have h : (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) ℂ ⧸ q)
        (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))).comp (Ideal.Quotient.mkₐ ℂ q) =
        MvPolynomial.aeval (fun i : Fin n =>
          algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
            (Ideal.Quotient.mk q (MvPolynomial.X i))) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    exact DFunLike.congr_fun h p
  have hA : ∀ a : MvPolynomial (Fin n) ℂ ⧸ q,
      algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q)) a ∈
        Algebra.adjoin ℂ (Set.range fun i : Fin n =>
          algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
            (Ideal.Quotient.mk q (MvPolynomial.X i))) := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [mvpoly_poly_coeff_eq_lem_106, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  have htop : IntermediateField.adjoin ℂ (Set.range fun i : Fin n =>
      algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
        (Ideal.Quotient.mk q (MvPolynomial.X i))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) ℂ ⧸ q) z
    exact div_mem (IntermediateField.algebra_adjoin_le_adjoin ℂ _ (hA x))
      (IntermediateField.algebra_adjoin_le_adjoin ℂ _ (hA y))
  have h_mem_hyp_2074 : (AlgebraicIndependent.matroid ℂ (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))).Spanning
      (Set.range fun i : Fin n =>
        algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
          (Ideal.Quotient.mk q (MvPolynomial.X i))) := by
    rw [matroid_spanning_iff, ← IntermediateField.isAlgebraic_adjoin_iff_top, htop]
    exact ⟨fun z => isAlgebraic_algebraMap
      (⟨z, IntermediateField.mem_top⟩ : (⊤ : IntermediateField ℂ _))⟩
  have matrix_linear_mem_lem_1702 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q) =
      Algebra.trdeg ℂ (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q)) := by
    have h0 : Algebra.trdeg (MvPolynomial (Fin n) ℂ ⧸ q)
        (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q)) = 0 :=
      trdeg_eq_zero_iff.mpr
        (IsLocalization.isAlgebraic (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
          (nonZeroDivisors (MvPolynomial (Fin n) ℂ ⧸ q)))
    have : FaithfulSMul (MvPolynomial (Fin n) ℂ ⧸ q)
        (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q)) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr
        (IsFractionRing.injective (MvPolynomial (Fin n) ℂ ⧸ q) _)
    rw [← trdeg_add_eq ℂ (MvPolynomial (Fin n) ℂ ⧸ q)
      (A := FractionRing (MvPolynomial (Fin n) ℂ ⧸ q)), h0, add_zero]
  have hfin : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q) < Cardinal.aleph0 :=
    trdeg_lt_aleph0_of_finiteType
  show ((TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 q : ℕ) : ℕ∞) =
    (AlgebraicIndependent.matroid ℂ (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))).eRk
      (Set.range fun i : Fin n =>
        algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
          (Ideal.Quotient.mk q (MvPolynomial.X i)))
  rw [h_mem_hyp_2074.eRk_eq, ← Matroid.toENat_cRank_eq, matroid_cRank_eq, ← matrix_linear_mem_lem_1702]
  unfold TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206
  rw [← Cardinal.toNat_toENat, ENat.natCast_toNat (Cardinal.toENat_ne_top.mpr hfin)]

end

end TensorLiouvilleNs66.S.ArtinGaloisNs618
