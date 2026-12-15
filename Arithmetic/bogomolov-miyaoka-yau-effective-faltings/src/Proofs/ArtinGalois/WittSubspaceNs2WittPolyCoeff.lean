import Proofs.WittSubspace.WittSubspaceNs2MvpolyPolyNe

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

namespace ArtinGaloisNs1546

open Polynomial

theorem witt_poly_coeff_eq_lem_2 {F : Type} [Field F] [NumberField F] [Algebra F ArtinGaloisStruct462] (hP : WittSubspaceSystemNs)
    (S : Finset ArtinGaloisStruct462) (hS : ∀ (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462), ∀ a ∈ S, γ a ∈ S) :
    ∃ p : F[X], p.map (algebraMap F ArtinGaloisStruct462) = ∏ a ∈ S, (Polynomial.X - Polynomial.C a) := by
  classical
  set q : ArtinGaloisStruct462[X] := ∏ a ∈ S, (Polynomial.X - Polynomial.C a) with hq
  have hfix : ∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, q.map (γ : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) = q := by
    intro γ
    have h_step_hyp_6472 : S.image γ = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        exact hS γ a ha
      · rw [Finset.card_image_of_injective _ γ.injective]
    rw [hq, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    conv_rhs => rw [← h_step_hyp_6472]
    rw [Finset.prod_image (fun x _ y _ h => γ.injective h)]
    rfl
  have hl : q ∈ Polynomial.lifts (algebraMap F ArtinGaloisStruct462) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨c, hc⟩ := (hP F).2.2.1 (q.coeff n) (fun γ => by
      have := congrArg (fun r => r.coeff n) (hfix γ)
      simpa [Polynomial.coeff_map] using this)
    exact ⟨c, hc⟩
  obtain ⟨p, hp⟩ := (Polynomial.mem_lifts q).1 hl
  exact ⟨p, hp⟩

end ArtinGaloisNs1546

theorem ArtinGaloisNs1546 : IsWittSubspaceEqPred1406 := by
  intro hL d s
  refine ⟨d * s.factorial, ?_⟩
  intro F _ _ _ hd b hb
  classical
  set S : Finset ArtinGaloisStruct462 := Finset.univ.image b with h_step_hyp_43226
  have hS : ∀ (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462), ∀ a ∈ S, γ a ∈ S := by
    intro γ a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, hj⟩ := hb.schemes_curves_eq_lem_248 γ i
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj.symm⟩
  obtain ⟨p, hp⟩ := ArtinGaloisNs1546.witt_poly_coeff_eq_lem_2 hL.plain S hS
  have hsplit : (p.map (algebraMap F ArtinGaloisStruct462)).Splits := IsAlgClosed.splits _
  set K : IntermediateField F ArtinGaloisStruct462 := IntermediateField.adjoin F (p.rootSet ArtinGaloisStruct462) with hK
  haveI : Polynomial.IsSplittingField F K p :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  haveI : Normal F K := Normal.of_isSplittingField p
  haveI : FiniteDimensional F K := Polynomial.IsSplittingField.finiteDimensional K p
  have hroots : p.rootSet ArtinGaloisStruct462 = S := by
    rw [Polynomial.rootSet_def, Polynomial.aroots_def, hp, Polynomial.roots_prod_X_sub_C S]
    simp
  have polynomial_rings_eq_lem_1442 : (∏ a ∈ S, (Polynomial.X - Polynomial.C a)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a).ne_zero
  have hsep : p.Separable := by
    rw [← Polynomial.separable_map (algebraMap F ArtinGaloisStruct462), hp]
    refine (Polynomial.nodup_roots_iff_of_splits polynomial_rings_eq_lem_1442 (IsAlgClosed.splits _)).1 ?_
    rw [Polynomial.roots_prod_X_sub_C S]
    exact S.nodup
  haveI : Fact (p.map (algebraMap F ArtinGaloisStruct462)).Splits := ⟨hsplit⟩
  have IsPolyCoeffNatDegLePred6 : Module.finrank F K ≤ s.factorial := by
    rw [(Polynomial.IsSplittingField.algEquiv K p).toLinearEquiv.finrank_eq,
      ← Polynomial.Gal.card_of_separable hsep]
    refine (Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective p ArtinGaloisStruct462)).trans ?_
    rw [Nat.card_perm]
    apply Nat.factorial_le
    rw [Nat.card_eq_card_toFinset, Set.toFinset_congr hroots, Finset.toFinset_coe]
    exact Finset.card_image_le.trans (by simp)
  haveI : FiniteDimensional ℚ K := Module.Finite.trans F K
  haveI : NumberField K := ⟨⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [← Module.finrank_mul_finrank ℚ F K]
    exact Nat.mul_le_mul hd IsPolyCoeffNatDegLePred6
  · rintro a ⟨c, rfl⟩
    exact ⟨algebraMap F K c, (IsScalarTower.algebraMap_apply F K ArtinGaloisStruct462 c).symm⟩
  · intro i
    refine ⟨⟨b i, IntermediateField.subset_adjoin F _ ?_⟩, rfl⟩
    rw [hroots]
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  · intro γ
    refine ⟨((γ.restrictNormal K : K ≃ₐ[F] K) : K →+* K), fun a => ?_⟩
    exact AlgEquiv.restrictNormal_commutes γ K a

end Arithmetic2.Parshin.WittSubspaceNs2
