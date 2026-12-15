module
public import Proofs.WittSubspace.Subspace2AbsStruct102

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

private lemma witt_subspace_prop_of_fin_place_lem_12 {K : Type} [Field K] [NumberField K]
    {T T' : Finset (FinitePlace K)} (hT : T ⊆ T') {x : K} (hx : IsFinPlaceFinPlaceNeZeroPred T x) :
    IsFinPlaceFinPlaceNeZeroPred T' x :=
  ⟨hx.1, fun v core_arithmetic_eq_lem_15176 => hx.2 v fun h => core_arithmetic_eq_lem_15176 (hT h)⟩

private lemma witt_subspace_prop_lem_352 {ι K : Type} [Field K] {y z : ι → K} {I : Finset ι}
    {c : K} (hc : c ≠ 0) (hz : ∀ j ∈ I, z j = c * y j) (hy : IsCardSumNeZeroPred y I) :
    IsCardSumNeZeroPred z I := by
  obtain ⟨hcard, coeff_ne_zero_of_val_lem, hsum, hsub⟩ := hy
  have matrix_eq_zero_lem_168 : ∀ J ⊆ I, ∑ j ∈ J, z j = c * ∑ j ∈ J, y j := fun J hJI => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => hz j (hJI hj)
  refine ⟨hcard, fun j hj => ?_, ?_, fun J hJI h_ideal_ne_zero_hyp => ?_⟩
  · rw [hz j hj]
    exact mul_ne_zero hc (coeff_ne_zero_of_val_lem j hj)
  · rw [matrix_eq_zero_lem_168 I subset_rfl, hsum, mul_zero]
  · rw [matrix_eq_zero_lem_168 J hJI.subset]
    exact mul_ne_zero hc (hsub J hJI h_ideal_ne_zero_hyp)

private lemma prod_eq_lem_294 {K : Type} [Field K] {k : ℕ} (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    sumDef_510 γ n / sumDef_510 δ n = ∏ i, (γ i / δ i) ^ n i := by
  unfold sumDef_510
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => (div_zpow (γ i) (δ i) (n i)).symm

theorem witt_subspace_eq_lem_194 : IsWittSubspaceEqPred1294 := by
  classical
  intro h_eq_hyp_3012 hfinite K _ _ r k a β I j₀ prop_fld_236
  choose T hT using fun j : Fin r => h_eq_hyp_3012 K (Fin k) fun i => β j i / β j₀ i
  refine (hfinite K (Finset.univ.biUnion T) r a I j₀ prop_fld_236).subset ?_
  rintro ρ ⟨n, artin_galois_exists_of_submodule_matrix_lem, rfl⟩
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · simp [coreArithmeticDef_628, prop_fld_236]
  · simp [coreArithmeticDef_628, hj]
  · simp only [coreArithmeticDef_628, hj, ↓reduceIte, prod_eq_lem_294]
    exact witt_subspace_prop_of_fin_place_lem_12 (Finset.subset_biUnion_of_mem T (Finset.mem_univ j)) (hT j n)
  · refine witt_subspace_prop_lem_352 (c := ((sumDef_510 (β j₀) n)⁻¹ : Kˣ)) (Units.ne_zero _)
      (fun j hj => ?_) artin_galois_exists_of_submodule_matrix_lem
    simp only [coreArithmeticDef_628, hj, ↓reduceIte, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
    ring

end Arithmetic2.Roth.Subspace2
