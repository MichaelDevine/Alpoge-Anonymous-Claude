import Proofs.WittSubspace.WittSubspaceNs138Poly94

section

namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open scoped Pointwise

theorem witt_subspace_eq_lem_2078 : IsMvpolyPolyPrimeLePred24 := by
  classical
  intro p _ K _ ι _ n e m D q hc ht a ha l
  let w : (ConvexMeasureNs106 fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 = l then p ^ v.1.2 else 0
  change Finsupp.weight w a ≤ (D + 1) * p ^ m
  unfold mvpolyPolyDef_234 at ha
  obtain ⟨b, hb, ha⟩ := Finset.mem_biUnion.mp (support_sum ha)
  obtain ⟨h_step_hyp_1558, h12, a3, h3, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha)
  obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h12)
  have hM1 := IsWeightedHomogeneous.prod (R := K) (w := w) Finset.univ
    (fun i => X (polyDef_94 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight
        (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b))
    (fun i => (D * p ^ m - Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b) • w
        (polyDef_94 m (e.symm i)))
    (fun i _ => (isWeightedHomogeneous_X K w _).pow _)
  have hM2 := IsWeightedHomogeneous.prod (R := K) (w := w) b.support
    (fun v => X (mvpolyPolyDef_342 m (e.symm v.1, v.2)) ^ b v)
    (fun v => b v • w (mvpolyPolyDef_342 m (e.symm v.1, v.2)))
    (fun v _ => (isWeightedHomogeneous_X K w _).pow _)
  have core_arithmetic_exists_lem_718 := hM1 (mem_support_iff.mp h2)
  have h_le_hyp_7358 := hM2 (mem_support_iff.mp h3)
  have det_eq_lem_132 : (∑ i, (D * p ^ m - Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b) • w (polyDef_94 m
      (e.symm i))) =
      D * p ^ m - Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p (e l)) b := by
    have : ∀ i, (D * p ^ m - Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b) • w (polyDef_94 m
        (e.symm i)) =
        if i = e l then D * p ^ m - Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b else 0 := by
      intro i
      simp only [w, polyDef_94, pow_zero, smul_eq_mul, Equiv.symm_apply_eq]
      split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h_le_hyp_13608 : (∑ v ∈ b.support, b v • w (mvpolyPolyDef_342 m (e.symm v.1, v.2))) =
      Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p (e l)) b := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [w, mvpolyPolyDef_342, WittSubspaceNs940.IsWittPrimeMonoLePred, Equiv.symm_apply_eq]
  obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp
    ((support_rename_of_injective (p := q.coeff b) (f := fun i => polyDef_94 m (e.symm i)) (by
      intro i j hij
      simpa [polyDef_94] using congrArg (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => v.1.1) hij)) ▸ h1)
  have hw1 :
      Finsupp.weight w (Finsupp.mapDomain (fun i => polyDef_94 m (e.symm i)) a0) ≤ p ^ m := by
    rw [Finsupp.weight_apply,
      Finsupp.sum_mapDomain_index (by simp) (by intros; exact add_mul _ _ _)]
    have hle : a0 ∈ {a : Fin n →₀ ℕ | ∀ i, a i ≤ p ^ m} := by
      have h := hc b
      unfold IsWittMvpolyPolyLePred30 restrictSupport at h
      exact (show ((q.coeff b).support : Set (Fin n →₀ ℕ)) ⊆ _ from h) ha0
    replace hle := hle (e l)
    calc a0.sum (fun i c => c • w (polyDef_94 m (e.symm i)))
        = a0.sum (fun i c => if i = e l then c else 0) := by
          refine Finsupp.sum_congr fun i _ => ?_
          simp only [w, polyDef_94, pow_zero, smul_eq_mul, Equiv.symm_apply_eq]
          split_ifs <;> simp
      _ ≤ a0 (e l) := by
          rw [Finsupp.sum, Finset.sum_ite_eq']
          split_ifs <;> simp
      _ ≤ p ^ m := hle
  have hbl := ht b hb (e l)
  rw [map_add, map_add, core_arithmetic_exists_lem_718, h_le_hyp_7358, det_eq_lem_132, h_le_hyp_13608]
  rw [add_mul, one_mul]
  omega

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
