import Proofs.WittVector.WittMvpolyMatrix63

section

namespace aux_sym_4781.aux_sym_9190.AuxNs896
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450
open scoped Pointwise

theorem aux_lem_19486 : mvpolyPrimeCoeffDef_15 := by
  classical
  intro p _ K _ ι _ n e m D q hc ht a ha l
  let w : (aux_sym_384 fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 = l then p ^ v.1.2 else 0
  change Finsupp.weight w a ≤ (D + 1) * p ^ m
  unfold mvpolyCoeffFinsuppDef_2 at ha
  obtain ⟨b, hb, ha⟩ := Finset.mem_biUnion.mp (support_sum ha)
  obtain ⟨h_step_1329, h12, a3, h3, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha)
  obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h12)
  have hM1 := IsWeightedHomogeneous.prod (R := K) (w := w) Finset.univ
    (fun i => X (auxDef_8925 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight
        (aux_sym_8528.auxDef_4189 p i) b))
    (fun i => (D * p ^ m - Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b) • w
        (auxDef_8925 m (e.symm i)))
    (fun i _ => (isWeightedHomogeneous_X K w _).pow _)
  have hM2 := IsWeightedHomogeneous.prod (R := K) (w := w) b.support
    (fun v => X (auxDef_3207 m (e.symm v.1, v.2)) ^ b v)
    (fun v => b v • w (auxDef_3207 m (e.symm v.1, v.2)))
    (fun v _ => (isWeightedHomogeneous_X K w _).pow _)
  have aux_sym_5848 := hM1 (mem_support_iff.mp h2)
  have h_step_26305 := hM2 (mem_support_iff.mp h3)
  have aux_sym_4074 : (∑ i, (D * p ^ m - Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b) • w (auxDef_8925 m
      (e.symm i))) =
      D * p ^ m - Finsupp.weight (aux_sym_8528.auxDef_4189 p (e l)) b := by
    have : ∀ i, (D * p ^ m - Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b) • w (auxDef_8925 m
        (e.symm i)) =
        if i = e l then D * p ^ m - Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b else 0 := by
      intro i
      simp only [w, auxDef_8925, pow_zero, smul_eq_mul, Equiv.symm_apply_eq]
      split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h_step_49251 : (∑ v ∈ b.support, b v • w (auxDef_3207 m (e.symm v.1, v.2))) =
      Finsupp.weight (aux_sym_8528.auxDef_4189 p (e l)) b := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [w, auxDef_3207, aux_sym_8528.auxDef_4189, Equiv.symm_apply_eq]
  obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp
    ((support_rename_of_injective (p := q.coeff b) (f := fun i => auxDef_8925 m (e.symm i)) (by
      intro i j hij
      simpa [auxDef_8925] using congrArg (fun v : aux_sym_384 fun _ : ι => m + 1 => v.1.1) hij)) ▸ h1)
  have hw1 :
      Finsupp.weight w (Finsupp.mapDomain (fun i => auxDef_8925 m (e.symm i)) a0) ≤ p ^ m := by
    rw [Finsupp.weight_apply,
      Finsupp.sum_mapDomain_index (by simp) (by intros; exact add_mul _ _ _)]
    have hle : a0 ∈ {a : Fin n →₀ ℕ | ∀ i, a i ≤ p ^ m} := by
      have h := hc b
      unfold mvpolySubmoduleDef_2 restrictSupport at h
      exact (show ((q.coeff b).support : Set (Fin n →₀ ℕ)) ⊆ _ from h) ha0
    replace hle := hle (e l)
    calc a0.sum (fun i c => c • w (auxDef_8925 m (e.symm i)))
        = a0.sum (fun i c => if i = e l then c else 0) := by
          refine Finsupp.sum_congr fun i _ => ?_
          simp only [w, auxDef_8925, pow_zero, smul_eq_mul, Equiv.symm_apply_eq]
          split_ifs <;> simp
      _ ≤ a0 (e l) := by
          rw [Finsupp.sum, Finset.sum_ite_eq']
          split_ifs <;> simp
      _ ≤ p ^ m := hle
  have hbl := ht b hb (e l)
  rw [map_add, map_add, aux_sym_5848, h_step_26305, aux_sym_4074, h_step_49251]
  rw [add_mul, one_mul]
  omega

end aux_sym_4781.aux_sym_9190.AuxNs896
