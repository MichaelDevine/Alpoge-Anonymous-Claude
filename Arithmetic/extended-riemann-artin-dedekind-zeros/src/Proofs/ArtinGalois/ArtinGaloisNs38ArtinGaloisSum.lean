module

public import Proofs.ArtinGalois.ArtinGaloisNs38Slice

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section CoreArithmeticNs3194

private theorem artin_galois_prop_of_sum_lem_50 {k f : ℕ} (hf : f ≤ k) :
    (f : ℝ) ^ 2 / 2 ≤ ∑ k' : Fin k, ((f - (k' : ℕ) : ℕ) : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((f - i : ℕ) : ℝ)) k]
  have hsub : ∑ i ∈ Finset.range f, ((f - i : ℕ) : ℝ) ≤ ∑ i ∈ Finset.range k, ((f - i : ℕ) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hf) fun _ _ _ => by positivity
  have hrefl : ∑ i ∈ Finset.range f, ((f - i : ℕ) : ℝ) = ∑ i ∈ Finset.range f, ((i + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_range_reflect (fun i => ((i + 1 : ℕ) : ℝ)) f]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    congr 1
    omega
  have hind : ∀ m : ℕ, (m : ℝ) ^ 2 / 2 ≤ ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      push_cast at ih ⊢
      nlinarith
  linarith [hind f]

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem artin_galois_le_lem_656 (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η k (f t)) (hβ₀ : 0 < β₀) (hη : 0 < η) (hN : 1 ≤ N)
    (hM : 1 ≤ M) (hk : 1 ≤ k) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hf : c₁ * k ≤ sumDef_292 β₀ η f) :
    c₁ ^ 2 * k / (4 * β₀) ≤
      sumDef_292 β₀ η (fun β : Fin (N * k * M) => fun k'' =>
        f (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).1 k'' -
          (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).2) := by
  classical
  have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast hN
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  have prop_fld_1538 : (0 : ℝ) < M := by exact_mod_cast hM
  set I := Finset.Ico (0 : ℤ) (artinGaloisDef_898 β₀ η)
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ IsCoreArithmeticLePred110 : ℤ, ∑ β : Fin (N * k * M),
      ((f (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).1 IsCoreArithmeticLePred110 -
        ((finProdFinEquiv.symm (finProdFinEquiv.symm β).1).2 : ℕ) : ℕ) : ℝ) =
      M * ∑ t, ∑ k' : Fin k, ((f t IsCoreArithmeticLePred110 - (k' : ℕ) : ℕ) : ℝ) := by
    intro IsCoreArithmeticLePred110
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun x : Fin (N * k) × Fin M => ((f (finProdFinEquiv.symm x.1).1 IsCoreArithmeticLePred110 -
        ((finProdFinEquiv.symm x.1).2 : ℕ) : ℕ) : ℝ)) (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun x : Fin N × Fin k => ((f x.1 IsCoreArithmeticLePred110 - (x.2 : ℕ) : ℕ) : ℝ))
      (fun _ => rfl), Fintype.sum_prod_type]
  set Q := ∑ IsCoreArithmeticLePred110 ∈ I, ∑ t, ((f t IsCoreArithmeticLePred110 : ℝ)) ^ 2
  have ideal_iff_lem_88 : η * Q / (2 * N * k) ≤ sumDef_292 β₀ η (fun β : Fin (N * k * M) => fun k'' =>
      f (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).1 k'' -
        (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).2) := by
    unfold sumDef_292
    simp_rw [core_arithmetic_eq_of_has_deriv_lem_2]
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun IsCoreArithmeticLePred110 _ => ?_
    have hS : (∑ t, ((f t IsCoreArithmeticLePred110 : ℝ)) ^ 2) / 2 ≤ ∑ t, ∑ k' : Fin k, ((f t IsCoreArithmeticLePred110 - (k' : ℕ) : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun t _ => artin_galois_prop_of_sum_lem_50 ((h_le_hyp_860 t).1 IsCoreArithmeticLePred110)
    have e : (M : ℝ) * (∑ t, ∑ k' : Fin k, ((f t IsCoreArithmeticLePred110 - (k' : ℕ) : ℕ) : ℝ)) / ((N * k * M : ℕ) : ℝ) =
        (∑ t, ∑ k' : Fin k, ((f t IsCoreArithmeticLePred110 - (k' : ℕ) : ℕ) : ℝ)) / (N * k) := by
      push_cast
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ N * k)
    linarith
  set F := ∑ IsCoreArithmeticLePred110 ∈ I, ∑ t, (f t IsCoreArithmeticLePred110 : ℝ)
  set S := I.filter fun IsCoreArithmeticLePred110 : ℤ => ((IsCoreArithmeticLePred110 : ℝ) + 1) * η ≤ β₀
  have h_mem_hyp_3848 : F = ∑ IsCoreArithmeticLePred110 ∈ S, ∑ t, (f t IsCoreArithmeticLePred110 : ℝ) := by
    refine (Finset.sum_filter_of_ne fun IsCoreArithmeticLePred110 _ hA => ?_).symm
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
    exact ((h_le_hyp_860 t).2 IsCoreArithmeticLePred110 (by exact_mod_cast ht)).2
  have hcard : (S.card : ℝ) ≤ β₀ / η := by
    have hsub : S ⊆ Finset.Ico (0 : ℤ) ⌊β₀ / η⌋ := by
      intro IsCoreArithmeticLePred110 h_le_hyp_916
      rw [Finset.mem_filter, Finset.mem_Ico] at h_le_hyp_916
      rw [Finset.mem_Ico]
      refine ⟨h_le_hyp_916.1.1, ?_⟩
      have h1 : ((IsCoreArithmeticLePred110 : ℝ) + 1) ≤ β₀ / η := by rw [le_div_iff₀ hη]; exact h_le_hyp_916.2
      have h2 : IsCoreArithmeticLePred110 + 1 ≤ ⌊β₀ / η⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
      omega
    have hc := Finset.card_le_card hsub
    rw [Int.card_Ico, sub_zero] at hc
    have hq : (0 : ℝ) ≤ β₀ / η := by positivity
    rcases le_or_gt 0 ⌊β₀ / η⌋ with h0 | h0
    · have e : ((⌊β₀ / η⌋.toNat : ℕ) : ℝ) = ((⌊β₀ / η⌋ : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
      calc (S.card : ℝ) ≤ ((⌊β₀ / η⌋.toNat : ℕ) : ℝ) := by exact_mod_cast hc
        _ = ((⌊β₀ / η⌋ : ℤ) : ℝ) := e
        _ ≤ β₀ / η := Int.floor_le _
    · have : ⌊β₀ / η⌋.toNat = 0 := Int.toNat_of_nonpos h0.le
      rw [this] at hc
      have : S.card = 0 := by omega
      rw [this, Nat.cast_zero]
      exact hq
  have h_card_sum_le_hyp : F ^ 2 ≤ S.card * ∑ IsCoreArithmeticLePred110 ∈ S, (∑ t, (f t IsCoreArithmeticLePred110 : ℝ)) ^ 2 := by
    rw [h_mem_hyp_3848]
    exact sq_sum_le_card_mul_sum_sq
  have h_step_hyp_27678 : ∀ IsCoreArithmeticLePred110, (∑ t, (f t IsCoreArithmeticLePred110 : ℝ)) ^ 2 ≤ N * ∑ t, ((f t IsCoreArithmeticLePred110 : ℝ)) ^ 2 := by
    intro IsCoreArithmeticLePred110
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun t => (f t IsCoreArithmeticLePred110 : ℝ))
    simpa using h
  have h_lt_hyp_898 : ∑ IsCoreArithmeticLePred110 ∈ S, ∑ t, ((f t IsCoreArithmeticLePred110 : ℝ)) ^ 2 ≤ Q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have h_ne_zero_hyp_604 : 0 ≤ Q := by positivity
  have hCS : η * F ^ 2 ≤ β₀ * N * Q := by
    have h1 : ∑ IsCoreArithmeticLePred110 ∈ S, (∑ t, (f t IsCoreArithmeticLePred110 : ℝ)) ^ 2 ≤ N * Q :=
      (Finset.sum_le_sum fun IsCoreArithmeticLePred110 _ => h_step_hyp_27678 IsCoreArithmeticLePred110).trans (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h_lt_hyp_898 val_fld_4070.le)
    have h2 : F ^ 2 ≤ β₀ / η * (N * Q) :=
      h_card_sum_le_hyp.trans (mul_le_mul hcard h1 (by positivity) (by positivity))
    have h3 : η * (β₀ / η * (N * Q)) = β₀ * N * Q := by field_simp
    nlinarith
  have hmf : sumDef_292 β₀ η f = η * F / N := by
    unfold sumDef_292
    rw [← Finset.sum_div, mul_div_assoc]
  rw [hmf] at hf
  have hX : c₁ * k * N ≤ η * F := by
    rw [le_div_iff₀ val_fld_4070] at hf
    linarith
  have h1 : (c₁ * k * N) ^ 2 ≤ (η * F) ^ 2 := pow_le_pow_left₀ (by positivity) hX 2
  have h2 : c₁ ^ 2 * k ^ 2 * N ≤ η * β₀ * Q := by
    have e : (η * F) ^ 2 = η * (η * F ^ 2) := by ring
    have h3 : (c₁ * k * N) ^ 2 ≤ η * (β₀ * N * Q) := by
      rw [e] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hCS hη.le)
    have e2 : (c₁ * k * N) ^ 2 = (c₁ ^ 2 * k ^ 2 * N) * N := by ring
    have matrix_linear_eq_lem_9940 : η * (β₀ * N * Q) = (η * β₀ * Q) * N := by ring
    rw [e2, matrix_linear_eq_lem_9940] at h3
    exact le_of_mul_le_mul_right h3 val_fld_4070
  refine le_trans ?_ ideal_iff_lem_88
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hη.le hβ₀.le) h_ne_zero_hyp_604]

end CoreArithmeticNs3194

end ArtinDedekindLSeries.ArtinGaloisNs38
