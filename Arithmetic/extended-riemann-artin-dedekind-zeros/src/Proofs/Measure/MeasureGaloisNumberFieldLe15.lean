module

public import Proofs.Measure.MeasureIntegralGalois2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section AuxNs5457

private theorem sum_le_lem_343 {k f : ℕ} (hf : f ≤ k) :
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

theorem aux_le_lem_2006 (h_step_3053 : ∀ t, auxDef_10122 β₀ η k (f t)) (hβ₀ : 0 < β₀) (hη : 0 < η) (hN : 1 ≤ N)
    (hM : 1 ≤ M) (hk : 1 ≤ k) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hf : c₁ * k ≤ finsetSumDef_65 β₀ η f) :
    c₁ ^ 2 * k / (4 * β₀) ≤
      finsetSumDef_65 β₀ η (fun β : Fin (N * k * M) => fun k'' =>
        f (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).1 k'' -
          (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).2) := by
  classical
  have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast hN
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  have aux_sym_7333 : (0 : ℝ) < M := by exact_mod_cast hM
  set I := Finset.Ico (0 : ℤ) (auxDef_7627 β₀ η)
  have aux_sym_8919 : ∀ aux_sym_2730 : ℤ, ∑ β : Fin (N * k * M),
      ((f (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).1 aux_sym_2730 -
        ((finProdFinEquiv.symm (finProdFinEquiv.symm β).1).2 : ℕ) : ℕ) : ℝ) =
      M * ∑ t, ∑ k' : Fin k, ((f t aux_sym_2730 - (k' : ℕ) : ℕ) : ℝ) := by
    intro aux_sym_2730
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun x : Fin (N * k) × Fin M => ((f (finProdFinEquiv.symm x.1).1 aux_sym_2730 -
        ((finProdFinEquiv.symm x.1).2 : ℕ) : ℕ) : ℝ)) (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun x : Fin N × Fin k => ((f x.1 aux_sym_2730 - (x.2 : ℕ) : ℕ) : ℝ))
      (fun _ => rfl), Fintype.sum_prod_type]
  set Q := ∑ aux_sym_2730 ∈ I, ∑ t, ((f t aux_sym_2730 : ℝ)) ^ 2
  have aux_sym_6613 : η * Q / (2 * N * k) ≤ finsetSumDef_65 β₀ η (fun β : Fin (N * k * M) => fun k'' =>
      f (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).1 k'' -
        (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).2) := by
    unfold finsetSumDef_65
    simp_rw [aux_sym_8919]
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun aux_sym_2730 _ => ?_
    have hS : (∑ t, ((f t aux_sym_2730 : ℝ)) ^ 2) / 2 ≤ ∑ t, ∑ k' : Fin k, ((f t aux_sym_2730 - (k' : ℕ) : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun t _ => sum_le_lem_343 ((h_step_3053 t).1 aux_sym_2730)
    have e : (M : ℝ) * (∑ t, ∑ k' : Fin k, ((f t aux_sym_2730 - (k' : ℕ) : ℕ) : ℝ)) / ((N * k * M : ℕ) : ℝ) =
        (∑ t, ∑ k' : Fin k, ((f t aux_sym_2730 - (k' : ℕ) : ℕ) : ℝ)) / (N * k) := by
      push_cast
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ N * k)
    linarith
  set F := ∑ aux_sym_2730 ∈ I, ∑ t, (f t aux_sym_2730 : ℝ)
  set S := I.filter fun aux_sym_2730 : ℤ => ((aux_sym_2730 : ℝ) + 1) * η ≤ β₀
  have h_step_49295 : F = ∑ aux_sym_2730 ∈ S, ∑ t, (f t aux_sym_2730 : ℝ) := by
    refine (Finset.sum_filter_of_ne fun aux_sym_2730 _ hA => ?_).symm
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
    exact ((h_step_3053 t).2 aux_sym_2730 (by exact_mod_cast ht)).2
  have hcard : (S.card : ℝ) ≤ β₀ / η := by
    have hsub : S ⊆ Finset.Ico (0 : ℤ) ⌊β₀ / η⌋ := by
      intro aux_sym_2730 h_step_3248
      rw [Finset.mem_filter, Finset.mem_Ico] at h_step_3248
      rw [Finset.mem_Ico]
      refine ⟨h_step_3248.1.1, ?_⟩
      have h1 : ((aux_sym_2730 : ℝ) + 1) ≤ β₀ / η := by rw [le_div_iff₀ hη]; exact h_step_3248.2
      have h2 : aux_sym_2730 + 1 ≤ ⌊β₀ / η⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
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
  have h_step_16477 : F ^ 2 ≤ S.card * ∑ aux_sym_2730 ∈ S, (∑ t, (f t aux_sym_2730 : ℝ)) ^ 2 := by
    rw [h_step_49295]
    exact sq_sum_le_card_mul_sum_sq
  have h_step_24468 : ∀ aux_sym_2730, (∑ t, (f t aux_sym_2730 : ℝ)) ^ 2 ≤ N * ∑ t, ((f t aux_sym_2730 : ℝ)) ^ 2 := by
    intro aux_sym_2730
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun t => (f t aux_sym_2730 : ℝ))
    simpa using h
  have h_step_22712 : ∑ aux_sym_2730 ∈ S, ∑ t, ((f t aux_sym_2730 : ℝ)) ^ 2 ≤ Q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have h_step_17208 : 0 ≤ Q := by positivity
  have hCS : η * F ^ 2 ≤ β₀ * N * Q := by
    have h1 : ∑ aux_sym_2730 ∈ S, (∑ t, (f t aux_sym_2730 : ℝ)) ^ 2 ≤ N * Q :=
      (Finset.sum_le_sum fun aux_sym_2730 _ => h_step_24468 aux_sym_2730).trans (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h_step_22712 aux_sym_6804.le)
    have h2 : F ^ 2 ≤ β₀ / η * (N * Q) :=
      h_step_16477.trans (mul_le_mul hcard h1 (by positivity) (by positivity))
    have h3 : η * (β₀ / η * (N * Q)) = β₀ * N * Q := by field_simp
    nlinarith
  have hmf : finsetSumDef_65 β₀ η f = η * F / N := by
    unfold finsetSumDef_65
    rw [← Finset.sum_div, mul_div_assoc]
  rw [hmf] at hf
  have hX : c₁ * k * N ≤ η * F := by
    rw [le_div_iff₀ aux_sym_6804] at hf
    linarith
  have h1 : (c₁ * k * N) ^ 2 ≤ (η * F) ^ 2 := pow_le_pow_left₀ (by positivity) hX 2
  have h2 : c₁ ^ 2 * k ^ 2 * N ≤ η * β₀ * Q := by
    have e : (η * F) ^ 2 = η * (η * F ^ 2) := by ring
    have h3 : (c₁ * k * N) ^ 2 ≤ η * (β₀ * N * Q) := by
      rw [e] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hCS hη.le)
    have e2 : (c₁ * k * N) ^ 2 = (c₁ ^ 2 * k ^ 2 * N) * N := by ring
    have aux_sym_7858 : η * (β₀ * N * Q) = (η * β₀ * Q) * N := by ring
    rw [e2, aux_sym_7858] at h3
    exact le_of_mul_le_mul_right h3 aux_sym_6804
  refine le_trans ?_ aux_sym_6613
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hη.le hβ₀.le) h_step_17208]

end AuxNs5457

end aux_sym_10207.AuxNs214
