module
public import Proofs.Valuation.ValuationDerivationPoly3
public import Proofs.IntermediateField.IntermediateFieldPolyAlgHom14
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEqZero2
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe16

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [aux_sym_6047 k K]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem eq_of_alg_hom_lem_58 {t : K} {ι : Type} {a : ι → k} (ha : Function.Injective a) (P : aux_sym_360 k K)
    {i j : ι} (hi : P.1 (t - algebraMap k K (a i)) < 1) (hj : P.1 (t - algebraMap k K (a j)) < 1) : i = j := by
  refine ha (sub_eq_zero.mp (by_contra fun hij => ?_))
  have h2 : algebraMap k K (a i - a j) = (t - algebraMap k K (a j)) - (t - algebraMap k K (a i)) := by
    rw [map_sub]; ring
  have h3 := lt_of_le_of_lt (Valuation.map_sub P.1 _ _) (max_lt hj hi)
  rw [← h2, P.2.2 _ hij] at h3
  exact lt_irrefl _ h3

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aeval_le_lem_3 (P : aux_sym_360 k K) {t : K} {n : ℤ} (hn : 0 ≤ n) (ht : P.1 t ≤ WithZero.exp n)
    {E : k[X]} {p : ℕ} (hE : E.natDegree ≤ p) : P.1 (aeval t E) ≤ WithZero.exp (p * n) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hE)]
  refine P.1.map_sum_le fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine (mul_le_of_le_one_left' (alg_hom_le_lem_19 P _)).trans ((pow_le_pow_left₀ zero_le ht i).trans ?_)
  rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
  have hip : (i : ℤ) ≤ p := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact mul_le_mul_of_nonneg_right hip hn

theorem AuxNs4401.AuxNs4128.aeval_sum_eq_zero_of_poly_lem_2 {σ : AuxNs38} {β : AuxNs4401 σ} {ξ : K} {sec : σ.aux_sym_4509 → K}
    {π : k[X]} {a : Fin β.r → k} (h : β.AuxNs4128 ξ sec π a) (hξ : auxDef_12956 k ξ) (hd : (β.d : k) ≠ 0) {p : ℕ}
    {f : K} (hf : f ∈ submoduleDef_147 k ξ (p + 1)) {E : k[X]} (hE : E.natDegree ≤ p) :
    ∑ i, sumDef_32 k (aeval ξ π) (algHomDef_64 (aeval ξ π) (a i)
      (f / aux_sym_1376 k ξ (aeval ξ π) ^ (p + 1) * aeval (aeval ξ π) E)) = 0 := by
  classical
  set t := aeval ξ π with h_step_26333
  have ht : auxDef_12956 k t := h.aux_sym_4098
  have hD : aux_sym_1376 k ξ t ≠ 0 := (aux_iff_lem_1412 hξ).1 ht
  have aux_sym_9449 : ∀ c : k, t - algebraMap k K c ≠ 0 := fun c e =>
    ht.1 (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap c)
  have h_step_25290 : ∀ P : aux_sym_360 k K, aux_sym_10661 k t P = aux_sym_10661 k ξ P + P.aux_sym_61 (aux_sym_1376 k ξ t) := fun P => by
    have := congrArg (fun D : aux_sym_4569 k K => D P) (aux_eq_lem_2051 hξ ht)
    simpa only [Finsupp.add_apply, aux_eq_lem_1001] using this
  have hf' : f ∈ aux_sym_2217 (((p + 1 : ℕ) : ℤ) • aux_sym_10661 k ξ) := hf
  have hq : ∀ P : aux_sym_360 k K, P.1 (f / aux_sym_1376 k ξ t ^ (p + 1)) ≤ WithZero.exp (((p : ℤ) + 1) * aux_sym_10661 k t P) := by
    intro P
    rcases eq_or_ne f 0 with rfl | aux_sym_706
    · simp
    have aux_sym_5406 : (aux_sym_1376 k ξ t ^ (p + 1))⁻¹ = aux_sym_1376 k ξ t ^ (-((p + 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
    have aux_sym_8036 : (aux_sym_1376 k ξ t ^ (p + 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hD)
    have h_step_26621 : P.aux_sym_61 (f / aux_sym_1376 k ξ t ^ (p + 1)) = P.aux_sym_61 f - ((p : ℤ) + 1) * P.aux_sym_61 (aux_sym_1376 k ξ t) := by
      rw [div_eq_mul_inv, P.aux_lem_136 aux_sym_706 aux_sym_8036, aux_sym_5406, P.aux_eq_lem_11419]; push_cast; ring
    have hfP := (aux_iff_lem_1910 aux_sym_706).1 hf' P
    simp only [Finsupp.smul_apply, smul_eq_mul] at hfP
    push_cast at hfP
    rw [P.aux_eq_lem_12141 (div_ne_zero aux_sym_706 (pow_ne_zero _ hD)), WithZero.exp_le_exp, h_step_26621, h_step_25290 P]
    nlinarith [hfP]
  set g := f / aux_sym_1376 k ξ t ^ (p + 1) * aeval t E with h_step_39327
  have h_step_20522 : ∀ P : aux_sym_360 k K, (∀ i, ¬P.1 (t - algebraMap k K (a i)) < 1) →
      P.1 g ≤ WithZero.exp (aux_sym_10661 k t P) := by
    intro P hP
    rw [h_step_39327, map_mul]
    by_cases h_step_11376 : P.1 ξ ≤ 1
    · have h0 : aux_sym_10661 k t P = 0 := by rw [aux_eq_lem_946 ht]; exact h.aux_sym_6812 P h_step_11376 hP
      have aux_sym_4735 : P.1 (aeval t E) ≤ 1 := aeval_le_of_poly_lem_7 P (aeval_le_of_poly_lem_7 P h_step_11376 π) E
      have h_step_38416 := hq P
      rw [h0, mul_zero, WithZero.exp_zero] at h_step_38416
      rw [h0, WithZero.exp_zero]
      exact mul_le_one' h_step_38416 aux_sym_4735
    · obtain ⟨-, aux_sym_8921⟩ := h.infinity P h_step_11376
      have htne : t ≠ 0 := fun e => ht.1 (e ▸ isAlgebraic_zero)
      have hn : ((P.aux_sym_61 t : ℤ) : k) ≠ 0 := by rw [aux_sym_8921]; push_cast; exact neg_ne_zero.2 hd
      have hW : aux_sym_10661 k t P = -(β.d : ℤ) - 1 := by
        rw [aux_eq_lem_946 ht, auxDef_1521, (aux_ne_zero_lem_743 P htne hn).2, aux_sym_8921]
      have h_step_54047 : P.1 (aeval t E) ≤ WithZero.exp (p * (β.d : ℤ)) :=
        aeval_le_lem_3 P (Int.natCast_nonneg _) (by rw [P.aux_eq_lem_12141 htne, aux_sym_8921, neg_neg]) hE
      refine (mul_le_mul' (hq P) h_step_54047).trans ?_
      rw [← WithZero.exp_add, WithZero.exp_le_exp, hW]
      nlinarith [Int.natCast_nonneg p]
  have hmem : ∀ i, algHomDef_64 t (a i) g ∈ aux_sym_4330 k K := fun i =>
    aux_mem_lem_2604 ((aux_lem_573 (aux_sym_9449 (a i))).subset fun P hP => by
      simp only [Set.mem_ofPred_eq] at hP ⊢
      intro h1
      apply hP
      simp only [algHomDef_64, h1, lt_irrefl, ↓reduceIte, map_zero, zero_le])
  have hsum : (∑ i, algHomDef_64 t (a i) g) ∈ aux_sym_4330 k K := Submodule.sum_mem _ fun i _ => hmem i
  have h_step_12352 : ((fun _ => g) - ∑ i, algHomDef_64 t (a i) g) ∈ aux_sym_7833 (aux_sym_10661 k t) := by
    show ∀ P, _
    intro P
    simp only [Pi.sub_apply, Finset.sum_apply]
    by_cases hP : ∃ i, P.1 (t - algebraMap k K (a i)) < 1
    · obtain ⟨i, hi⟩ := hP
      rw [Finset.sum_eq_single i (fun j _ hji => by
          simp only [algHomDef_64, show ¬P.1 (t - algebraMap k K (a j)) < 1 from
            fun hj => hji (eq_of_alg_hom_lem_58 h.injective P hj hi), ↓reduceIte])
        (fun hi' => absurd (Finset.mem_univ i) hi')]
      simp only [algHomDef_64, hi, ↓reduceIte, sub_self, map_zero, zero_le]
    · rw [not_exists] at hP
      rw [Finset.sum_eq_zero fun i _ => by simp only [algHomDef_64, hP i, ↓reduceIte], sub_zero]
      exact h_step_20522 P hP
  have key := aux_eq_lem_643 ht (aux_mem_lem_2040 g) hsum
  rw [aux_eq_zero_lem_764 ht h_step_12352, aux_eq_zero_lem_462 ht] at key
  rw [← sum_eq_of_finset_lem_46 ht _ fun i _ => hmem i]
  linear_combination key

end aux_sym_5167.aux_sym_3096
