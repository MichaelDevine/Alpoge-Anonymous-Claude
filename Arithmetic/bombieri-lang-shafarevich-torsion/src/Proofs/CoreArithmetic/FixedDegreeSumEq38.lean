import Proofs.WittSubspace.FixedDegreePrimeSuppSum

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open Finset

private lemma sum_eq_lem_38 {α : Type} [Fintype α] (w : α → ℕ) (f : α →₀ ℕ) :
    Finsupp.weight w f = ∑ a, f a * w a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

private lemma core_arithmetic_eq_zero_of_supp_lem_2 {p m N : ℕ} (I : CombinatoricsGraphNs4 fun _ : Fin N × Fin N => m + 1)
    (hsupp : ∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) {i k : Fin N} (hki : k < i) :
    absDef_436 p I (i, k) = 0 := by
  unfold absDef_436
  rw [sum_eq_lem_38]
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs with h
  · have core_arithmetic_eq_lem_15176 : I v = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      have := hsupp v (Finsupp.mem_support_iff.2 coeff_ne_zero_of_val_lem)
      rw [h] at this
      exact absurd this (not_le.2 hki)
    simp [core_arithmetic_eq_lem_15176]
  · simp

private lemma core_arithmetic_le_lem_1980 {p m N : ℕ} (I : CombinatoricsGraphNs4 fun _ : Fin N × Fin N => m + 1) (i : Fin N) :
    absDef_436 p I (i, i) ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩ +
      Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I := by
  set v₀ : ConvexMeasureNs106 (fun _ : Fin N × Fin N => m + 1) := ⟨((i, i), 0), Nat.succ_pos m⟩
  have hv₀ : ∑ v, (if v = v₀ then I v else 0) = I v₀ := by simp
  unfold absDef_436
  rw [sum_eq_lem_38, sum_eq_lem_38, ← hv₀, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with h he
  · subst he
    simp [v₀]
  · have hl : v.1.2 ≠ 0 := by
      intro h0
      exact he (Subtype.ext (Prod.ext h h0))
    have : p ^ v.1.2 ≤ v.1.2 * p ^ v.1.2 :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hl)
    simpa using Nat.mul_le_mul_left (I v) this
  · simp
  · simp

private lemma card_le_lem_438 (N j : ℕ) :
    (univ.filter fun r : Fin N => j ≤ r.val).card ≤ N - j := by
  calc (univ.filter fun r : Fin N => j ≤ r.val).card
      = ((univ.filter fun r : Fin N => j ≤ r.val).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ ≤ (Finset.Ico j N).card := by
        refine card_le_card fun x hx => ?_
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact Finset.mem_Ico.2 ⟨ha, a.isLt⟩
    _ = N - j := Nat.card_Ico _ _

private lemma core_arithmetic_le_of_sum_lem_50 {N j : ℕ} (t : Fin N → Fin N → ℕ) (P y' : ℕ)
    (ht : ∀ r k, k < r → t r k = 0) (artin_galois_le_lem_3434 : ∀ r, ∑ k, t r k ≤ P)
    (hcol : ∀ k, ∑ r, t r k ≤ P)
    (h_le_hyp_7034 : (N - j) * P ≤ ∑ r : Fin N with j ≤ r.val, ∑ k, t r k + y')
    (i : Fin N) (hi : j ≤ i.val) : P ≤ t i i + y' := by
  set S := univ.filter fun r : Fin N => j ≤ r.val with h_step_hyp_43226
  set AbsStruct68 := univ.filter fun r : Fin N => i < r with h_step_hyp_27022
  set CoreArithmeticNs3500 := S.filter fun r => r < i with h_step_hyp_37868
  have hiS : i ∈ S := by simp [S, hi]
  have h_step_hyp_20518 : i ∉ AbsStruct68 := by simp [AbsStruct68]
  have h_step_hyp_35432 : S.erase i = CoreArithmeticNs3500 ∪ AbsStruct68 := by
    ext r
    simp only [S, CoreArithmeticNs3500, AbsStruct68, mem_erase, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨coeff_ne_zero_of_val_lem, hr⟩
      rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr h
    · rintro (⟨hr, h⟩ | h)
      · exact ⟨ne_of_lt h, hr⟩
      · exact ⟨ne_of_gt h, le_trans hi (le_of_lt (Fin.lt_def.1 h))⟩
  have hdisj : Disjoint CoreArithmeticNs3500 AbsStruct68 := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [CoreArithmeticNs3500, AbsStruct68, mem_filter, mem_univ, true_and] at hr hr'
    exact absurd (lt_trans hr.2 hr') (lt_irrefl r)
  have h_sum_hyp_184 : ∑ k, t i k = t i i + ∑ k ∈ AbsStruct68, t i k := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    congr 1
    refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
    · simp only [AbsStruct68, mem_filter, mem_univ, true_and] at hk
      exact mem_erase.2 ⟨ne_of_gt hk, mem_univ k⟩
    · simp only [AbsStruct68, mem_filter, mem_univ, true_and, not_lt] at hk'
      exact ht i k (lt_of_le_of_ne hk' (ne_of_mem_erase hk))
  have h_sum_mem_hyp_78 : ∀ r ∈ AbsStruct68, ∑ k, t r k = ∑ k ∈ AbsStruct68, t r k := by
    intro r hr
    simp only [AbsStruct68, mem_filter, mem_univ, true_and] at hr
    refine (Finset.sum_subset (subset_univ _) fun k _ hk => ?_).symm
    simp only [AbsStruct68, mem_filter, mem_univ, true_and, not_lt] at hk
    exact ht r k (lt_of_le_of_lt hk hr)
  have hcols : ∑ k ∈ AbsStruct68, t i k + ∑ r ∈ AbsStruct68, ∑ k, t r k ≤ AbsStruct68.card * P := by
    rw [sum_congr rfl h_sum_mem_hyp_78]
    calc ∑ k ∈ AbsStruct68, t i k + ∑ r ∈ AbsStruct68, ∑ k ∈ AbsStruct68, t r k
        = ∑ r ∈ insert i AbsStruct68, ∑ k ∈ AbsStruct68, t r k := by rw [sum_insert h_step_hyp_20518]
      _ ≤ ∑ r, ∑ k ∈ AbsStruct68, t r k :=
          sum_le_sum_of_subset (subset_univ _)
      _ = ∑ k ∈ AbsStruct68, ∑ r, t r k := sum_comm
      _ ≤ ∑ _k ∈ AbsStruct68, P := sum_le_sum fun k _ => hcol k
      _ = AbsStruct68.card * P := by rw [sum_const, smul_eq_mul]
  have hlo : ∑ r ∈ CoreArithmeticNs3500, ∑ k, t r k ≤ CoreArithmeticNs3500.card * P := by
    calc ∑ r ∈ CoreArithmeticNs3500, ∑ k, t r k ≤ ∑ _r ∈ CoreArithmeticNs3500, P := sum_le_sum fun r _ => artin_galois_le_lem_3434 r
      _ = CoreArithmeticNs3500.card * P := by rw [sum_const, smul_eq_mul]
  have hsplit : ∑ r ∈ S, ∑ k, t r k =
      ∑ k, t i k + (∑ r ∈ CoreArithmeticNs3500, ∑ k, t r k + ∑ r ∈ AbsStruct68, ∑ k, t r k) := by
    rw [← add_sum_erase _ _ hiS, h_step_hyp_35432, sum_union hdisj]
  have hcard : CoreArithmeticNs3500.card + AbsStruct68.card + 1 ≤ N - j := by
    have h1 := card_le_lem_438 N j
    have h2 := card_erase_add_one hiS
    rw [h_step_hyp_35432, card_union_of_disjoint hdisj] at h2
    rw [← h_step_hyp_43226] at h1
    omega
  have hmul : (CoreArithmeticNs3500.card + AbsStruct68.card + 1) * P ≤ (N - j) * P := Nat.mul_le_mul_right P hcard
  rw [hsplit, h_sum_hyp_184] at h_le_hyp_7034
  nlinarith

theorem core_arithmetic_le_lem_1966 : IsPrimeSuppSumLePred := by
  intro p _ m N j T y I hsupp hW artin_galois_le_lem_3434 hcol h_le_hyp_7034 i hi
  have key : T * p ^ m ≤ absDef_436 p I (i, i) + y * p ^ m :=
    core_arithmetic_le_of_sum_lem_50 (fun r k => absDef_436 p I (r, k)) (T * p ^ m) (y * p ^ m)
    (fun r k h => core_arithmetic_eq_zero_of_supp_lem_2 I hsupp h) artin_galois_le_lem_3434 hcol (by rw [← mul_assoc]; exact h_le_hyp_7034) i hi
  have hd := core_arithmetic_le_lem_1980 (p := p) I i
  rw [Nat.sub_mul, Nat.sub_mul, one_mul, mul_assoc]
  omega

end Arithmetic2.FixedDegree
