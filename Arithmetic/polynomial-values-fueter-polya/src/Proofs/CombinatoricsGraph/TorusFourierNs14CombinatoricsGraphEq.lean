module
public import Proofs.TorusFourier.TorusFourierNs14CubicVinogradovTorus

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.TorusFourierNs14

namespace CombinatoricsGraphNs582

def IsCombinatoricsGraphEqZeroPred (L : ℕ) (n : ℤ) : ℕ :=
  if n = 0 then 0 else if 0 < n then Nat.log 2 n.natAbs + 1 else Nat.log 2 n.natAbs + L + 2

def IsCombinatoricsGraphExistsPred10 (N : ℕ) (Q : Finset ℤ) : Prop :=
  Q ⊆ {0} ∨ ∃ j : ℕ, 2 ^ j ≤ N ∧ Q ⊆ Finset.Icc ((2 ^ j : ℕ) : ℤ) (2 * ((2 ^ j : ℕ) : ℤ))

theorem combinatorics_graph_le_lem_684 {n : ℤ} (hn : n ≠ 0) :
    2 ^ Nat.log 2 n.natAbs ≤ n.natAbs ∧ n.natAbs < 2 * 2 ^ Nat.log 2 n.natAbs := by
  have h0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
  refine ⟨Nat.pow_log_le_self 2 h0, ?_⟩
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n.natAbs
  rw [pow_succ] at this
  omega

theorem combinatorics_graph_lt_lem_686 {N : ℕ} {n : ℤ} (hn : n ∈ Finset.Icc (-(N : ℤ)) N) :
    IsCombinatoricsGraphEqZeroPred (Nat.log 2 N) n < 2 * Nat.log 2 N + 3 := by
  rw [Finset.mem_Icc] at hn
  have hle : Nat.log 2 n.natAbs ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
  unfold IsCombinatoricsGraphEqZeroPred
  split_ifs <;> omega

theorem combinatorics_graph_eq_lem_5566 {N : ℕ} {Q : Finset ℤ} {k : ℕ} (hQ : Q ⊆ Finset.Icc (-(N : ℤ)) N)
    (hk : ∀ n ∈ Q, IsCombinatoricsGraphEqZeroPred (Nat.log 2 N) n = k) :
    IsCombinatoricsGraphExistsPred10 N Q ∨ IsCombinatoricsGraphExistsPred10 N (Q.image fun n => -n) := by
  rcases Q.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl (Or.inl (by simp [h]))
  have diff_on_diff_exists_lem_8 : ∀ n ∈ Q, Nat.log 2 n.natAbs ≤ Nat.log 2 N := fun n hn =>
    Nat.log_mono_right (by have := Finset.mem_Icc.1 (hQ hn); omega)
  have h_step_hyp_16150 := Finset.mem_Icc.1 (hQ hx)
  by_cases hx0 : x = 0
  · refine Or.inl (Or.inl fun n hn => Finset.mem_singleton.2 ?_)
    have h1 := hk n hn
    have h2 := hk x hx
    unfold IsCombinatoricsGraphEqZeroPred at h1 h2
    split_ifs at h1 h2 <;> omega
  have hxb := combinatorics_graph_le_lem_684 hx0
  have h_le_hyp_8252 : 2 ^ Nat.log 2 x.natAbs ≤ N := by omega
  have hl := diff_on_diff_exists_lem_8 x hx
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · refine Or.inr (Or.inr ⟨Nat.log 2 x.natAbs, h_le_hyp_8252, fun m hm => ?_⟩)
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    have h1 := hk n hn
    have h2 := hk x hx
    have hl' := diff_on_diff_exists_lem_8 n hn
    have core_arithmetic_le_lem_1142 : n < 0 ∧ Nat.log 2 n.natAbs = Nat.log 2 x.natAbs := by
      unfold IsCombinatoricsGraphEqZeroPred at h1 h2
      split_ifs at h1 h2 <;> omega
    have hnb := combinatorics_graph_le_lem_684 (by omega : n ≠ 0)
    rw [core_arithmetic_le_lem_1142.2] at hnb
    rw [Finset.mem_Icc]
    omega
  · refine Or.inl (Or.inr ⟨Nat.log 2 x.natAbs, h_le_hyp_8252, fun n hn => ?_⟩)
    have h1 := hk n hn
    have h2 := hk x hx
    have hl' := diff_on_diff_exists_lem_8 n hn
    have core_arithmetic_le_lem_1142 : 0 < n ∧ Nat.log 2 n.natAbs = Nat.log 2 x.natAbs := by
      unfold IsCombinatoricsGraphEqZeroPred at h1 h2
      split_ifs at h1 h2 <;> omega
    have hnb := combinatorics_graph_le_lem_684 (by omega : n ≠ 0)
    rw [core_arithmetic_le_lem_1142.2] at hnb
    rw [Finset.mem_Icc]
    omega

theorem combinatorics_graph_le_lem_2364 {C : ℝ → ℝ} (hC : IsTorusFourierLePred C) {ε : ℝ} (hε : 0 < ε) : 1 ≤ C ε := by
  have h := hC ε hε 1 le_rfl 4 4
  norm_num at h
  have hpos : 1 ≤ cardSumDef_4 (Finset.Icc (1 : ℤ) 2) 4 4 := by
    unfold cardSumDef_4
    exact Finset.card_pos.2 ⟨fun _ => 1, by simp [Fin.sum_univ_four]⟩
  exact le_trans (by exact_mod_cast hpos) h

theorem combinatorics_graph_le_lem_2986 {C : ℝ → ℝ} (hC : IsTorusFourierLePred C) (hM : IsTorusFourierLePred2) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : 1 ≤ N) {Q : Finset ℤ} (hQ : IsCombinatoricsGraphExistsPred10 N Q) (s c : ℤ) :
    (cardSumDef_4 Q s c : ℝ) ≤ max (C ε) 0 * (N : ℝ) ^ ε := by
  rcases hQ with h | ⟨j, hj, h⟩
  · have h1 : cardSumDef_4 Q s c ≤ 1 := by
      refine (hM _ _ s c h).trans ?_
      unfold cardSumDef_4
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hN1 : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hN) hε.le
    calc (cardSumDef_4 Q s c : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ max (C ε) 0 * (N : ℝ) ^ ε :=
        one_le_mul_of_one_le_of_one_le ((combinatorics_graph_le_lem_2364 hC hε).trans (le_max_left _ _)) hN1
  · calc (cardSumDef_4 Q s c : ℝ) ≤ cardSumDef_4 (Finset.Icc ((2 ^ j : ℕ) : ℤ) (2 * ((2 ^ j : ℕ) : ℤ))) s c := by
          exact_mod_cast hM _ _ s c h
      _ ≤ C ε * ((2 ^ j : ℕ) : ℝ) ^ ε := hC ε hε _ Nat.one_le_two_pow s c
      _ ≤ max (C ε) 0 * ((2 ^ j : ℕ) : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ max (C ε) 0 * (N : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj) hε.le)
          (le_max_right _ _)

theorem norm_integral_le_lem_6 {Q : Finset ℤ} {R : ℝ} (hE : TorusFourierNs20) (hR : TorusFourierNs)
    (h : (∀ s c, (cardSumDef_4 Q s c : ℝ) ≤ R) ∨ ∀ s c, (cardSumDef_4 (Q.image fun n => -n) s c : ℝ) ≤ R)
    (a : ℤ → ℂ) : ∫ t, ‖cubicVinogradovTorusSum Q a t‖ ^ 8 ≤ R * normSumDef_12 Q a ^ 4 := by
  rcases h with h | h
  · exact hE Q a R h
  have hQ : (Q.image fun n : ℤ => -n).image (fun n => -n) = Q := by
    rw [Finset.image_image]
    simp
  have h_sum_hyp_258 : normSumDef_12 (Q.image fun n : ℤ => -n) (fun n => a (-n)) = normSumDef_12 Q a := by
    unfold normSumDef_12
    rw [Finset.sum_image fun x _ y _ hxy => neg_inj.1 hxy]
    simp
  calc ∫ t, ‖cubicVinogradovTorusSum Q a t‖ ^ 8
      = ∫ t, ‖cubicVinogradovTorusSum ((Q.image fun n : ℤ => -n).image fun n => -n) a t‖ ^ 8 := by rw [hQ]
    _ = ∫ t, ‖cubicVinogradovTorusSum (Q.image fun n : ℤ => -n) (fun n => a (-n)) t‖ ^ 8 := hR _ a
    _ ≤ R * normSumDef_12 (Q.image fun n : ℤ => -n) (fun n => a (-n)) ^ 4 := hE _ _ R h
    _ = R * normSumDef_12 Q a ^ 4 := by rw [h_sum_hyp_258]

theorem sum_le_lem_334 {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 4 ≤ (∑ i ∈ s, f i) ^ 4 := by
  calc ∑ i ∈ s, f i ^ 4 ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) ^ 3 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := Finset.single_le_sum hf hi
        have h2 := hf i hi
        calc f i ^ 4 = f i * f i ^ 3 := by ring
          _ ≤ f i * (∑ j ∈ s, f j) ^ 3 := by gcongr
    _ = (∑ i ∈ s, f i) ^ 4 := by rw [← Finset.sum_mul]; ring

end CombinatoricsGraphNs582

open CombinatoricsGraphNs582 in
theorem combinatorics_graph_prop_lem_798 (hE : TorusFourierNs20) (hS : FinrankCardStruct2) (hR : TorusFourierNs) (hM : IsTorusFourierLePred2)
    (hL : CoreArithmeticNs986) : CombinatoricsGraphNs582 := by
  intro C hC ε hε N hN a
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨R, h_eq_hyp_7114⟩ : ∃ R, R = max (C (ε / 2)) 0 * (N : ℝ) ^ (ε / 2) := ⟨_, rfl⟩
  have h_step_hyp_14068 : 0 ≤ R := h_eq_hyp_7114 ▸ mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let P : Fin (2 * Nat.log 2 N + 3) → Finset ℤ := fun k =>
    (Finset.Icc (-(N : ℤ)) N).filter fun n => IsCombinatoricsGraphEqZeroPred (Nat.log 2 N) n = k
  have hsplit := hS (2 * Nat.log 2 N + 3) (Finset.Icc (-(N : ℤ)) N) P a
    (fun j k hjk => Finset.disjoint_filter.2 fun n _ h1 h2 => hjk (Fin.ext (h1.symm.trans h2)))
    (fun k => Finset.filter_subset _ _)
    (fun n hn => ⟨⟨IsCombinatoricsGraphEqZeroPred (Nat.log 2 N) n, combinatorics_graph_lt_lem_686 hn⟩, Finset.mem_filter.2 ⟨hn, rfl⟩⟩)
  have h_step_hyp_9594 : ∀ k, ∫ t, ‖cubicVinogradovTorusSum (P k) a t‖ ^ 8 ≤ R * normSumDef_12 (P k) a ^ 4 := by
    intro k
    refine norm_integral_le_lem_6 hE hR ?_ a
    rw [h_eq_hyp_7114]
    rcases combinatorics_graph_eq_lem_5566 (Q := P k) (k := k) (Finset.filter_subset _ _)
      (fun n hn => (Finset.mem_filter.1 hn).2) with h | h
    · exact Or.inl (combinatorics_graph_le_lem_2986 hC hM hε2 hN h)
    · exact Or.inr (combinatorics_graph_le_lem_2986 hC hM hε2 hN h)
  have h_sum_hyp_258 : ∑ k, normSumDef_12 (P k) a = normSumDef_12 (Finset.Icc (-(N : ℤ)) N) a :=
    (Fin.sum_univ_eq_sum_range (fun k => ∑ n ∈ (Finset.Icc (-(N : ℤ)) N).filter
      (fun n => IsCombinatoricsGraphEqZeroPred (Nat.log 2 N) n = k), ‖a n‖ ^ 2) _).trans
      (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_range.2 (combinatorics_graph_lt_lem_686 hn)) _)
  have h_eq_hyp_914 : ∑ k, normSumDef_12 (P k) a ^ 4 ≤ normSumDef_12 (Finset.Icc (-(N : ℤ)) N) a ^ 4 := by
    rw [← h_sum_hyp_258]
    exact sum_le_lem_334 _ _ fun k _ => Finset.sum_nonneg fun n _ => by positivity
  have diff_on_diff_exists_lem_8 := hL (ε / 2) hε2 N hN
  have hconst : 14 / (ε / 2 * Real.log 2) = 28 / (ε * Real.log 2) := by
    rw [div_mul_eq_mul_div, div_div_eq_mul_div]
    ring
  rw [hconst] at diff_on_diff_exists_lem_8
  have hNe : (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add (by exact_mod_cast hN : (0 : ℝ) < N), add_halves]
  calc ∫ t, ‖cubicVinogradovTorusSum (Finset.Icc (-(N : ℤ)) N) a t‖ ^ 8
      ≤ ((2 * Nat.log 2 N + 3 : ℕ) : ℝ) ^ 7 * ∑ k, ∫ t, ‖cubicVinogradovTorusSum (P k) a t‖ ^ 8 := hsplit
    _ ≤ ((2 * Nat.log 2 N + 3 : ℕ) : ℝ) ^ 7 * ∑ k, R * normSumDef_12 (P k) a ^ 4 := by
        gcongr with k
        exact h_step_hyp_9594 k
    _ = ((2 * Nat.log 2 N + 3 : ℕ) : ℝ) ^ 7 * (R * ∑ k, normSumDef_12 (P k) a ^ 4) := by
        simp only [Finset.mul_sum]
    _ ≤ ((2 * Nat.log 2 N + 3 : ℕ) : ℝ) ^ 7 * (R * normSumDef_12 (Finset.Icc (-(N : ℤ)) N) a ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_eq_hyp_914 h_step_hyp_14068) (by positivity)
    _ ≤ (28 / (ε * Real.log 2) + 3) ^ 7 * (N : ℝ) ^ (ε / 2) * (R * normSumDef_12 (Finset.Icc (-(N : ℤ)) N) a ^ 4) :=
        mul_le_mul_of_nonneg_right diff_on_diff_exists_lem_8 (mul_nonneg h_step_hyp_14068 (by positivity))
    _ = (28 / (ε * Real.log 2) + 3) ^ 7 * max (C (ε / 2)) 0 * (N : ℝ) ^ ε *
          normSumDef_12 (Finset.Icc (-(N : ℤ)) N) a ^ 4 := by
        rw [hNe, h_eq_hyp_7114]
        ring

end Arithmetic2.TorusFourierNs28.TorusFourierNs14
