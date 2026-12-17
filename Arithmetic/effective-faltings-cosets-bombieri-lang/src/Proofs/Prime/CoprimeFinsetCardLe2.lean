module
public import Proofs.Prime.PrimeCoprimeFinset2
public import Proofs.Prime.PrimeFinsetProdLe3
public import Proofs.Prime.PrimeCoprimeLogMem
public import Proofs.Finset.FinsetCardIUnionLe2
public import Proofs.Polynomial.PolyCoprimeFinsetLe
public import Proofs.Finset.FinsetCardProdLe3

@[expose] public section

noncomputable section

namespace AuxNs3019

open aux_sym_4157

private lemma aux_le_lem_309 : aux_sym_9553 1 ≤ 1 := by
  simp [aux_sym_9553]

private lemma aux_le_lem_9680 (x y : ℕ) : aux_sym_9553 (x * y) ≤ aux_sym_9553 x * aux_sym_9553 y := by
  have hpos : ∀ m : ℕ, 0 < aux_sym_9553 m := fun m =>
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h0 : aux_sym_9553 0 = 1 := by simp [aux_sym_9553]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [zero_mul, h0, one_mul]
    exact hpos y
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [mul_zero, h0, mul_one]
    exact hpos x
  have hu := Finset.prod_union_inter (s₁ := x.primeFactors) (s₂ := y.primeFactors) (f := fun p => p)
  have hi : 0 < ∏ p ∈ x.primeFactors ∩ y.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos
  unfold aux_sym_9553
  rw [Nat.primeFactors_mul hx.ne' hy.ne', ← hu]
  exact Nat.le_mul_of_pos_right _ hi

theorem aux_le_lem_2442 (hF : polyDef_176) : ∃ k₁ : ℕ, ∀ n d k y l : ℕ,
    coprimeDef_18 n d k y l → k₁ ≤ k → auxDef_2036 n d k * auxDef_2036 n d k < k ^ 3 := by
  obtain ⟨c, hc, hcb⟩ := coprime_finset_le_lem hF 600 30 (ε := 1 / 2) (by norm_num)
  obtain ⟨K, hK⟩ := finset_card_le_lem_65
  obtain ⟨B, hB⟩ := exists_nat_gt ((2 : ℝ) ^ 55 / c ^ 2)
  refine ⟨max K (max B 1), fun n d k y l h hk => ?_⟩
  have ⟨hn, hd, hnd, _, _⟩ := h
  have h_step_15953 : K ≤ k := le_of_max_le_left hk
  have h_step_23733 : B ≤ k := (le_max_left B 1).trans (le_of_max_le_right hk)
  have aux_sym_6640 : 1 ≤ k := (le_max_right B 1).trans (le_of_max_le_right hk)
  by_contra hlt
  rw [not_lt] at hlt
  set H := auxDef_2036 n d k with h_step_41540
  have h_step_39551 : ∀ i < k, n + i * d ≤ H := fun i hi => by
    simp only [h_step_41540, auxDef_2036]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) n
  have h_step_6777 : k ≤ H := by
    have : k - 1 ≤ (k - 1) * d := Nat.le_mul_of_pos_right _ hd
    simp only [h_step_41540, auxDef_2036]
    omega
  set a := k - k / 2 with ha
  have hak : a + k / 2 = k := by omega
  set r : ℕ → ℕ := fun i => prodDef_78 k (n + i * d) with hr
  have h_step_54435 : ∀ i, 0 < r i := fun i =>
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
  have aux_sym_8200 : ∏ i ∈ Finset.Ico a k, r i ≤ (k / 2) ^ (k / 2) * 4 ^ k := by
    have := finset_prod_le_of_coprime_lem_2 k a (k / 2) hnd
    rwa [hak] at this
  have hcard : (Finset.Ico a k).card = k / 2 := by
    rw [Nat.card_Ico]
    omega
  have h_step_52168 := hK k h_step_15953 (Finset.Ico a k) r hcard (fun i _ => h_step_54435 i) aux_sym_8200
  set G := (Finset.Ico a k).filter (fun i => r i ^ 5 ≤ k ^ 6) with hG
  obtain ⟨j, hj, h_step_16040⟩ := aux_lem_6461 (G := G) (a := a) (b := k) (W := 600) (N := 30)
    (by norm_num) (Finset.filter_subset _ _) (by
      have : (k - a) / 600 = k / 1200 := by
        rw [show k - a = k / 2 by omega, Nat.div_div_eq_div_mul]
      rw [this]
      simpa using h_step_52168)
  obtain ⟨T, h_step_50408, hTcard⟩ := Finset.exists_subset_card_eq h_step_16040
  have hT : ∀ i ∈ T, i < k ∧ r i ^ 5 ≤ k ^ 6 ∧ j ≤ i ∧ i < j + 600 := by
    intro i hi
    have := h_step_50408 hi
    simp only [hG, Finset.mem_filter, Finset.mem_Ico] at this
    exact ⟨this.1.1.2, this.1.2, this.2⟩
  set s := T.image (fun i => i - j) with hs
  have hinj : Set.InjOn (fun i => i - j) T := by
    intro x hx z hz hxz
    have := (hT x hx).2.2.1
    have := (hT z hz).2.2.1
    simp only at hxz
    omega
  have hscard : s.card = 30 := by
    rw [hs, Finset.card_image_of_injOn hinj, hTcard]
  have h_step_12165 : s ⊆ Finset.range 600 := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    have := hT i hi
    rw [Finset.mem_range]
    omega
  set a' := n + j * d with ha'
  have h_step_4592 : 0 < a' := by omega
  have hcop : a'.Coprime d := (Nat.coprime_add_mul_right_left n d j).2 hnd
  have aux_sym_8976 := hcb s h_step_12165 hscard a' d h_step_4592 hd hcop
  have h_step_24954 : ∏ t ∈ s, (a' + t * d) = ∏ i ∈ T, (n + i * d) := by
    rw [hs, Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := (hT i hi).2.2.1
    rw [ha', add_assoc, ← add_mul, Nat.add_sub_cancel' this]
  set R := aux_sym_9553 (∏ i ∈ T, (n + i * d)) with hR
  have h_step_3470 : ∀ i ∈ T, aux_sym_9553 (n + i * d) ^ 10 ≤ k ^ 6 * H ^ 5 := by
    intro i hi
    obtain ⟨hik, hri, -, -⟩ := hT i hi
    have hsq := le_of_prime_lem_40 (K := k) (m := n + i * d) (by omega)
      (fun p hp hkp hpd => of_prime_lem_83 h hp hkp hik hpd)
    calc aux_sym_9553 (n + i * d) ^ 10 = (aux_sym_9553 (n + i * d) ^ 2) ^ 5 := by ring
      _ ≤ (r i * H) ^ 5 := Nat.pow_le_pow_left (hsq.trans (Nat.mul_le_mul_left _ (h_step_39551 i hik))) 5
      _ = r i ^ 5 * H ^ 5 := by ring
      _ ≤ k ^ 6 * H ^ 5 := Nat.mul_le_mul_right _ hri
  have hP : (∏ i ∈ T, aux_sym_9553 (n + i * d)) ^ 10 ≤ (k ^ 6 * H ^ 5) ^ 30 := by
    rw [← Finset.prod_pow, ← hTcard, ← Finset.prod_const]
    exact Finset.prod_le_prod h_step_3470
  have hR1 : R ≤ ∏ i ∈ T, aux_sym_9553 (n + i * d) :=
    Finset.le_prod_of_submultiplicative aux_sym_9553 aux_le_lem_309 aux_le_lem_9680 T _
  have h_step_38598 : k ^ 180 ≤ H ^ 120 :=
    calc k ^ 180 = (k ^ 3) ^ 60 := by ring
      _ ≤ (H * H) ^ 60 := Nat.pow_le_pow_left hlt 60
      _ = H ^ 120 := by ring
  have aux_sym_10764 : R ^ 10 ≤ (H ^ 27) ^ 10 :=
    calc R ^ 10 ≤ (∏ i ∈ T, aux_sym_9553 (n + i * d)) ^ 10 := Nat.pow_le_pow_left hR1 10
      _ ≤ (k ^ 6 * H ^ 5) ^ 30 := hP
      _ = k ^ 180 * H ^ 150 := by ring
      _ ≤ H ^ 120 * H ^ 150 := Nat.mul_le_mul_right _ h_step_38598
      _ = (H ^ 27) ^ 10 := by ring
  have h_step_2868 : R ≤ H ^ 27 := le_of_pow_le_pow_left₀ (by norm_num) (Nat.zero_le _) aux_sym_10764
  have aux_sym_4200 : ((30 : ℕ) : ℝ) - 2 - 1 / 2 = (55 / 2 : ℝ) := by norm_num
  rw [aux_sym_4200, h_step_24954] at aux_sym_8976
  set M := max (a' : ℝ) (d : ℝ) with hM
  have aux_sym_7333 : (0 : ℝ) ≤ M := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hsq : (M ^ (55 / 2 : ℝ)) ^ 2 = M ^ 55 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_7333]
    norm_num
  have h_step_33797 : (R : ℝ) ≤ (H : ℝ) ^ 27 := by exact_mod_cast h_step_2868
  have h1 : c ^ 2 * M ^ 55 ≤ (H : ℝ) ^ 54 := by
    have hlhs : 0 ≤ c * M ^ (55 / 2 : ℝ) := mul_nonneg hc.le (Real.rpow_nonneg aux_sym_7333 _)
    have := pow_le_pow_left₀ hlhs (aux_sym_8976.trans h_step_33797) 2
    calc c ^ 2 * M ^ 55 = (c * M ^ (55 / 2 : ℝ)) ^ 2 := by rw [mul_pow, hsq]
      _ ≤ ((H : ℝ) ^ 27) ^ 2 := this
      _ = (H : ℝ) ^ 54 := by ring
  have h_step_30231 : H ≤ 2 * a' := by
    have := Nat.mul_le_mul_right d (show k - 1 ≤ 2 * j by omega)
    simp only [h_step_41540, auxDef_2036, ha']
    nlinarith
  have h_step_44234 : (H : ℝ) ≤ 2 * M := by
    have : (H : ℝ) ≤ 2 * (a' : ℝ) := by exact_mod_cast h_step_30231
    linarith [le_max_left (a' : ℝ) (d : ℝ)]
  have h2 : c ^ 2 * (H : ℝ) ^ 55 ≤ 2 ^ 55 * (H : ℝ) ^ 54 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg H) h_step_44234 55
    calc c ^ 2 * (H : ℝ) ^ 55 ≤ c ^ 2 * (2 * M) ^ 55 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 ^ 55 * (c ^ 2 * M ^ 55) := by ring
      _ ≤ 2 ^ 55 * (H : ℝ) ^ 54 := by gcongr
  have h_step_41758 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have h3 : c ^ 2 * (H : ℝ) ≤ 2 ^ 55 := by
    have hp : (0 : ℝ) < (H : ℝ) ^ 54 := by positivity
    have : (c ^ 2 * (H : ℝ)) * (H : ℝ) ^ 54 ≤ 2 ^ 55 * (H : ℝ) ^ 54 :=
      calc (c ^ 2 * (H : ℝ)) * (H : ℝ) ^ 54 = c ^ 2 * (H : ℝ) ^ 55 := by ring
        _ ≤ _ := h2
    exact le_of_mul_le_mul_right this hp
  have h_step_38876 : (B : ℝ) ≤ H := by exact_mod_cast h_step_23733.trans h_step_6777
  have aux_sym_514 : 0 < c ^ 2 := by positivity
  rw [div_lt_iff₀ aux_sym_514] at hB
  nlinarith

end AuxNs3019
