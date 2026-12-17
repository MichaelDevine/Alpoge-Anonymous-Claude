module
public import Proofs.Polynomial.PolyCoprimeFinsetLe2
public import Proofs.Polynomial.PolyFinsetCardLe9
public import Proofs.Prime.CoprimeFinsetCardLe2
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Polynomial

def auxDef_3512 (c : ℕ) : ℕ := max (2 ^ 100) (2 ^ 55 * c ^ 2 + 1)

theorem aux_mono_lem_100 : Monotone auxDef_3512 := fun _ _ hab =>
  max_le_max le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab 2)) 1)

theorem computable_lem_768 : Primrec auxDef_3512 :=
  (Primrec.nat_max.comp (Primrec.const (2 ^ 100))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const (2 ^ 55)) (Primrec.nat_mul.comp Primrec.id Primrec.id))
      (Primrec.const 1))).of_eq fun c => by simp [auxDef_3512, sq]

private lemma aux_le_lem_3392 : aux_sym_9553 1 ≤ 1 := by
  simp [aux_sym_9553]

private lemma aux_le_lem_1294 (x y : ℕ) : aux_sym_9553 (x * y) ≤ aux_sym_9553 x * aux_sym_9553 y := by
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

theorem aux_lt_lem_816 {K : ℕ → ℕ → ℕ → ℕ} (hK : polyCoeffDef_20 K) {n d k y l : ℕ}
    (h : coprimeDef_18 n d k y l) (hk : auxDef_3512 (K 30 (600 ^ 30) 1) ≤ k) :
    auxDef_2036 n d k * auxDef_2036 n d k < k ^ 3 := by
  set C := K 30 (600 ^ 30) 1 with hC
  have ⟨hn, hd, hnd, _, _⟩ := h
  have h_step_15953 : 2 ^ 100 ≤ k := le_of_max_le_left hk
  have h_step_23733 : 2 ^ 55 * C ^ 2 + 1 ≤ k := le_of_max_le_right hk
  have aux_sym_6640 : 1 ≤ k := le_trans (Nat.one_le_two_pow) h_step_15953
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
  have h_step_52168 := card_le_of_finset_prod_lem h_step_15953 (Finset.Ico a k) r hcard (fun i _ => h_step_54435 i) aux_sym_8200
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
  have aux_sym_8976 := card_prod_le_of_coprime_lem hK 600 1 h_step_12165 h_step_4592 hcop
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
    Finset.le_prod_of_submultiplicative aux_sym_9553 aux_le_lem_3392 aux_le_lem_1294 T _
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
  have aux_sym_4200 : ((30 : ℕ) : ℝ) - 2 - 1 / (((1 : ℕ) : ℝ) + 1) = (55 / 2 : ℝ) := by norm_num
  rw [hscard, aux_sym_4200, h_step_24954, ← hC] at aux_sym_8976
  set M := max (a' : ℝ) (d : ℝ) with hM
  have aux_sym_7333 : (0 : ℝ) ≤ M := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hsq : (M ^ (55 / 2 : ℝ)) ^ 2 = M ^ 55 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_7333]
    norm_num
  have h_step_33797 : (R : ℝ) ≤ (H : ℝ) ^ 27 := by exact_mod_cast h_step_2868
  have h1 : M ^ 55 ≤ (C : ℝ) ^ 2 * (H : ℝ) ^ 54 := by
    have hlhs : 0 ≤ M ^ (55 / 2 : ℝ) := Real.rpow_nonneg aux_sym_7333 _
    have := pow_le_pow_left₀ hlhs (aux_sym_8976.trans (mul_le_mul_of_nonneg_left h_step_33797 (Nat.cast_nonneg _))) 2
    calc M ^ 55 = (M ^ (55 / 2 : ℝ)) ^ 2 := hsq.symm
      _ ≤ ((C : ℝ) * (H : ℝ) ^ 27) ^ 2 := this
      _ = (C : ℝ) ^ 2 * (H : ℝ) ^ 54 := by ring
  have h_step_30231 : H ≤ 2 * a' := by
    have := Nat.mul_le_mul_right d (show k - 1 ≤ 2 * j by omega)
    simp only [h_step_41540, auxDef_2036, ha']
    nlinarith
  have h_step_44234 : (H : ℝ) ≤ 2 * M := by
    have : (H : ℝ) ≤ 2 * (a' : ℝ) := by exact_mod_cast h_step_30231
    linarith [le_max_left (a' : ℝ) (d : ℝ)]
  have h2 : (H : ℝ) ^ 55 ≤ (2 ^ 55 * (C : ℝ) ^ 2) * (H : ℝ) ^ 54 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg H) h_step_44234 55
    calc (H : ℝ) ^ 55 ≤ (2 * M) ^ 55 := this
      _ = 2 ^ 55 * M ^ 55 := by ring
      _ ≤ 2 ^ 55 * ((C : ℝ) ^ 2 * (H : ℝ) ^ 54) := by gcongr
      _ = (2 ^ 55 * (C : ℝ) ^ 2) * (H : ℝ) ^ 54 := by ring
  have h_step_41758 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have h3 : (H : ℝ) ≤ 2 ^ 55 * (C : ℝ) ^ 2 := by
    have hp : (0 : ℝ) < (H : ℝ) ^ 54 := by positivity
    have : (H : ℝ) * (H : ℝ) ^ 54 ≤ (2 ^ 55 * (C : ℝ) ^ 2) * (H : ℝ) ^ 54 :=
      calc (H : ℝ) * (H : ℝ) ^ 54 = (H : ℝ) ^ 55 := by ring
        _ ≤ _ := h2
    exact le_of_mul_le_mul_right this hp
  have h4 : H ≤ 2 ^ 55 * C ^ 2 := by exact_mod_cast h3
  omega

end AuxNs3019
