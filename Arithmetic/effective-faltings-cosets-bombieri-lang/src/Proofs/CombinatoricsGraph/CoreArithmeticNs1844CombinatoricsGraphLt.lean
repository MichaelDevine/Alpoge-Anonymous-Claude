module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844TendstoExistsPred10

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

open AbcStatement Corollaries

namespace CombinatoricsGraphNs1008

theorem combinatorics_graph_lt_lem_150 (m t : ℕ) (hm : 1 ≤ m)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) : t < m := by
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  refine h (p - m) (by omega) (by omega) ?_
  rw [Nat.add_sub_cancel' hmp.le]
  exact hp.squarefree

theorem combinatorics_graph_eq_lem_2326 {m t p i i' : ℕ} (ht : 100 ≤ t) (hp : t < 10 * p) (hi1 : 1 ≤ i)
    (hi : i ≤ t) (h_le_hyp_11778 : 1 ≤ i') (hi' : i' ≤ t) (h : p ^ 2 ∣ m + i) (h' : p ^ 2 ∣ m + i') :
    i = i' := by
  wlog hlt : i < i' generalizing i i'
  · rcases lt_or_eq_of_le (not_lt.mp hlt) with h1 | h1
    · exact (this h_le_hyp_11778 hi' hi1 hi h' h h1).symm
    · exact h1.symm
  have hd : p ^ 2 ∣ i' - i := by
    have := Nat.dvd_sub h' h
    rwa [Nat.add_sub_add_left] at this
  have hle : p ^ 2 ≤ i' - i := Nat.le_of_dvd (by omega) hd
  generalize hP : p ^ 2 = P at hle
  have h_step_hyp_29500 : P < t := by omega
  have hsq : t * t < 10 * p * (10 * p) := Nat.mul_lt_mul'' hp hp
  have : 100 * t ≤ t * t := Nat.mul_le_mul_right t ht
  rw [← hP] at h_step_hyp_29500
  nlinarith

theorem combinatorics_graph_le_of_sqrt_lem (J q M R : ℕ) (c x : ℝ) (hc : 0 < c) (hx : 0 < x) (h_step_hyp_16228 : q * R ≤ M)
    (hR : c * x ^ ((J : ℝ) - 1 - 1 / 2) ≤ R) (hM : (M : ℝ) ≤ (4 * x) ^ J)
    (hC : (4 : ℝ) ^ J / c ≤ Real.sqrt x) : (q : ℝ) ≤ x ^ 2 := by
  have hy : 0 < x ^ ((J : ℝ) - 1 - 1 / 2) := Real.rpow_pos_of_pos hx _
  have e1 : x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
      Real.rpow_one]
  have hxJ : x ^ J = x ^ ((J : ℝ) - 1 - 1 / 2) * (x * Real.sqrt x) := by
    rw [e1, ← Real.rpow_add hx, ← Real.rpow_natCast]
    congr 1
    ring
  have h_le_hyp_4422 : (q : ℝ) * R ≤ M := by exact_mod_cast h_step_hyp_16228
  have h1 : (q : ℝ) * c * x ^ ((J : ℝ) - 1 - 1 / 2) ≤
      4 ^ J * (x * Real.sqrt x) * x ^ ((J : ℝ) - 1 - 1 / 2) :=
    calc (q : ℝ) * c * x ^ ((J : ℝ) - 1 - 1 / 2) = q * (c * x ^ ((J : ℝ) - 1 - 1 / 2)) := by ring
      _ ≤ q * R := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
      _ ≤ M := h_le_hyp_4422
      _ ≤ (4 * x) ^ J := hM
      _ = 4 ^ J * (x * Real.sqrt x) * x ^ ((J : ℝ) - 1 - 1 / 2) := by rw [mul_pow, hxJ]; ring
  have h2 : (q : ℝ) * c ≤ 4 ^ J * (x * Real.sqrt x) := le_of_mul_le_mul_right h1 hy
  have h3 : (4 : ℝ) ^ J ≤ c * Real.sqrt x := by
    rw [div_le_iff₀ hc] at hC
    linarith
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have h4 : (q : ℝ) * c ≤ x ^ 2 * c :=
    calc (q : ℝ) * c ≤ 4 ^ J * (x * Real.sqrt x) := h2
      _ ≤ c * Real.sqrt x * (x * Real.sqrt x) :=
        mul_le_mul_of_nonneg_right h3 (mul_nonneg hx.le (Real.sqrt_nonneg x))
      _ = x * (Real.sqrt x * Real.sqrt x) * c := by ring
      _ = x ^ 2 * c := by rw [hs]; ring
  exact le_of_mul_le_mul_right h4 hc

end CombinatoricsGraphNs1008

open CombinatoricsGraphNs1008 in
theorem combinatorics_graph_eq_lem_862 : CombinatoricsGraphNs1008 := by
  intro h_step_hyp_52782 h_ideal_hyp_96 h_step_hyp_6282 h_eq_hyp_8100 h_step_hyp_12804 k hk
  set J := 60 * k with h_log_height_sum_hyp_2
  have hJ1 : 1 ≤ J := by omega
  have h_le_hyp_8764 : (J : ℝ) = 60 * k := by rw [h_log_height_sum_hyp_2]; push_cast; ring
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨c, hc, h_step_hyp_7846⟩ := h_step_hyp_6282 J hJ1 (1 / 2) (by norm_num)
  refine ⟨⌈((4 : ℝ) ^ J / c) ^ 2⌉₊ + 1, J ^ 2 + 100, ?_⟩
  intro x t m hx ht hxm matrix_linear_eq_zero_lem_508 h_step_hyp_57742
  have hx1 : 1 ≤ x := by omega
  have h_le_hyp_11280 : 100 ≤ t := le_trans (Nat.le_add_left 100 (J ^ 2)) ht
  have htm : t < m := combinatorics_graph_lt_lem_150 m t (by omega) h_step_hyp_57742
  classical
  set S : Finset ℕ := (Finset.Icc 1 t).filter
    (fun i => ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i) with hS
  have h_card_le_hyp_104 : (t : ℝ) ≤ 7 * S.card := by
    have h := h_step_hyp_52782 m t (by omega) h_step_hyp_57742
    have h_closed_hyp_32 : {i : ℕ | 1 ≤ i ∧ i ≤ t ∧ ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i} = ↑S := by
      ext i
      simp [hS, and_assoc]
    rwa [h_closed_hyp_32, Set.ncard_coe_finset] at h
  have h_mem_hyp_2668 : ∀ i ∈ S, 1 ≤ i ∧ i ≤ t := fun i hi => Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
  have h_le_hyp_5114 : ∀ i ∈ S, ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i :=
    fun i hi => (Finset.mem_filter.mp hi).2
  choose! P hPp h_step_hyp_29500 h_eq_hyp_4996 using h_le_hyp_5114
  have h_inj_hyp_2 : Set.InjOn P ↑S := by
    intro i hi i' hi' he
    have norm_le_lem_352 := h_mem_hyp_2668 i hi
    have h_eq_hyp_4224 := h_mem_hyp_2668 i' hi'
    exact combinatorics_graph_eq_lem_2326 h_le_hyp_11280 (h_step_hyp_29500 i hi) norm_le_lem_352.1 norm_le_lem_352.2 h_eq_hyp_4224.1 h_eq_hyp_4224.2 (h_eq_hyp_4996 i hi) (he ▸ h_eq_hyp_4996 i' hi')
  obtain ⟨b, h_step_hyp_53618, h_step_hyp_62986⟩ := h_eq_hyp_8100 J t S hJ1 (le_trans (Nat.le_add_right _ _) ht) h_mem_hyp_2668 h_card_le_hyp_104
  set B := S.filter (fun i => b < i ∧ i ≤ b + J)
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have h_card_le_hyp_118 : 4 * k ≤ B.card := by
    have h : ((4 * k : ℕ) : ℝ) ≤ B.card := by
      rw [h_le_hyp_8764] at h_step_hyp_62986
      push_cast
      linarith
    exact_mod_cast h
  set s := B.image P with hs
  have h_inj_hyp_308 : Set.InjOn P ↑B := Set.InjOn.mono (Finset.coe_subset.mpr hBS) h_inj_hyp_2
  have hscard : s.card = B.card := Finset.card_image_of_injOn h_inj_hyp_308
  have h_prime_mem_hyp_10 : ∀ p ∈ s, p.Prime := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact hPp i (hBS hi)
  set M := ∏ j ∈ Finset.Ioc (m + b) (m + b + J), j
  have h_lt_hyp_2154 : 0 < M := Finset.prod_pos fun j hj => by
    have := (Finset.mem_Ioc.mp hj).1
    omega
  have h_step_hyp_8052 : Squarefree (∏ p ∈ s, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp p' hp' coeff_ne_zero_of_val_lem => ?_)
      (fun p hp => (h_prime_mem_hyp_10 p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (h_prime_mem_hyp_10 p hp) (h_prime_mem_hyp_10 p' hp')).mpr coeff_ne_zero_of_val_lem)
  have hqdvd : (∏ p ∈ s, p) ^ 2 ∣ M := by
    rw [← Finset.prod_pow, hs, Finset.prod_image h_inj_hyp_308]
    calc ∏ i ∈ B, P i ^ 2 ∣ ∏ i ∈ B, (m + i) :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => h_eq_hyp_4996 i (hBS hi))
      _ = ∏ j ∈ B.image (fun i => m + i), j :=
          by rw [Finset.prod_image (fun i _ i' _ h => Nat.add_left_cancel h)]
      _ ∣ M := by
          refine Finset.prod_dvd_prod_of_subset _ _ _ (fun j hj => ?_)
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          have := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_Ioc]
          omega
  have h_integral_hyp_2 := h_step_hyp_7846 (m + b) (by omega)
  have h_step_hyp_16228 := h_ideal_hyp_96 M _ h_lt_hyp_2154 h_step_hyp_8052 hqdvd
  have h_step_hyp_39898 : (M : ℝ) ≤ (4 * x) ^ J := by
    have h : M ≤ (4 * x) ^ J :=
      calc M ≤ (m + b + J) ^ J := by
            have h := Finset.prod_le_pow_card (Finset.Ioc (m + b) (m + b + J)) (fun j => j) (m + b + J)
              (fun j hj => (Finset.mem_Ioc.mp hj).2)
            simpa using h
        _ ≤ (4 * x) ^ J := Nat.pow_le_pow_left (by omega) J
    exact_mod_cast h
  have matrix_linear_eq_lem_5150 : (0 : ℝ) ≤ (J : ℝ) - 1 - 1 / 2 := by rw [h_le_hyp_8764]; linarith
  have h_step_hyp_16150 : (x : ℝ) ≤ ((m + b : ℕ) : ℝ) := by exact_mod_cast (by omega : x ≤ m + b)
  have h_step_hyp_45330 : c * (x : ℝ) ^ ((J : ℝ) - 1 - 1 / 2) ≤ naturalRadical M :=
    le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h_step_hyp_16150 matrix_linear_eq_lem_5150) hc.le) h_integral_hyp_2
  have h_eq_hyp_6460 : (4 : ℝ) ^ J / c ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h1 := Nat.le_ceil (((4 : ℝ) ^ J / c) ^ 2)
    have h2 : ((⌈((4 : ℝ) ^ J / c) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast hx
    push_cast at h2
    linarith
  have hq : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 :=
    combinatorics_graph_le_of_sqrt_lem J _ M (naturalRadical M) c x hc (by positivity) h_step_hyp_16228 h_step_hyp_45330 h_step_hyp_39898 h_eq_hyp_6460
  have hq' : ∏ p ∈ s, p ≤ x ^ 2 := by exact_mod_cast hq
  obtain ⟨u, hus, hucard, h_lt_hyp_562⟩ :=
    h_step_hyp_12804 s k (hscard ▸ h_card_le_hyp_118) (fun p hp => (h_prime_mem_hyp_10 p hp).one_lt.le)
  have hu2 : (∏ p ∈ u, p) ^ 2 ≤ x := by
    have h : ((∏ p ∈ u, p) ^ 2) ^ 2 ≤ x ^ 2 := by
      rw [← pow_mul]
      exact le_trans h_lt_hyp_562 hq'
    exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h
  set e := u.orderEmbOfFin hucard
  have hex : ∀ j : Fin k, ∃ i ∈ B, P i = e j :=
    fun j => Finset.mem_image.mp (hus (u.orderEmbOfFin_mem hucard j))
  choose I hIB hIP using hex
  refine ⟨m + b + 1, fun j => I j - b - 1, ⇑e, by omega, by omega, ?_, ?_, e.injective,
    ?_, ?_, ?_⟩
  · intro j
    have := (Finset.mem_filter.mp (hIB j)).2
    show I j - b - 1 < J
    omega
  · intro j
    rw [← hIP j]
    exact hPp _ (hBS (hIB j))
  · intro j
    rw [← hIP j]
    exact h_step_hyp_29500 _ (hBS (hIB j))
  · calc ∏ j, e j ^ 2 = ∏ p ∈ u, p ^ 2 := by
          conv_rhs => rw [← u.image_orderEmbOfFin_univ hucard]
          rw [Finset.prod_image (fun a _ a' _ h => e.injective h)]
      _ = (∏ p ∈ u, p) ^ 2 := Finset.prod_pow _ _ _
      _ ≤ x := hu2
  · intro j
    have := (Finset.mem_filter.mp (hIB j)).2
    have h : m + b + 1 + (I j - b - 1) = m + I j := by omega
    dsimp only
    rw [h, ← hIP j]
    exact h_eq_hyp_4996 _ (hBS (hIB j))

end Arithmetic2.CoreArithmeticNs1844
