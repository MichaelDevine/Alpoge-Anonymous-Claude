module
public import Proofs.Topology.PrimeTendstoNhds3

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157 AuxNs3019

namespace AuxNs6389

theorem aux_lt_lem_243 (m t : ℕ) (hm : 1 ≤ m)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) : t < m := by
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  refine h (p - m) (by omega) (by omega) ?_
  rw [Nat.add_sub_cancel' hmp.le]
  exact hp.squarefree

theorem aux_eq_lem_6345 {m t p i i' : ℕ} (ht : 100 ≤ t) (hp : t < 10 * p) (hi1 : 1 ≤ i)
    (hi : i ≤ t) (h_step_42304 : 1 ≤ i') (hi' : i' ≤ t) (h : p ^ 2 ∣ m + i) (h' : p ^ 2 ∣ m + i') :
    i = i' := by
  wlog hlt : i < i' generalizing i i'
  · rcases lt_or_eq_of_le (not_lt.mp hlt) with h1 | h1
    · exact (this h_step_42304 hi' hi1 hi h' h h1).symm
    · exact h1.symm
  have hd : p ^ 2 ∣ i' - i := by
    have := Nat.dvd_sub h' h
    rwa [Nat.add_sub_add_left] at this
  have hle : p ^ 2 ≤ i' - i := Nat.le_of_dvd (by omega) hd
  generalize hP : p ^ 2 = P at hle
  have h_step_26073 : P < t := by omega
  have hsq : t * t < 10 * p * (10 * p) := Nat.mul_lt_mul'' hp hp
  have : 100 * t ≤ t * t := Nat.mul_le_mul_right t ht
  rw [← hP] at h_step_26073
  nlinarith

theorem le_of_sqrt_lem_2 (J q M R : ℕ) (c x : ℝ) (hc : 0 < c) (hx : 0 < x) (h_step_14299 : q * R ≤ M)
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
  have h_step_16166 : (q : ℝ) * R ≤ M := by exact_mod_cast h_step_14299
  have h1 : (q : ℝ) * c * x ^ ((J : ℝ) - 1 - 1 / 2) ≤
      4 ^ J * (x * Real.sqrt x) * x ^ ((J : ℝ) - 1 - 1 / 2) :=
    calc (q : ℝ) * c * x ^ ((J : ℝ) - 1 - 1 / 2) = q * (c * x ^ ((J : ℝ) - 1 - 1 / 2)) := by ring
      _ ≤ q * R := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
      _ ≤ M := h_step_16166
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

end AuxNs6389

open AuxNs6389 in
theorem aux_lem_5090 : AuxNs6389 := by
  intro h_step_46734 h_step_36126 h_step_5485 h_step_46470 h_step_11312 k hk
  set J := 60 * k with h_step_5234
  have hJ1 : 1 ≤ J := by omega
  have h_step_31368 : (J : ℝ) = 60 * k := by rw [h_step_5234]; push_cast; ring
  have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨c, hc, h_step_6909⟩ := h_step_5485 J hJ1 (1 / 2) (by norm_num)
  refine ⟨⌈((4 : ℝ) ^ J / c) ^ 2⌉₊ + 1, J ^ 2 + 100, ?_⟩
  intro x t m hx ht hxm aux_sym_3668 h_step_51110
  have hx1 : 1 ≤ x := by omega
  have h_step_40367 : 100 ≤ t := le_trans (Nat.le_add_left 100 (J ^ 2)) ht
  have htm : t < m := aux_lt_lem_243 m t (by omega) h_step_51110
  classical
  set S : Finset ℕ := (Finset.Icc 1 t).filter
    (fun i => ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i) with hS
  have h_step_15706 : (t : ℝ) ≤ 7 * S.card := by
    have h := h_step_46734 m t (by omega) h_step_51110
    have h_step_10179 : {i : ℕ | 1 ≤ i ∧ i ≤ t ∧ ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i} = ↑S := by
      ext i
      simp [hS, and_assoc]
    rwa [h_step_10179, Set.ncard_coe_finset] at h
  have h_step_34360 : ∀ i ∈ S, 1 ≤ i ∧ i ≤ t := fun i hi => Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
  have h_step_18385 : ∀ i ∈ S, ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i :=
    fun i hi => (Finset.mem_filter.mp hi).2
  choose! P hPp h_step_26073 h_step_28935 using h_step_18385
  have h_step_1538 : Set.InjOn P ↑S := by
    intro i hi i' hi' he
    have aux_sym_3241 := h_step_34360 i hi
    have h_step_23988 := h_step_34360 i' hi'
    exact aux_eq_lem_6345 h_step_40367 (h_step_26073 i hi) aux_sym_3241.1 aux_sym_3241.2 h_step_23988.1 h_step_23988.2 (h_step_28935 i hi) (he ▸ h_step_28935 i' hi')
  obtain ⟨b, h_step_47458, h_step_55769⟩ := h_step_46470 J t S hJ1 (le_trans (Nat.le_add_right _ _) ht) h_step_34360 h_step_15706
  set B := S.filter (fun i => b < i ∧ i ≤ b + J)
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have h_step_17621 : 4 * k ≤ B.card := by
    have h : ((4 * k : ℕ) : ℝ) ≤ B.card := by
      rw [h_step_31368] at h_step_55769
      push_cast
      linarith
    exact_mod_cast h
  set s := B.image P with hs
  have h_step_49405 : Set.InjOn P ↑B := Set.InjOn.mono (Finset.coe_subset.mpr hBS) h_step_1538
  have hscard : s.card = B.card := Finset.card_image_of_injOn h_step_49405
  have h_step_33629 : ∀ p ∈ s, p.Prime := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact hPp i (hBS hi)
  set M := ∏ j ∈ Finset.Ioc (m + b) (m + b + J), j
  have h_step_52482 : 0 < M := Finset.prod_pos fun j hj => by
    have := (Finset.mem_Ioc.mp hj).1
    omega
  have h_step_7075 : Squarefree (∏ p ∈ s, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp p' hp' aux_sym_8036 => ?_)
      (fun p hp => (h_step_33629 p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (h_step_33629 p hp) (h_step_33629 p' hp')).mpr aux_sym_8036)
  have hqdvd : (∏ p ∈ s, p) ^ 2 ∣ M := by
    rw [← Finset.prod_pow, hs, Finset.prod_image h_step_49405]
    calc ∏ i ∈ B, P i ^ 2 ∣ ∏ i ∈ B, (m + i) :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => h_step_28935 i (hBS hi))
      _ = ∏ j ∈ B.image (fun i => m + i), j :=
          by rw [Finset.prod_image (fun i _ i' _ h => Nat.add_left_cancel h)]
      _ ∣ M := by
          refine Finset.prod_dvd_prod_of_subset _ _ _ (fun j hj => ?_)
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          have := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_Ioc]
          omega
  have h_step_3470 := h_step_6909 (m + b) (by omega)
  have h_step_14299 := h_step_36126 M _ h_step_52482 h_step_7075 hqdvd
  have h_step_35219 : (M : ℝ) ≤ (4 * x) ^ J := by
    have h : M ≤ (4 * x) ^ J :=
      calc M ≤ (m + b + J) ^ J := by
            have h := Finset.prod_le_pow_card (Finset.Ioc (m + b) (m + b + J)) (fun j => j) (m + b + J)
              (fun j hj => (Finset.mem_Ioc.mp hj).2)
            simpa using h
        _ ≤ (4 * x) ^ J := Nat.pow_le_pow_left (by omega) J
    exact_mod_cast h
  have aux_sym_4200 : (0 : ℝ) ≤ (J : ℝ) - 1 - 1 / 2 := by rw [h_step_31368]; linarith
  have h_step_14239 : (x : ℝ) ≤ ((m + b : ℕ) : ℝ) := by exact_mod_cast (by omega : x ≤ m + b)
  have h_step_40013 : c * (x : ℝ) ^ ((J : ℝ) - 1 - 1 / 2) ≤ aux_sym_9553 M :=
    le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h_step_14239 aux_sym_4200) hc.le) h_step_3470
  have h_step_37224 : (4 : ℝ) ^ J / c ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h1 := Nat.le_ceil (((4 : ℝ) ^ J / c) ^ 2)
    have h2 : ((⌈((4 : ℝ) ^ J / c) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast hx
    push_cast at h2
    linarith
  have hq : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 :=
    le_of_sqrt_lem_2 J _ M (aux_sym_9553 M) c x hc (by positivity) h_step_14299 h_step_40013 h_step_35219 h_step_37224
  have hq' : ∏ p ∈ s, p ≤ x ^ 2 := by exact_mod_cast hq
  obtain ⟨u, hus, hucard, h_step_14865⟩ :=
    h_step_11312 s k (hscard ▸ h_step_17621) (fun p hp => (h_step_33629 p hp).one_lt.le)
  have hu2 : (∏ p ∈ u, p) ^ 2 ≤ x := by
    have h : ((∏ p ∈ u, p) ^ 2) ^ 2 ≤ x ^ 2 := by
      rw [← pow_mul]
      exact le_trans h_step_14865 hq'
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
    exact h_step_26073 _ (hBS (hIB j))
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
    exact h_step_28935 _ (hBS (hIB j))

end aux_sym_5167.AuxNs3164
