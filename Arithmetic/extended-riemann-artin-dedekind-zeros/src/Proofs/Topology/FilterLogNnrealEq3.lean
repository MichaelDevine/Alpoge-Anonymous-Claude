module
public import Proofs.General.LogSqrtNnreal3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853

namespace FilterLogNs5

theorem aux_eq_lem_8167 {x : ℝ} (hx : 0 ≤ x) (u : ℝ) (k : ℕ) : (x ^ u) ^ k = x ^ (u * k) := by
  rw [Real.rpow_mul hx, Real.rpow_natCast]

theorem mono {x : ℝ} (hx : 1 ≤ x) {p q : ℝ} (h : p ≤ q) : x ^ p ≤ x ^ q :=
  Real.rpow_le_rpow_of_exponent_le hx h

theorem aux_sym_351 {x A B p q : ℝ} (hx : 1 ≤ x) (h_step_37854 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : A ≤ x ^ p)
    (hB : B ≤ x ^ q) : A * B ≤ x ^ (p + q) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0]
  exact mul_le_mul hA hB hB0 (le_trans h_step_37854 hA)

theorem aux_sym_828 {x c p : ℝ} (hx : 1 ≤ x) (hc : c ≤ x) : c * x ^ p ≤ x ^ (p + 1) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0, Real.rpow_one]
  have := Real.rpow_nonneg hx0.le p
  nlinarith

theorem aux_le_lem_3009 {y : ℝ} (hy : 1 ≤ y) : ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ y by linarith)
  linarith

theorem aux_le_lem_23 {y : ℝ} (hy : 0 < y) : 1 ≤ ⌈y⌉₊ :=
  Nat.succ_le_of_lt (Nat.ceil_pos.mpr hy)

theorem aux_le_lem_5522 {x p : ℝ} (hx : 2 ≤ x) (hp : 0 ≤ p) : ((⌈x ^ p⌉₊ : ℕ) : ℝ) ≤ x ^ (p + 1) :=
  le_trans (aux_le_lem_3009 (Real.one_le_rpow (by linarith) hp)) (aux_sym_828 (by linarith) hx)

end FilterLogNs5

open FilterLogNs5

theorem log_le_lem_563 : ∀ K ϑ : ℝ, 0 < ϑ → ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    K * Real.log x ^ 6 ≤ x ^ ϑ ∧ K ≤ Real.log x ∧ K * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x := by
  intro K ϑ aux_sym_4395
  have aux_sym_10106 := isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) aux_sym_4395
  have h3 := isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (show (0 : ℝ) < 0.05 by norm_num)
  simp only [Real.rpow_natCast] at aux_sym_10106 h3
  have hc : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  have aux_sym_8197 := aux_sym_10106.bound hc
  have aux_sym_7858 := h3.bound hc
  have eL := Real.tendsto_log_atTop.eventually_ge_atTop K
  have e1 := Filter.eventually_ge_atTop (1 : ℝ)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (((aux_sym_8197.and aux_sym_7858).and eL).and e1)
  refine ⟨x₁, fun x hx => ?_⟩
  obtain ⟨⟨⟨aux_sym_4226, aux_sym_5404⟩, bL⟩, aux_sym_8407⟩ := hx₁ x hx
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg aux_sym_8407
  have hK : |K| / (|K| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 6),
    abs_of_nonneg (Real.rpow_nonneg hx0.le ϑ)] at aux_sym_4226
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 3),
    abs_of_nonneg (Real.rpow_nonneg hx0.le (0.05 : ℝ))] at aux_sym_5404
  have key : ∀ (v w : ℝ), 0 ≤ v → 0 ≤ w → v ≤ 1 / (|K| + 1) * w → K * v ≤ w := by
    intro v w aux_sym_6589 hw hvw
    calc K * v ≤ |K| * v := mul_le_mul_of_nonneg_right (le_abs_self K) aux_sym_6589
      _ ≤ |K| * (1 / (|K| + 1) * w) := mul_le_mul_of_nonneg_left hvw (abs_nonneg K)
      _ = |K| / (|K| + 1) * w := by ring
      _ ≤ 1 * w := mul_le_mul_of_nonneg_right hK hw
      _ = w := one_mul w
  refine ⟨key _ _ (pow_nonneg hl 6) (Real.rpow_nonneg hx0.le ϑ) aux_sym_4226, bL, ?_⟩
  have h5 := key _ _ (pow_nonneg hl 3) (Real.rpow_nonneg hx0.le _) aux_sym_5404
  calc K * x ^ (0.95 : ℝ) * Real.log x ^ 3 = x ^ (0.95 : ℝ) * (K * Real.log x ^ 3) := by ring
    _ ≤ x ^ (0.95 : ℝ) * x ^ (0.05 : ℝ) := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [← Real.rpow_add hx0]; norm_num

theorem aux_le_lem_917 {x T s k : ℝ} {aux_sym_4323 : ℕ} (hT : x ^ aux_sym_4323 ≤ T) (hx : 1 ≤ x) (hs : 0 < s) (hk : k ≤ aux_sym_4323 * s) :
    x ^ k ≤ T ^ s := by
  have hx0 : 0 ≤ x := by linarith
  calc x ^ k ≤ x ^ ((aux_sym_4323 : ℝ) * s) := Real.rpow_le_rpow_of_exponent_le hx hk
    _ = (x ^ aux_sym_4323) ^ s := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
    _ ≤ T ^ s := Real.rpow_le_rpow (pow_nonneg hx0 _) hT hs.le

namespace FilterLogNs5

theorem aux_sym_10904 {C A₁ u k : ℝ} (aux_sym_9197 : 1 ≤ C) (hA : 20 ≤ A₁) (h_step_51393 : 6 ≤ u) (aux_sym_7198 : C + 2 * A₁ + 30 ≤ k) :
    1 ≤ u ∧ u ≤ u * k ∧ u * k ≤ u * k * k ∧ u * k * k ≤ u * k * k * (30 * k) ∧
    u * k * k * (30 * k) ≤ 200 * C * u * k ^ 3 + 2 * A₁ + 20 ∧
    u * 25 + 1 + (A₁ * 2 + 1) ≤ u * k ∧ u * k * k * C ≤ u * k * k * (30 * k) ∧
    u * k * k * (25 * C) + 1 ≤ u * k * k * (30 * k) ∧
    u * k * k * C + (u * k * k * (25 * C) + 1) ≤ u * k * k * (30 * k) * C ∧
    u * k * k * (30 * k) * C * 2 + 1 ≤ 200 * C * u * k ^ 3 + 2 * A₁ + 20 ∧
    u + 1 + (u * 25 + 1) + (A₁ * 2 + 1) + (u * k * k * (25 * C) + 1) + 1 ≤ u * k * k * (30 * k) ∧
    0 ≤ u * k * k ∧ 0 ≤ u * k * k * (25 * C) ∧ 0 ≤ u * k * k * (30 * k) * C * 2 := by
  have h_step_19496 : 71 ≤ k := by linarith
  have hu0 : 0 ≤ u := by linarith
  have aux_sym_6142 : 0 ≤ k := by linarith
  have aux_sym_969 : 71 * k ≤ k * k := mul_le_mul_of_nonneg_right h_step_19496 aux_sym_6142
  have aux_sym_9068 : 71 * k ^ 2 ≤ k * k ^ 2 := mul_le_mul_of_nonneg_right h_step_19496 (sq_nonneg k)
  have h_step_26573 : 0 ≤ k ^ 3 := pow_nonneg aux_sym_6142 3
  have h1 : u * (C + 2 * A₁ + 30) ≤ u * k := mul_le_mul_of_nonneg_left aux_sym_7198 hu0
  have h2 : 6 * A₁ ≤ u * A₁ := mul_le_mul_of_nonneg_right h_step_51393 (by linarith)
  have h3 : 0 ≤ u * C := mul_nonneg hu0 (by linarith)
  have h_step_27189 : 0 ≤ u * k := mul_nonneg hu0 aux_sym_6142
  have h4 : u * k * 1 ≤ u * k * k := mul_le_mul_of_nonneg_left (by linarith) h_step_27189
  have hP : 0 ≤ u * k * k := mul_nonneg h_step_27189 aux_sym_6142
  have h5 : u * k * k * 1 ≤ u * k * k * (30 * k) := mul_le_mul_of_nonneg_left (by linarith) hP
  have h12 : 0 ≤ u * k ^ 3 := mul_nonneg hu0 h_step_26573
  have aux_sym_10106 : 1 * (u * k ^ 3) ≤ C * (u * k ^ 3) := mul_le_mul_of_nonneg_right aux_sym_9197 h12
  have h7 : u * k * k * C ≤ u * k * k * k := mul_le_mul_of_nonneg_left (by linarith) hP
  have h_step_21241 : u * 71 ≤ u * k ^ 3 := mul_le_mul_of_nonneg_left (by linarith) hu0
  have h_step_256 : 6 * k ^ 3 ≤ u * k ^ 3 := mul_le_mul_of_nonneg_right h_step_51393 h_step_26573
  have h_step_42554 : 1 * 1 ≤ u * k * k * C := by
    have := mul_le_mul (show 1 ≤ u * k * k by linarith) aux_sym_9197 zero_le_one hP
    linarith
  have h_step_11541 : u * k * k * C * 27 ≤ u * k * k * C * (30 * k) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have aux_sym_9176 : 0 ≤ u * k * k * C := by linarith
  have h_step_24120 : 0 ≤ u * k * k * (25 * C) := mul_nonneg hP (by linarith)
  have hE : 0 ≤ u * k * k * (30 * k) * C := mul_nonneg (mul_nonneg hP (by linarith)) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, hP, h_step_24120, by linarith⟩

theorem small {C cp ϑ A₁ a x η : ℝ} {n m L side r : ℕ} (H : LogStruct5 C cp ϑ A₁ a x η n m L side)
    (h_step_42237 : r = ⌊cp * m / 2⌋₊) (h_step_20792 : 1000 ≤ x) (h_step_51460 : 2 * ((aux_sym_10046 C : ℝ) + 7) + 2 ≤ Real.log x)
    (aux_sym_5406 : (2 * ((aux_sym_10046 C : ℝ) + 7) + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x) :
    (side : ℝ) ≤ x ∧ (n : ℝ) + 1 ≤ x ∧ 2 * r ≤ n ∧ ((aux_sym_10046 C : ℝ) + 7) * n ≤ side / 2 ∧
      ((m : ℝ) + 1) / (r + 1) ≤ 4 / cp := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h_step_8279 : (0 : ℝ) ≤ aux_sym_10046 C := Nat.cast_nonneg _
  have aux_sym_2961 : 1 ≤ Real.log x := by linarith
  have aux_sym_7560 : 1 * 1 ≤ Real.log x * Real.log x := mul_le_mul aux_sym_2961 aux_sym_2961 zero_le_one (by linarith)
  have h_step_27671 : Real.log x * 1 ≤ Real.log x * Real.log x ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_step_53913 : 1 ≤ Real.log x ^ 3 := by linarith
  have aux_sym_2439 : 0 ≤ x ^ (0.95 : ℝ) := Real.rpow_nonneg hx0.le _
  have aux_sym_1386 : 1 ≤ x ^ (0.95 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hQ : 0 ≤ x ^ (0.95 : ℝ) * Real.log x ^ 3 := mul_nonneg aux_sym_2439 (by linarith)
  have h_step_54553 : 2 * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x := by
    have h' : 2 * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤
        (2 * ((aux_sym_10046 C : ℝ) + 7) + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hQ
    linarith
  have aux_sym_5010 : 2 * x ^ (0.95 : ℝ) ≤ x := by
    have h' := mul_le_mul_of_nonneg_left h_step_53913 (show 0 ≤ 2 * x ^ (0.95 : ℝ) by linarith)
    linarith
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 ϑ) H.fld_2754
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (mul_pos H.fld_1333 hn_pos) H.m_ge
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos)
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast H.aux_sym_2600
  have h_step_28896 : cp ≤ 1 := by
    by_contra h
    push_neg at h
    have := mul_lt_mul_of_pos_right h hn_pos
    linarith [H.m_ge]
  have hr : (r : ℝ) ≤ cp * m / 2 := by
    rw [h_step_42237]
    exact Nat.floor_le (div_nonneg (mul_nonneg H.fld_1333.le (Nat.cast_nonneg m)) (by norm_num))
  have hr' : cp * m / 2 < (r : ℝ) + 1 := by rw [h_step_42237]; exact Nat.lt_floor_add_one _
  have h_step_8928 : cp * m ≤ 1 * m := mul_le_mul_of_nonneg_right h_step_28896 (Nat.cast_nonneg m)
  have h_step_27763 : (2 * r : ℝ) ≤ n := by linarith
  refine ⟨?_, by linarith [H.aux_sym_9024], by exact_mod_cast h_step_27763, ?_, ?_⟩
  · have h' := mul_le_mul_of_nonneg_right
      (show 2 * (n : ℝ) ≤ 2 * x ^ (0.95 : ℝ) by linarith [H.aux_sym_9024]) (show 0 ≤ Real.log x ^ 3 by linarith)
    linarith [H.aux_sym_936]
  · have h' := mul_le_mul_of_nonneg_left
      (show 2 * ((aux_sym_10046 C : ℝ) + 7) ≤ Real.log x ^ 3 by linarith) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith [H.log_fld_29]
  · rw [div_le_div_iff₀ (by positivity) H.fld_1333]
    linarith [mul_le_mul_of_nonneg_right hm1 H.fld_1333.le, hr']

set_option maxHeartbeats 800000 in
theorem aux_decl_373 {C A₁ a x : ℝ} {L r N₀ κ N' N'' : ℕ} {h_step_39495 h_step_52831 h_step_9651 h_step_42305 : ℝ} (aux_sym_9197 : 1 ≤ C) (hA : 20 ≤ A₁)
    (h_step_20792 : 1000 ≤ x) (hL : (L : ℝ) ≤ x ^ a) (hrx : (r : ℝ) + 1 ≤ x) (hN₀ : N₀ = aux_decl_457 a x)
    (hκ : κ = aux_sym_10288 A₁ x) (hN' : N' = aux_decl_242 C A₁ a x) (h_step_48616 : N'' = aux_sym_6544 C A₁ a x) (h_step_49748 : h_step_39495 = auxDef_14283 a x)
    (h_step_29202 : h_step_52831 = auxDef_12874 C A₁ a x) (h_step_3852 : h_step_9651 = aux_sym_6284 C A₁ a x) (h_step_53584 : h_step_42305 = auxDef_10750 C A₁ a x) :
    x ≤ h_step_39495 ∧ h_step_39495 ≤ h_step_52831 ∧ h_step_52831 ≤ h_step_9651 ∧ h_step_9651 ≤ h_step_42305 ∧ h_step_42305 ≤ x ^ aux_sym_7430 C A₁ a ∧ ((N₀ * κ : ℕ) : ℝ) ≤ h_step_52831 ∧
      h_step_9651 ^ C ≤ h_step_42305 ∧ 1 ≤ κ ∧ 1 ≤ N' ∧ 1 ≤ N'' ∧ (N' : ℝ) ≤ h_step_42305 ∧ (N'' : ℝ) ≤ x ^ aux_sym_7430 C A₁ a ∧
      ((L * (r + 1) * N₀ * κ * N' * (r + 1) : ℕ) : ℝ) ≤ h_step_42305 := by
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨u, h_step_53755⟩ : ∃ u, aux_decl_362 a = u := ⟨_, rfl⟩
  obtain ⟨k, h_step_38213⟩ : ∃ k : ℝ, (aux_sym_2730 C A₁ : ℝ) = k := ⟨_, rfl⟩
  have h_step_51393 : 6 ≤ u := by rw [← h_step_53755]; unfold aux_decl_362; linarith [le_max_right a 4]
  have hau : a ≤ u := by rw [← h_step_53755]; unfold aux_decl_362; linarith [le_max_left a 4]
  have aux_sym_7198 : C + 2 * A₁ + 30 ≤ k := by
    rw [← h_step_38213]; unfold aux_sym_2730; push_cast; linarith [Nat.le_ceil C, Nat.le_ceil A₁]
  obtain ⟨aux_sym_10280, E2, aux_sym_2639, aux_sym_6929, aux_sym_3065, E6, E7, E8, aux_sym_7586, h_step_7576, h_step_25841, hP0, h_step_24120, h_step_4308⟩ := aux_sym_10904 aux_sym_9197 hA h_step_51393 aux_sym_7198
  have h_step_42067 : aux_sym_7430 C A₁ a = 200 * C * u * k ^ 3 + 2 * A₁ + 20 := by unfold aux_sym_7430; rw [h_step_53755, h_step_38213]
  have e1 : h_step_39495 = x ^ u := by rw [h_step_49748, ← h_step_53755]; rfl
  have e2 : h_step_52831 = x ^ (u * k) := by
    rw [h_step_29202]; unfold auxDef_12874 auxDef_14283; rw [aux_eq_lem_8167 hx0.le, h_step_53755, h_step_38213]
  have aux_sym_7858 : h_step_9651 = x ^ (u * k * k) := by
    rw [h_step_3852]; unfold aux_sym_6284 auxDef_12874 auxDef_14283; rw [aux_eq_lem_8167 hx0.le, aux_eq_lem_8167 hx0.le, h_step_53755, h_step_38213]
  have aux_sym_755 : h_step_42305 = x ^ (u * k * k * (30 * k)) := by
    rw [h_step_53584]; unfold auxDef_10750 aux_sym_6284 auxDef_12874 auxDef_14283
    rw [aux_eq_lem_8167 hx0.le, aux_eq_lem_8167 hx0.le, aux_eq_lem_8167 hx0.le]
    simp only [Nat.cast_mul, Nat.cast_ofNat, h_step_53755, h_step_38213]
  have h_step_33493 : N₀ = ⌈x ^ (u * 25)⌉₊ := by
    rw [hN₀]; unfold aux_decl_457 auxDef_14283; rw [aux_eq_lem_8167 hx0.le]; simp only [Nat.cast_ofNat, h_step_53755]
  have h_step_54949 : κ = ⌈x ^ (A₁ * 2)⌉₊ := by
    rw [hκ]; unfold aux_sym_10288; rw [Real.rpow_neg hx0.le, inv_inv, aux_eq_lem_8167 hx0.le]
    simp only [Nat.cast_ofNat]
  have h_step_8718 : N' = ⌈x ^ (u * k * k * (25 * C))⌉₊ := by
    rw [hN']; unfold aux_decl_242 aux_sym_6284 auxDef_12874 auxDef_14283
    rw [aux_eq_lem_8167 hx0.le, aux_eq_lem_8167 hx0.le, ← Real.rpow_mul hx0.le, h_step_53755, h_step_38213]
  have h_step_51298 : N'' = ⌈(10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C)) ^ 2⌉₊ := by
    rw [h_step_48616]; unfold aux_sym_6544
    rw [← hN', ← h_step_3852, ← h_step_53584, aux_sym_7858, aux_sym_755, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
  have h_step_3451 : (N₀ : ℝ) ≤ x ^ (u * 25 + 1) := by rw [h_step_33493]; exact aux_le_lem_5522 hx2 (by linarith)
  have h_step_30057 : (κ : ℝ) ≤ x ^ (A₁ * 2 + 1) := by rw [h_step_54949]; exact aux_le_lem_5522 hx2 (by linarith)
  have h_step_25014 : (N' : ℝ) ≤ x ^ (u * k * k * (25 * C) + 1) := by rw [h_step_8718]; exact aux_le_lem_5522 hx2 h_step_24120
  have h_step_37854 := Real.rpow_pos_of_pos hx0 (u * k * k * C)
  have hB0 := Real.rpow_pos_of_pos hx0 (u * k * k * (30 * k) * C)
  have h_step_33350 : 0 ≤ x ^ (u * k * k * C) * N' := mul_nonneg h_step_37854.le (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ u := mono hx1 aux_sym_10280
  · rw [e1, e2]; exact mono hx1 E2
  · rw [e2, aux_sym_7858]; exact mono hx1 aux_sym_2639
  · rw [aux_sym_7858, aux_sym_755]; exact mono hx1 aux_sym_6929
  · rw [aux_sym_755, h_step_42067]; exact mono hx1 aux_sym_3065
  · push_cast; rw [e2]
    exact le_trans (aux_sym_351 hx1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_step_3451 h_step_30057) (mono hx1 E6)
  · rw [aux_sym_7858, aux_sym_755, ← Real.rpow_mul hx0.le]; exact mono hx1 E7
  · rw [h_step_54949]; exact aux_le_lem_23 (Real.rpow_pos_of_pos hx0 _)
  · rw [h_step_8718]; exact aux_le_lem_23 (Real.rpow_pos_of_pos hx0 _)
  · rw [h_step_51298]; exact aux_le_lem_23 (pow_pos (by linarith) 2)
  · rw [aux_sym_755]; exact le_trans h_step_25014 (mono hx1 E8)
  · have hAN : x ^ (u * k * k * C) * N' ≤ x ^ (u * k * k * (30 * k) * C) :=
      le_trans (aux_sym_351 hx1 h_step_37854.le (Nat.cast_nonneg _) le_rfl h_step_25014) (mono hx1 aux_sym_7586)
    have hB : 10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C) ≤
        11 * x ^ (u * k * k * (30 * k) * C) := by linarith
    have hsq := pow_le_pow_left₀ (by linarith) hB 2
    have h_step_29939 : (11 * x ^ (u * k * k * (30 * k) * C)) ^ 2 =
        121 * x ^ (u * k * k * (30 * k) * C * 2) := by
      rw [mul_pow, aux_eq_lem_8167 hx0.le]; norm_num
    have aux_sym_4735 : 1 ≤ x ^ (u * k * k * (30 * k) * C * 2) := Real.one_le_rpow hx1 h_step_4308
    have hc := Nat.ceil_lt_add_one
      (sq_nonneg (10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C)))
    have h_step_10748 := aux_sym_828 (c := 122) (p := u * k * k * (30 * k) * C * 2) hx1 (by linarith)
    rw [h_step_51298, h_step_42067]
    exact le_trans (by linarith) (le_trans h_step_10748 (mono hx1 h_step_7576))
  · push_cast
    rw [aux_sym_755]
    have h_step_8996 : (L : ℝ) ≤ x ^ u := le_trans hL (mono hx1 hau)
    have hr1 : (r : ℝ) + 1 ≤ x ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hrx
    have s1 := aux_sym_351 hx1 (Nat.cast_nonneg _) (by positivity) h_step_8996 hr1
    have s2 := aux_sym_351 hx1 (by positivity) (Nat.cast_nonneg _) s1 h_step_3451
    have aux_sym_7098 := aux_sym_351 hx1 (by positivity) (Nat.cast_nonneg _) s2 h_step_30057
    have aux_sym_9858 := aux_sym_351 hx1 (by positivity) (Nat.cast_nonneg _) aux_sym_7098 h_step_25014
    have aux_sym_4813 := aux_sym_351 hx1 (by positivity) (by positivity) aux_sym_9858 hr1
    exact le_trans aux_sym_4813 (mono hx1 h_step_25841)

end FilterLogNs5

theorem aux_le_lem_6084 : ∀ (C cp ϑ A₁ a : ℝ), ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogStruct5 C cp ϑ A₁ a x η n m L side →
    ∀ (aux_sym_2554 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_39495 h_step_52831 h_step_9651 h_step_42305 : ℝ),
    aux_decl_874 C cp A₁ a x η n m side aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 →
      x ≤ h_step_39495 ∧ h_step_39495 ≤ h_step_52831 ∧ h_step_52831 ≤ h_step_9651 ∧ h_step_9651 ≤ h_step_42305 ∧ h_step_42305 ≤ x ^ aux_sym_7430 C A₁ a ∧ ((N₀ * κ : ℕ) : ℝ) ≤ h_step_52831 ∧
      h_step_9651 ^ C ≤ h_step_42305 ∧ 1 ≤ κ ∧ 1 ≤ N' ∧ 1 ≤ N'' ∧ (N' : ℝ) ≤ h_step_42305 ∧ (N'' : ℝ) ≤ x ^ aux_sym_7430 C A₁ a ∧
      ((L * (r + 1) * N₀ * κ * N' * (r + 1) : ℕ) : ℝ) ≤ h_step_42305 ∧ (side : ℝ) ≤ x ∧ (n : ℝ) + 1 ≤ x ∧
      2 * r ≤ n ∧ ((aux_sym_10046 C : ℝ) + 7) * n ≤ side / 2 ∧ ((m : ℝ) + 1) / (r + 1) ≤ 4 / cp ∧ C ≤ x ∧
      4 * C / cp ≤ x := by
  intro C cp ϑ A₁ a
  obtain ⟨aux_sym_2846, hxL⟩ := log_le_lem_563 (2 * ((aux_sym_10046 C : ℝ) + 7) + 2) 1 one_pos
  refine ⟨max (max 1000 C) (max (4 * C / cp) aux_sym_2846), ?_⟩
  intro x hx η n m L side H aux_sym_2554 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_39495 h_step_52831 h_step_9651 h_step_42305 W
  have h_step_20792 : 1000 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have aux_sym_2037 : C ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_step_4403 : 4 * C / cp ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  obtain ⟨-, h_step_51460, aux_sym_5406⟩ := hxL x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx)
  obtain ⟨h_step_27371, aux_sym_863, h_step_1675, h_step_47889, aux_sym_7426⟩ := FilterLogNs5.small H W.r_eq h_step_20792 h_step_51460 aux_sym_5406
  have hrx : (r : ℝ) + 1 ≤ x := by
    have h2 : ((2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast h_step_1675
    push_cast at h2
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  obtain ⟨g1, aux_sym_8704, aux_sym_5159, h_step_49485, h_step_52642, h_step_33516, h_step_802, h_step_13431, h_step_49596, h_step_18676, h_step_23573, h_step_37442, h_step_50762⟩ :=
    FilterLogNs5.aux_decl_373 H.fld_1604 H.fld_131 h_step_20792 H.fld_1412 hrx W.fld_74 W.fld_690 W.fld_2330 W.fld_1597 W.fld_725 W.fld_45
      W.fld_1371 W.fld_616
  exact ⟨g1, aux_sym_8704, aux_sym_5159, h_step_49485, h_step_52642, h_step_33516, h_step_802, h_step_13431, h_step_49596, h_step_18676, h_step_23573, h_step_37442, h_step_50762, h_step_27371, aux_sym_863, h_step_1675, h_step_47889,
    aux_sym_7426, aux_sym_2037, h_step_4403⟩

end aux_sym_10207.AuxNs259.AuxNs1498.AuxNs2853
