import Proofs.NumberField.NumberFieldPlaceMvpolyDefs2
import Proofs.NumberField.NumberFieldMvpolyMatrix6

noncomputable section
namespace aux_sym_5167.F
open NumberField Module aux_sym_5167.aux_sym_349
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

theorem aux_le_lem_8093 (x : ℤ) : ∀ n : ℕ, aux_sym_17 (x ^ n) ≤ n * aux_sym_17 x
  | 0 => by simp [aux_sym_17]
  | n + 1 => by
    rw [pow_succ]
    have h1 := aux_le_lem_3195 (x ^ n) x
    have h2 := aux_le_lem_8093 x n
    push_cast
    linarith

theorem log_eq_lem_104 (n : ℤ) (hn : n ≠ 0) : aux_sym_17 n = Real.log |(n : ℝ)| := by
  unfold aux_sym_17
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hn

theorem aux_le_lem_5792 (r : ℕ) (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

set_option maxHeartbeats 1000000 in
theorem aux_lem_27700 : auxDef_6232 := by
  intro hL F _ _ r hr X R hB hh
  obtain ⟨hX, ha, hb, aux_sym_10091, aux_sym_10261, aux_sym_1749, h_step_5946, gcd, aux_sym_6549, ⟨h_step_5218, h_step_34935, h_step_10464⟩, ⟨aux_sym_7573, h_step_23343, h_step_43798⟩, ⟨aux_sym_4688, aux_sym_9929, h_step_21307⟩,
    ⟨h_step_55293, h_step_37111, h_step_48082⟩, ⟨h_step_11072, h_step_34789, h_step_26608⟩, aux_sym_9591, aux_sym_2143⟩ := hB
  obtain ⟨hna, hnb, hnc, hsa, aux_sym_8090, aux_sym_7333⟩ := R.hn
  have lmul : ∀ x y : 𝓞 F, aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y := fun x y => (hL F x y).1
  have aux_sym_9686 : ∀ x y : 𝓞 F, aux_sym_2211 (x + y) ≤ max (aux_sym_2211 x) (aux_sym_2211 y) + 1 := fun x y => (hL F x y).2.1
  have aux_sym_4380 : ∀ x : 𝓞 F, aux_sym_2211 (-x) = aux_sym_2211 x := fun x => (hL F x 0).2.2.1
  have h_step_28607 : ∀ x : 𝓞 F, 0 ≤ aux_sym_2211 x := fun x => (hL F x 0).2.2.2.1
  have aux_sym_3380 : ∀ x y : 𝓞 F, y ≠ 0 → aux_sym_2211 x ≤ aux_sym_2211 (x * y) + ((finrank ℚ F : ℝ) - 1) * aux_sym_2211 y :=
    fun x y hy => (hL F x y).2.2.2.2.1 hy
  have h_step_48481 : ∀ x : 𝓞 F, x ≠ 0 → aux_sym_4393 x ≤ (finrank ℚ F : ℝ) * aux_sym_2211 x :=
    fun x hx => ((hL F x x).2.2.2.2.2.1 hx).2
  have lint : ∀ n : ℤ, aux_sym_2211 (n : 𝓞 F) = aux_sym_17 n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have lsub : ∀ x y : 𝓞 F, aux_sym_2211 (x - y) ≤ max (aux_sym_2211 x) (aux_sym_2211 y) + 1 := fun x y => by
    have := aux_sym_9686 x (-y)
    rw [aux_sym_4380 y, ← sub_eq_add_neg] at this
    exact this
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have aux_sym_9303 : 1 ≤ aux_sym_7133 F := aux_le_lem_4573 F
  have aux_sym_4352 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hE : ((auxDef_12330 (finrank ℚ F) : ℕ) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    unfold auxDef_12330; push_cast; ring
  have hcF : ((auxDef_4394 (finrank ℚ F) r : ℕ) : ℝ) =
      100 * (((auxDef_12330 (finrank ℚ F) : ℕ) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    unfold auxDef_4394; push_cast; ring
  set L : ℝ := aux_sym_7133 F with h_step_14446
  set H : ℝ := aux_sym_4157.ht X with h_step_45267
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((auxDef_12330 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) * L := ⟨_, rfl⟩
  have aux_sym_6653 : 0 ≤ (finrank ℚ F : ℝ) := by linarith
  have h_step_14704 : 0 ≤ L := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have h_step_19514 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have h_step_45546 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    calc (r : ℝ) = r * 1 := by ring
      _ ≤ r * r ^ 3 := mul_le_mul_of_nonneg_left h_step_19514 hr0
      _ = r ^ 4 := by ring
  have h_step_16800 : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have h_step_56180 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have h1 : (1 : ℝ) ≤ ((finrank ℚ F : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    calc (finrank ℚ F : ℝ) + 1 = ((finrank ℚ F : ℝ) + 1) * 1 := by ring
      _ ≤ ((finrank ℚ F : ℝ) + 1) * ((finrank ℚ F : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ((finrank ℚ F : ℝ) + 1) ^ 3 := by ring
  have aux_sym_4735 : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (auxDef_12330 (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have hQ : ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 = (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 + (r : ℝ) ^ 4 := by ring
  have h_step_50607 : 0 ≤ (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 := mul_nonneg aux_sym_6653 h_step_16800
  have hrd : (r : ℝ) * (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) := mul_le_mul_of_nonneg_right h_step_45546 aux_sym_6653
  have tof : ∀ c : ℝ, c ≤ (auxDef_12330 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 → c * L ≤ T := fun c hc => by
    rw [hT]; exact mul_le_mul_of_nonneg_right hc h_step_14704
  have h_step_53533 : 1 * L ≤ T := tof 1 (by linarith)
  have h_step_32647 : (finrank ℚ F : ℝ) * L ≤ T := tof (finrank ℚ F : ℝ) (by linarith)
  have aux_sym_4508 : (r : ℝ) * L ≤ T := tof r (by linarith)
  have h_step_5781 : (r : ℝ) * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have h_step_11104 : (r : ℝ) ^ 4 * L ≤ T := tof _ (by linarith)
  have h_step_3249 : (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have h_step_49502 : (auxDef_12330 (finrank ℚ F) : ℝ) * L ≤ T := tof (auxDef_12330 (finrank ℚ F) : ℝ) (by linarith)
  have h_step_40507 : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * L := le_mul_of_one_le_right aux_sym_6653 aux_sym_9303
  have t1 : 1 ≤ T := by linarith
  have h_step_38458 : 3 * (finrank ℚ F : ℝ) + 1 ≤ 4 * T := by linarith
  have aux_sym_8380 : 0 ≤ T := by linarith
  have h_step_40367 : 100 * T ≤ H := by
    have : 100 * T = ((auxDef_4394 (finrank ℚ F) r : ℕ) : ℝ) * L := by rw [hcF, hT]; ring
    linarith
  have H0 : 0 ≤ H := by linarith
  have h_step_17272 : (finrank ℚ F : ℝ) * T ≤ (finrank ℚ F : ℝ) * H / 100 := by
    have := mul_le_mul_of_nonneg_left (show T ≤ H / 100 by linarith) aux_sym_6653
    linarith [show (finrank ℚ F : ℝ) * (H / 100) = (finrank ℚ F : ℝ) * H / 100 by ring]
  have h_step_39596 : H ≤ (finrank ℚ F : ℝ) * H := le_mul_of_one_le_left H0 hd
  have h_step_17115 : T ≤ (finrank ℚ F : ℝ) * T := le_mul_of_one_le_left aux_sym_8380 hd
  have aux_sym_1538 : 0 ≤ (finrank ℚ F : ℝ) - 1 := by linarith
  have h_step_51141 : 0 ≤ (finrank ℚ F : ℝ) * H := mul_nonneg aux_sym_6653 H0
  have h_step_29523 : 0 ≤ (finrank ℚ F : ℝ) * T := mul_nonneg aux_sym_6653 aux_sym_8380
  have hla : aux_sym_2211 R.a ≤ H + 6 * T := by linarith
  have hlc : aux_sym_2211 R.c ≤ H + 6 * T := by linarith
  have hlb : aux_sym_2211 (R.c - R.a) ≤ H + 6 * T := by linarith
  have h_step_53599 : aux_sym_17 R.M₀ ≤ 2 * T := by rw [log_eq_lem_104 _ aux_sym_7333]; linarith
  have aux_sym_544 : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (finrank ℚ F : ℝ) * L → aux_sym_17 (s ^ r) ≤ T := fun s hs h1 => by
    have h2 := aux_le_lem_8093 s r
    rw [log_eq_lem_104 _ hs] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hr0
    linarith
  have h_step_5701 : aux_sym_17 (R.aux_sym_6198 ^ r) ≤ T := aux_sym_544 _ hsa h_step_55293
  have h_step_30979 : aux_sym_17 (R.aux_sym_6682 ^ r) ≤ T := aux_sym_544 _ aux_sym_8090 h_step_11072
  have aux_sym_2030 : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L → aux_sym_17 s ≤ T := fun s hs h1 => by
    rw [log_eq_lem_104 _ hs]; linarith
  have h_step_4768 : aux_sym_17 R.aux_sym_2268 ≤ T := aux_sym_2030 _ hna h_step_5218
  have h_step_2886 : aux_sym_17 R.nb ≤ T := aux_sym_2030 _ hnb aux_sym_7573
  have h_step_3966 : aux_sym_17 R.aux_sym_6833 ≤ T := aux_sym_2030 _ hnc aux_sym_4688
  have pm := aux_le_lem_3195
  have h_step_25095 : aux_sym_17 R.M₁ ≤ 5 * T := by
    unfold AuxNs5907.M₁
    have := pm (R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb) R.aux_sym_6833
    have := pm (R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r * R.aux_sym_2268) R.nb
    have := pm (R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r) R.aux_sym_2268
    have := pm (R.aux_sym_6198 ^ r) (R.aux_sym_6682 ^ r)
    linarith
  have h_step_34493 : aux_sym_17 R.μ ≤ 7 * T := by
    unfold AuxNs5907.μ; have := pm R.M₀ R.M₁; linarith
  have aux_sym_7755 : ∀ n : ℤ, n ≠ 0 → (n : 𝓞 F) ≠ 0 := fun n hn => Int.cast_ne_zero.mpr hn
  have aux_sym_10896 : (R.aux_sym_2268 : 𝓞 F) * R.a = R.U * R.a₂ := R.aux_sym_10896
  have aux_sym_8738 : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.aux_sym_8738
  have aux_sym_4538 : (R.aux_sym_6833 : 𝓞 F) * R.c = R.W * R.c₂ := R.aux_sym_4538
  have aux_sym_8077 : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.aux_sym_8077
  have hc0 : R.c ≠ 0 := R.hc
  have hU : R.U ≠ 0 := fun h0 => mul_ne_zero (aux_sym_7755 _ hna) ha (by rw [aux_sym_10896, h0, zero_mul])
  have hV : R.V ≠ 0 := fun h0 => mul_ne_zero (aux_sym_7755 _ hnb) hb (by rw [aux_sym_8738, h0, zero_mul])
  have hW : R.W ≠ 0 := fun h0 => mul_ne_zero (aux_sym_7755 _ hnc) hc0 (by rw [aux_sym_4538, h0, zero_mul])
  have h_step_731 : aux_sym_2211 R.U ≤ H + 7 * T := by
    have : aux_sym_2211 R.U ≤ aux_sym_2211 R.a + (r : ℝ) ^ 4 * L := h_step_34935 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have h_step_12565 : aux_sym_2211 R.V ≤ H + 7 * T := by
    have : aux_sym_2211 R.V ≤ aux_sym_2211 (R.c - R.a) + (r : ℝ) ^ 4 * L := h_step_23343 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have aux_sym_3329 : aux_sym_2211 R.W ≤ H + 7 * T := by
    have : aux_sym_2211 R.W ≤ aux_sym_2211 R.c + (r : ℝ) ^ 4 * L := aux_sym_9929 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have h_step_19494 : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → aux_sym_2211 (∏ j, u j ^ k j) ≤ aux_sym_2211 y + (r : ℝ) ^ 4 * L) →
      aux_sym_2211 y ≤ H + 6 * T → aux_sym_2211 (∏ j, u j ^ (ex r j - 1)) ≤ H + 7 * T := fun u y hs hy => by
    have := hs (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have aux_sym_6587 : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → aux_sym_2211 (∏ j, u j ^ k j) ≤ aux_sym_2211 y + (r : ℝ) ^ 4 * L) →
      aux_sym_2211 y ≤ H + 6 * T → ∀ j, aux_sym_2211 (u j) ≤ H + 7 * T := fun u y hs hy j => by
    have h1 := hs (fun i => if i = j then 1 else 0) (fun i => by
      split_ifs with hij
      · subst hij; exact aux_le_lem_5792 r hr i
      · exact Nat.zero_le _)
    have h2 : (∏ i, u i ^ (if i = j then 1 else 0)) = u j := by
      rw [Finset.prod_eq_single j (fun i _ hij => by simp [hij]) (fun hj => absurd (Finset.mem_univ j) hj)]
      simp
    rw [h2] at h1
    linarith
  have h_step_35140 : aux_sym_2211 (R.a * R.ζ ^ r) ≤ H + 7 * T := by
    have h1 : aux_sym_4393 R.a / (finrank ℚ F : ℝ) ≤ aux_sym_2211 R.a := by
      rw [div_le_iff₀ (by linarith)]; have := h_step_48481 R.a ha; linarith
    linarith
  have h_step_40176 : aux_sym_2211 ((R.c - R.a) * R.ξ ^ r) ≤ H + 7 * T := by
    have h1 : aux_sym_4393 (R.c - R.a) / (finrank ℚ F : ℝ) ≤ aux_sym_2211 (R.c - R.a) := by
      rw [div_le_iff₀ (by linarith)]; have := h_step_48481 _ hb; linarith
    linarith
  have aux_sym_1514 : ∀ s : ℝ, 0 ≤ s → (H + s) / r ≤ H / r + s / 2 := fun s hs => by
    rw [add_div]
    have : s / r ≤ s / 2 := div_le_div_of_nonneg_left hs (by norm_num) aux_sym_4352
    linarith
  have h_step_36954 : aux_sym_2211 (auxDef_2471 R AuxStruct24.aux_decl_274) ≤ H / r + 4 * T := by
    show aux_sym_2211 R.α ≤ _
    have h1 : aux_sym_2211 R.a / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hla hr0
    have := aux_sym_1514 (6 * T) (by linarith)
    linarith
  have h_step_27248 : aux_sym_2211 (auxDef_2471 R AuxStruct24.aux_sym_246) ≤ H / r + 4 * T := by
    show aux_sym_2211 R.β ≤ _
    have h1 : aux_sym_2211 (R.c - R.a) / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hlb hr0
    have := aux_sym_1514 (6 * T) (by linarith)
    linarith
  have aux_sym_4923 : aux_sym_2211 (auxDef_2471 R AuxStruct24.aux_decl_275) ≤ H + 18 * T := by
    have e : auxDef_2471 R AuxStruct24.aux_decl_275 = ((R.μ * (R.aux_sym_6682 ^ r * R.nb * R.aux_sym_6833 * R.aux_sym_2268) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      show (R.μ : 𝓞 F) * R.U * R.a₁ = _
      unfold AuxNs5907.a₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.aux_sym_6682 : 𝓞 F) ^ r * R.nb * R.aux_sym_6833)) * aux_sym_10896
    rw [e]
    have h1 := lmul ((R.μ * (R.aux_sym_6682 ^ r * R.nb * R.aux_sym_6833 * R.aux_sym_2268) : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.aux_sym_6682 ^ r * R.nb * R.aux_sym_6833 * R.aux_sym_2268)
    have := pm (R.aux_sym_6682 ^ r * R.nb * R.aux_sym_6833) R.aux_sym_2268
    have := pm (R.aux_sym_6682 ^ r * R.nb) R.aux_sym_6833
    have := pm (R.aux_sym_6682 ^ r) R.nb
    linarith
  have aux_sym_2562 : aux_sym_2211 (auxDef_2471 R AuxStruct24.aux_sym_3389) ≤ H + 18 * T := by
    have e : auxDef_2471 R AuxStruct24.aux_sym_3389 = ((R.μ * (R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.aux_sym_6833 * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      show (R.μ : 𝓞 F) * R.V * R.b₁ = _
      unfold AuxNs5907.b₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.aux_sym_6198 : 𝓞 F) ^ r * R.aux_sym_2268 * R.aux_sym_6833)) * aux_sym_8738
    rw [e]
    have h1 := lmul ((R.μ * (R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.aux_sym_6833 * R.nb) : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.aux_sym_6833 * R.nb)
    have := pm (R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.aux_sym_6833) R.nb
    have := pm (R.aux_sym_6198 ^ r * R.aux_sym_2268) R.aux_sym_6833
    have := pm (R.aux_sym_6198 ^ r) R.aux_sym_2268
    linarith
  have h_step_37478 : ∀ y : 𝓞 F, aux_sym_2211 y ≤ H + 6 * T → aux_sym_2211 ((R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y) ≤ H + 18 * T := fun y hy => by
    have e : (R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y = ((R.μ * R.M₁ : ℤ) : 𝓞 F) * y := by push_cast; ring
    rw [e]
    have h1 := lmul ((R.μ * R.M₁ : ℤ) : 𝓞 F) y
    rw [lint] at h1
    have := pm R.μ R.M₁
    linarith
  have aux_sym_966 : aux_sym_2211 (auxDef_2471 R AuxStruct24.a) ≤ H + 18 * T := h_step_37478 _ hla
  have h_step_35810 : aux_sym_2211 (auxDef_2471 R AuxStruct24.b) ≤ H + 18 * T := h_step_37478 _ hlb
  have h_step_748 : aux_sym_2211 (auxDef_2471 R AuxStruct24.c) ≤ H + 18 * T := h_step_37478 _ hlc
  have lm : aux_sym_2211 (auxDef_2471 R AuxStruct24.m) ≤ 14 * T := by
    show aux_sym_2211 ((R.μ : 𝓞 F) ^ 2) ≤ _
    rw [pow_two]
    have := lmul (R.μ : 𝓞 F) (R.μ : 𝓞 F)
    rw [lint] at this
    linarith
  have aux_sym_1047 : aux_sym_2211 (R.ζ ^ r * R.a₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ζ ^ r * R.a₂ * R.U = (R.aux_sym_2268 : 𝓞 F) * (R.a * R.ζ ^ r) := by
      linear_combination (-(R.ζ ^ r)) * aux_sym_10896
    have h1 := aux_sym_3380 (R.ζ ^ r * R.a₂) R.U hU
    rw [e] at h1
    have h2 := lmul (R.aux_sym_2268 : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left h_step_731 aux_sym_1538
    linarith
  have aux_sym_3259 : aux_sym_2211 (R.ξ ^ r * R.b₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ξ ^ r * R.b₂ * R.V = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      linear_combination (-(R.ξ ^ r)) * aux_sym_8738
    have h1 := aux_sym_3380 (R.ξ ^ r * R.b₂) R.V hV
    rw [e] at h1
    have h2 := lmul (R.nb : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left h_step_12565 aux_sym_1538
    linarith
  have h_step_19209 : aux_sym_2211 R.c₂ ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₂ * R.W = (R.aux_sym_6833 : 𝓞 F) * R.c := by linear_combination (-1 : 𝓞 F) * aux_sym_4538
    have h1 := aux_sym_3380 R.c₂ R.W hW
    rw [e] at h1
    have h2 := lmul (R.aux_sym_6833 : 𝓞 F) R.c
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left aux_sym_3329 aux_sym_1538
    linarith
  have aux_sym_642 : aux_sym_2211 R.a₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.a₁ = ((R.aux_sym_6682 ^ r * R.nb * R.aux_sym_6833 : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) := by
      unfold AuxNs5907.a₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.aux_sym_6682 ^ r * R.nb * R.aux_sym_6833 : ℤ) : 𝓞 F) (R.ζ ^ r * R.a₂)
    rw [lint] at h1
    have := pm (R.aux_sym_6682 ^ r * R.nb) R.aux_sym_6833
    have := pm (R.aux_sym_6682 ^ r) R.nb
    linarith
  have lb1 : aux_sym_2211 R.b₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.b₁ = ((R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.aux_sym_6833 : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) := by
      unfold AuxNs5907.b₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.aux_sym_6198 ^ r * R.aux_sym_2268 * R.aux_sym_6833 : ℤ) : 𝓞 F) (R.ξ ^ r * R.b₂)
    rw [lint] at h1
    have := pm (R.aux_sym_6198 ^ r * R.aux_sym_2268) R.aux_sym_6833
    have := pm (R.aux_sym_6198 ^ r) R.aux_sym_2268
    linarith
  have aux_sym_5063 : aux_sym_2211 R.c₁ ≤ (finrank ℚ F : ℝ) * H + 12 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₁ = ((R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb : ℤ) : 𝓞 F) * R.c₂ := by
      unfold AuxNs5907.c₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r * R.aux_sym_2268 * R.nb : ℤ) : 𝓞 F) R.c₂
    rw [lint] at h1
    have := pm (R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r * R.aux_sym_2268) R.nb
    have := pm (R.aux_sym_6198 ^ r * R.aux_sym_6682 ^ r) R.aux_sym_2268
    have := pm (R.aux_sym_6198 ^ r) (R.aux_sym_6682 ^ r)
    linarith
  have h_step_22931 : aux_sym_2211 R.s₀ ≤ (finrank ℚ F : ℝ) * H + 7 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := mul_le_mul_of_nonneg_left hlc aux_sym_6653
    linarith only [aux_sym_2143, h1, h_step_49502, h_step_17115]
  have aux_sym_10808 : aux_sym_2211 R.t₀ ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) := by linear_combination aux_sym_8077
    have h1 := aux_sym_3380 R.t₀ R.c hc0
    rw [e] at h1
    have h2 := aux_sym_9686 (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [lint, aux_sym_4380] at h2
    have h3 := lmul R.s₀ R.a
    have h4 : max (aux_sym_17 R.M₀) (aux_sym_2211 (R.s₀ * R.a)) ≤ aux_sym_17 R.M₀ + aux_sym_2211 (R.s₀ * R.a) :=
      max_le (by linarith [h_step_28607 (R.s₀ * R.a)]) (by linarith [aux_le_lem_8631 R.M₀])
    have h5 := mul_le_mul_of_nonneg_left hlc aux_sym_1538
    linarith
  have aux_sym_6499 : aux_sym_2211 (R.s₀ + R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 17 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := aux_sym_9686 R.s₀ R.t₀
    have h2 : max (aux_sym_2211 R.s₀) (aux_sym_2211 R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) aux_sym_10808
    linarith
  have h_step_32259 : aux_sym_2211 (auxDef_2471 R AuxStruct24.aux_sym_18) ≤ 3 * H + 21 * T := by
    show aux_sym_2211 R.φ ≤ _
    unfold AuxNs5907.φ
    have h1 := h_step_19494 R.aux_sym_692 R.a h_step_34935 hla
    have h2 := h_step_19494 R.ub (R.c - R.a) h_step_23343 hlb
    have h3 := h_step_19494 R.aux_sym_10152 R.c aux_sym_9929 hlc
    have := lmul ((∏ j, R.aux_sym_692 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1))) (∏ j, R.aux_sym_10152 j ^ (ex r j - 1))
    have := lmul (∏ j, R.aux_sym_692 j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
    linarith
  have h_step_10026 : aux_sym_2211 (auxDef_2471 R (AuxStruct24.q 0)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := by
    show aux_sym_2211 (R.t₀ * R.b₁ * R.c₁) ≤ _
    have := lmul (R.t₀ * R.b₁) R.c₁
    have := lmul R.t₀ R.b₁
    linarith
  have h_step_56096 : aux_sym_2211 (auxDef_2471 R (AuxStruct24.q 1)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show aux_sym_2211 ((R.s₀ + R.t₀) * R.a₁ * R.c₁) ≤ _
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.c₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    linarith
  have h_step_55202 : aux_sym_2211 (auxDef_2471 R (AuxStruct24.q 2)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show aux_sym_2211 (R.t₀ * R.b₁ * R.a₁ - (R.s₀ + R.t₀) * R.a₁ * R.b₁) ≤ _
    have h1 := lsub (R.t₀ * R.b₁ * R.a₁) ((R.s₀ + R.t₀) * R.a₁ * R.b₁)
    have := lmul (R.t₀ * R.b₁) R.a₁
    have := lmul R.t₀ R.b₁
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.b₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    have h2 : max (aux_sym_2211 (R.t₀ * R.b₁ * R.a₁)) (aux_sym_2211 ((R.s₀ + R.t₀) * R.a₁ * R.b₁)) ≤
        4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) (by linarith)
    linarith
  have h_step_29208 := aux_sym_6587 R.aux_sym_692 R.a h_step_34935 hla
  have lub := aux_sym_6587 R.ub (R.c - R.a) h_step_23343 hlb
  have h_step_35491 := aux_sym_6587 R.aux_sym_10152 R.c aux_sym_9929 hlc
  have h_step_5067 : H / r ≤ H := div_le_self H0 (by linarith)
  have h_step_11301 : ((auxDef_4394 (finrank ℚ F) r : ℕ) : ℝ) * L = 100 * T := by rw [hcF, hT]; ring
  refine ⟨fun x => ?_, fun x hx => ?_, ⟨?_, ?_⟩, ?_⟩
  · rcases x with i | i | ⟨v, j⟩
    · fin_cases i
      · exact le_trans h_step_36954 (by linarith)
      · exact le_trans h_step_27248 (by linarith)
      · exact le_trans aux_sym_4923 (by linarith)
      · exact le_trans aux_sym_2562 (by linarith)
      · exact le_trans aux_sym_966 (by linarith)
      · exact le_trans h_step_35810 (by linarith)
      · exact le_trans h_step_748 (by linarith)
      · exact le_trans lm (by linarith)
      · exact le_trans (aux_sym_10808 : aux_sym_2211 (auxDef_2471 R AuxStruct24.s) ≤ _) (by linarith)
      · exact le_trans (aux_sym_6499 : aux_sym_2211 (auxDef_2471 R AuxStruct24.t) ≤ _) (by linarith)
      · exact le_trans h_step_32259 (by linarith)
    · fin_cases i
      · exact le_trans h_step_10026 (by linarith)
      · exact le_trans h_step_56096 (by linarith)
      · exact le_trans h_step_55202 (by linarith)
    · fin_cases v
      · exact le_trans (h_step_29208 j : aux_sym_2211 (auxDef_2471 R (AuxStruct24.u 0 j)) ≤ _) (by linarith)
      · exact le_trans (lub j : aux_sym_2211 (auxDef_2471 R (AuxStruct24.u 1 j)) ≤ _) (by linarith)
      · exact le_trans (h_step_35491 j : aux_sym_2211 (auxDef_2471 R (AuxStruct24.u 2 j)) ≤ _) (by linarith)
  · rw [h_step_11301]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · rw [h_step_11301]; linarith
  · rw [h_step_11301]; linarith
  · rw [h_step_11301]; linarith

end aux_sym_5167.F
