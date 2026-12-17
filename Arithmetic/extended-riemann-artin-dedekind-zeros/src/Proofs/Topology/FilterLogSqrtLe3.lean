module
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Topology.FilterExpLogLe4


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs6768

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.Filter aux_sym_10207.AuxNs829

open Classical

theorem sqrt_le_lem_67 {C₀ A Θ t x o : ℝ} {r M c N : ℕ} (hC₀ : 1 ≤ C₀) (hΘ : 100 ≤ Θ) (h_step_41210 : Θ ^ c ≤ t)
    (hxc : x ^ c ≤ t) (hr : (r : ℝ) ≤ x + 1) (h_step_6475 : 0 ≤ o) (ho : o ≤ t ^ (-(6 / 10 : ℝ)))
    (hM : 1 ≤ (M : ℝ)) (h_step_8919 : 40 ≤ c) (h_step_54585 : 20 * A ≤ c) (hN : 200 * (4 * C₀ + 1) ≤ N) (h_step_7475 : 40 * N ≤ c) :
    C₀ * r ^ 2 * o + t ^ (-(9 / 10 : ℝ)) ≤ Θ ^ (-A) * Real.sqrt M / 200 := by
  have hc0 : 0 < c := by omega
  have h_step_36657 : 1 ≤ Θ := by linarith
  have aux_sym_799 : 1 ≤ t := le_trans (one_le_pow₀ h_step_36657) h_step_41210
  have aux_sym_9449 : 0 ≤ t := by linarith
  set b : ℝ := t ^ ((1 : ℝ) / 40) with hb
  have aux_sym_6233 : ∀ k : ℕ, b ^ k = t ^ ((k : ℝ) / 40) := by
    intro k
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_9449]
    congr 1
    ring
  have hb1 : 1 ≤ b := Real.one_le_rpow aux_sym_799 (by norm_num)
  have aux_sym_989 : 0 < b := by linarith
  have aux_sym_8993 : t = b ^ 40 := by rw [aux_sym_6233]; norm_num
  have h_step_20824 : 200 * (4 * C₀ + 1) ≤ b := by
    have h1 : ((100 : ℝ) ^ N) ^ 40 ≤ b ^ 40 := by
      rw [← aux_sym_8993, ← pow_mul]
      calc (100 : ℝ) ^ (N * 40) ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
        _ ≤ t := h_step_41210
    have h2 : (100 : ℝ) ^ N ≤ b := le_of_pow_le_pow_left₀ (by norm_num) aux_sym_989.le h1
    have h3 : (1 : ℝ) + N * 99 ≤ (1 + 99) ^ N := one_add_mul_le_pow (by norm_num) N
    norm_num at h3
    have h4 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hxb : x ≤ b := by
    by_contra hlt
    push_neg at hlt
    have h1 : b ^ c < x ^ c := pow_lt_pow_left₀ hlt aux_sym_989.le (by omega)
    have h2 : b ^ 40 ≤ b ^ c := pow_le_pow_right₀ hb1 h_step_8919
    linarith
  have aux_sym_4352 : (r : ℝ) ^ 2 ≤ 4 * b ^ 2 := by
    have h1 : (r : ℝ) ≤ 2 * b := by linarith
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have ho' : o ≤ (b ^ 24)⁻¹ := by
    rw [aux_sym_6233, ← Real.rpow_neg aux_sym_9449]
    convert ho using 2
    norm_num
  have h_step_56085 : t ^ (-(9 / 10 : ℝ)) = (b ^ 36)⁻¹ := by
    rw [aux_sym_6233, ← Real.rpow_neg aux_sym_9449]
    norm_num
  have h_step_28641 : (b ^ 2)⁻¹ ≤ Θ ^ (-A) := by
    rcases le_or_gt A 0 with hA | hA
    · have h1 : 1 ≤ Θ ^ (-A) := Real.one_le_rpow h_step_36657 (by linarith)
      have h2 : (b ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb1)
      linarith
    · rw [Real.rpow_neg (by linarith)]
      apply inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
      have hcpos : (0 : ℝ) < c := by exact_mod_cast hc0
      calc Θ ^ A = (Θ ^ c) ^ (A / c) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            congr 1
            field_simp
        _ ≤ t ^ (A / c) := Real.rpow_le_rpow (by positivity) h_step_41210 (by positivity)
        _ ≤ t ^ (((2 : ℕ) : ℝ) / 40) := by
            apply Real.rpow_le_rpow_of_exponent_le aux_sym_799
            rw [div_le_iff₀ hcpos]
            push_cast
            linarith
        _ = b ^ 2 := (aux_sym_6233 2).symm
  have h_step_35520 : 1 ≤ Real.sqrt M := by
    have h1 := Real.sqrt_le_sqrt hM
    rwa [Real.sqrt_one] at h1
  set u : ℝ := b⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 aux_sym_989
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hbu : b * u = 1 := mul_inv_cancel₀ aux_sym_989.ne'
  have h_step_27856 : (4 * C₀ + 1) * u ≤ 1 / 200 := by
    have h1 : 200 * (4 * C₀ + 1) * u ≤ b * u := mul_le_mul_of_nonneg_right h_step_20824 hu0.le
    rw [hbu] at h1
    linarith
  have h_step_26119 : (b ^ 24)⁻¹ = u ^ 24 := by rw [hu, inv_pow]
  have h_step_14628 : (b ^ 36)⁻¹ = u ^ 36 := by rw [hu, inv_pow]
  have e2 : (b ^ 2)⁻¹ = u ^ 2 := by rw [hu, inv_pow]
  have h_step_45669 : b ^ 2 * u ^ 24 = u ^ 22 := by
    have h1 : b ^ 2 * u ^ 24 = (b * u) ^ 2 * u ^ 22 := by ring
    rw [h1, hbu]
    ring
  have h_step_11716 : u ^ 22 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_step_48463 : u ^ 36 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_step_35525 : 0 ≤ C₀ := by linarith
  have h_step_19312 : o ≤ u ^ 24 := h_step_26119 ▸ ho'
  have L1 : C₀ * r ^ 2 * o ≤ 4 * C₀ * u ^ 22 := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_4352 h_step_35525) h_step_19312 h_step_6475 (by positivity)
    calc C₀ * r ^ 2 * o ≤ C₀ * (4 * b ^ 2) * u ^ 24 := h1
      _ = 4 * C₀ * (b ^ 2 * u ^ 24) := by ring
      _ = 4 * C₀ * u ^ 22 := by rw [h_step_45669]
  have aux_sym_6736 : u ^ 2 / 200 ≤ Θ ^ (-A) * Real.sqrt M / 200 := by
    have h_step_23845 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
    have h1 : u ^ 2 ≤ Θ ^ (-A) * Real.sqrt M := by
      rw [← e2]
      calc (b ^ 2)⁻¹ ≤ Θ ^ (-A) := h_step_28641
        _ = Θ ^ (-A) * 1 := (mul_one _).symm
        _ ≤ Θ ^ (-A) * Real.sqrt M := mul_le_mul_of_nonneg_left h_step_35520 h_step_23845
    linarith
  rw [h_step_56085, h_step_14628]
  have h3 : 4 * C₀ * u ^ 22 ≤ 4 * C₀ * u ^ 3 := mul_le_mul_of_nonneg_left h_step_11716 (by linarith)
  have h4 : (4 * C₀ + 1) * u ^ 3 = u ^ 2 * ((4 * C₀ + 1) * u) := by ring
  have h5 : u ^ 2 * ((4 * C₀ + 1) * u) ≤ u ^ 2 * (1 / 200) := mul_le_mul_of_nonneg_left h_step_27856 (by positivity)
  nlinarith

theorem log_sqrt_le_lem_82 (hH : expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (aux_sym_491 : ℕ) (D R o ε U δ : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → expDef_21 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ aux_sym_491 →
    (aux_sym_491 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    aux_sym_7357.auxDef_12108 sc →
    ∀ S : AuxStruct309 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.AuxNs3805 sc Q₁ ((aux_sym_2427.aux_decl_583 (g a)).aux_sym_3831 h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ v : AuxNs269, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (nnrealDef_57 r S.st.y)))
        ((aux_sym_491 : ℝ) / ((Real.toNNReal (2 / 5 * h)) : ℝ)) (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨C₀, h_step_41454, hC₀⟩ := aux_sym_10207.AuxNs259.AuxNs6601.log_le_lem_348
  refine ⟨C₀, fun C hC A => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hC₀ C hC ce
  refine ⟨max (max c₁ 40) (max ⌈20 * A⌉₊ (40 * ⌈200 * (4 * C₀ + 1)⌉₊)), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ aux_sym_491 D R o ε U δ hS hSt hr1 hrm hmn hD h_step_25833 h_step_21851 hq' hlq hY h_step_44942 h_step_33915
    hε0 aux_sym_3785 hD0 h_step_39816 hR1 aux_sym_8036 h_step_6475 ho hδ aux_sym_8118 aux_sym_3777 h_step_50137 S Q₀ Q₁ _ _ h1 h2 h3 h4 h5 aux_sym_10106 J R' h_step_17547 h_step_3500 v aux_sym_6589
  have aux_sym_4786 : 0 ≤ sc.T := le_trans (by positivity) h_step_50137.1
  have hU : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h7 := Real.rpow_nonneg aux_sym_4786 (1 / 1000 : ℝ)
    linarith
  have aux_sym_7472 := hc₁ c (by omega) Θ B x w sc h η m r σ₀ g q q' aux_sym_491 D R o ε U δ hS hSt hr1 hrm hmn hD hq' hlq h_step_44942 h_step_33915
    hD0 h_step_39816 hR1 aux_sym_8036 h_step_6475 ho hδ hU S v
  have hh : 0 ≤ 2 / 5 * h := by
    have h7 : 0 ≤ sc.T ^ c := by positivity
    have h_step_21241 := hS.fld_2143
    linarith
  rw [Real.coe_toNNReal _ hh]
  have hx1 : 1 < ⌈x⌉₊ := by
    have h7 := hSt.fld_2754
    have h_step_21241 := hS.aux_sym_9024
    omega
  have hx : (1 : ℝ) < x := by exact_mod_cast Nat.lt_ceil.1 hx1
  have hr : (r : ℝ) ≤ x + 1 := by
    have h7 : (r : ℝ) ≤ m := by exact_mod_cast hrm
    have h_step_21241 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hS.aux_sym_9024
    have h_step_256 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    linarith
  have hM : 1 ≤ (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) := by
    haveI := aux_sym_8036
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (σ₀ × Fin (r + 1)))
  have h_step_54585 : 20 * A ≤ c := by
    have h7 := Nat.le_ceil (20 * A)
    have h_step_21241 : (⌈20 * A⌉₊ : ℝ) ≤ c := by exact_mod_cast (by omega : ⌈20 * A⌉₊ ≤ c)
    linarith
  have h_step_1806 := sqrt_le_lem_67 (C₀ := C₀) (A := A) (N := ⌈200 * (4 * C₀ + 1)⌉₊) h_step_41454 hSt.ge hSt.pow_le hS.aux_sym_5686 hr
    h_step_6475 ho hM (by omega) h_step_54585 (Nat.le_ceil _) (by omega)
  exact fun X hX => (aux_sym_7472 X hX).imp fun _ hu => ⟨hu.1, hu.2.trans h_step_1806⟩

end aux_sym_10207.AuxNs259.AuxNs6768
