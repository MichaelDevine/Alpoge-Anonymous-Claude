import Proofs.General.AuxLemmas296

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.aux_sym_25
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96

theorem exp_sum_le_lem {n : ℕ} {σ : Type} [Fintype σ] (J t aux_sym_8911 : ℝ) (z : σ → ℝ)
    (aux_sym_5952 : 20 ≤ J) (aux_sym_5417 : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (h_step_26212 : aux_sym_8911 = 11 * t)
    (hz : ∀ α, t ^ 2 ≤ z α) (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * aux_sym_8911 - z α) ≤ J⁻¹ := by
  have h_step_35628 : 0 < J := by linarith
  have h_step_53267 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have aux_sym_9449 : 0 ≤ t := by linarith
  have h3 : 3 * Real.log J = Real.log (J ^ 3) := by rw [Real.log_pow]; norm_num
  have hw : Real.exp (-(3 * Real.log J)) = (J ^ 3)⁻¹ := by
    rw [Real.exp_neg, h3, Real.exp_log (by positivity)]
  have h_step_12338 : ∀ α, 2 * Real.exp (n * aux_sym_8911 - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    intro α
    rw [← hw]
    have h1 : (n : ℝ) * aux_sym_8911 - z α ≤ -(3 * Real.log J) := by
      rw [h_step_26212]
      have := hz α
      nlinarith [mul_nonneg aux_sym_9449 (sub_nonneg.2 ht)]
    have := Real.exp_le_exp.mpr h1
    linarith
  have hc0 : (0 : ℝ) ≤ 2 * (J ^ 3)⁻¹ := by positivity
  calc ∑ α, 2 * Real.exp (n * aux_sym_8911 - z α) ≤ ∑ _α : σ, 2 * (J ^ 3)⁻¹ :=
        Finset.sum_le_sum fun α _ => h_step_12338 α
    _ = (Fintype.card σ : ℝ) * (2 * (J ^ 3)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ J * (2 * (J ^ 3)⁻¹) := mul_le_mul_of_nonneg_right hcard hc0
    _ = 2 / J * J⁻¹ := by field_simp <;> ring
    _ ≤ 1 * J⁻¹ := by
        have : 2 / J ≤ 1 := by rw [div_le_one h_step_35628]; linarith
        exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 h_step_35628.le)
    _ = J⁻¹ := one_mul _

theorem aux_lem_9329 (hR : auxDef_8072) : cardDef_141 := by
  obtain ⟨h_step_45528, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π hN hB hC hz hcard
  have h := h_step_45528 S Z z π hC
  have hs := exp_sum_le_lem (n := n) J t S.aux_sym_8911 z hB.aux_sym_1946 hB.aux_sym_1586 hB.fld_360.2.1 hN.aux_sym_8911 hz hcard
  unfold AuxStruct302 AuxNs1460.AuxNs6603 at h ⊢
  obtain ⟨B, hBc, hq⟩ := h
  refine ⟨B, hBc, fun P hP h_step_55255 => ?_⟩
  obtain ⟨E, aux_sym_4735, aux_sym_2947⟩ := hq P hP h_step_55255
  exact ⟨E, aux_sym_4735, aux_sym_2947.trans (by linarith)⟩

theorem aux_lem_16752 : auxDef_4030 := fun _ _ hR => aux_lem_9329 hR

theorem tol (J : ℝ) (aux_sym_5952 : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have h_step_35628 : 0 < J := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = J ^ (-1 / 6 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.rpow_nonneg h_step_35628.le _
  have aux_sym_5406 : ∀ k : ℕ, s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    intro k; rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul h_step_35628.le]
  have aux_sym_10106 : s ^ 6 = J⁻¹ := by
    rw [aux_sym_5406, show (-1 / 6 * ((6 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by
    rw [aux_sym_5406, show (-1 / 6 * ((2 : ℕ) : ℝ)) = -1 / 3 by norm_num]
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by
    rw [aux_sym_5406, show (-1 / 6 * ((3 : ℕ) : ℝ)) = -1 / 2 by norm_num]
  have hJi : J⁻¹ ≤ 1 / 64 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) aux_sym_5952
  have h_step_6520 : s ≤ 1 / 2 := by
    by_contra h
    push_neg at h
    have : (1 / 2 : ℝ) ^ 6 < s ^ 6 := by gcongr
    rw [aux_sym_10106] at this
    norm_num at this
    linarith
  have h_step_43846 : J⁻¹ ^ 4 = s ^ 2 * s ^ 22 := by rw [← aux_sym_10106, ← pow_mul, ← pow_add]
  have h_step_11716 : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans h_step_6520
  rw [← h2, ← h3, h_step_43846]
  have aux_sym_4074 : 0 ≤ s ^ 2 := by positivity
  constructor
  · have e : s ^ 3 = s ^ 2 * s := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h_step_11716 aux_sym_4074, mul_le_mul_of_nonneg_left h_step_6520 aux_sym_4074]
  · nlinarith [mul_le_mul_of_nonneg_left h_step_6520 hs0]

theorem card_sum_eq_of_nnreal_lem {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ]
    [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    aux_sym_9582 S z a = (1 + S.hL) * ∑ α, aux_sym_127 n S.κ (fun j => a (α, j)) * z α + S.aux_sym_10696 * ∑ x, (a x : ℝ) +
      Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2) := by
  unfold aux_sym_9582
  congr 1
  simp only [AuxNs1028.aux_sym_127, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sum_lem_234 {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, aux_sym_127 n κ (fun j => a (α, j)) * z α = ∑ x : σ × Fin n,
        (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [AuxNs1028.aux_sym_127, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

set_option maxHeartbeats 1600000 in
theorem aux_lem_2579 (hW : auxDef_8241) (hR : auxDef_8072) : nnrealCardSumDef_3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_44574⟩ := hW
  obtain ⟨-, -, -, -, -, -, -, -, h_step_8498, -, h_step_9608, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, aux_sym_6778, h_step_26612⟩ := h_step_44574 S b C J t hN hB
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_step_31399 := hB.fld_360.2.1
  have h_step_32704 : 20 ≤ t := by linarith
  have aux_sym_799 : 1 ≤ t := by linarith
  have aux_sym_9449 : 0 ≤ t := by linarith
  have hnt : (n : ℝ) ≤ t := by linarith
  have hb20 : 20 ≤ b := hB.fld_723
  have h_step_41093 : t ^ (10 * (b + 30)) ≤ J := hB.fld_24
  have htJ : t ^ 2 ≤ J := (pow_le_pow_right₀ aux_sym_799 (by omega)).trans h_step_41093
  have h_step_1278 : 400 ≤ J := by nlinarith
  have h_step_35628 : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hax : ∀ x, (a x : ℝ) ≤ t ^ 3 := fun x =>
    (Finset.single_le_sum (f := fun y => (a y : ℝ)) (fun y _ => (a y).2)
        (Finset.mem_univ x)).trans ha
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  have hK0 : (0 : ℝ) ≤ Fintype.card (σ × Fin n) := Nat.cast_nonneg _
  have h_step_17426 : (0 : ℝ) ≤ t ^ b := by positivity
  have aux_sym_9303 : t ^ b ≤ (S.lam : ℝ) := by rw [hN.lam]; exact Nat.le_ceil _
  have hL2 : (S.lam : ℝ) ≤ t ^ b + 1 := by rw [hN.lam]; exact (Nat.ceil_lt_add_one h_step_17426).le
  have h_step_14704 : (0 : ℝ) ≤ S.lam := S.lam.2
  have h_step_4192 : 1 ≤ t ^ b := one_le_pow₀ aux_sym_799
  obtain ⟨h_step_51520, h_step_12090⟩ := tol J (by linarith)
  have hp0 : 0 ≤ J ^ (-1 / 3 : ℝ) := Real.rpow_nonneg h_step_35628.le _
  have aux_sym_8602 : 0 ≤ J ^ (-1 / 2 : ℝ) := Real.rpow_nonneg h_step_35628.le _
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ aux_sym_8602
  have hz' : ∀ α, z α ∈ S.sizes ∧ AuxNs302 (Z α) (z α) (max π 0) := fun α =>
    ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩
  have aux_sym_2439 : 0 ≤ S.fld_15 + max π 0 + J ^ (-1 / 3 : ℝ) := by
    have := hN.fld_15.1; have := le_max_right π 0; linarith
  have aux_sym_1386 : S.fld_15 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) := by
    have := hN.fld_15.2; linarith
  have h_step_19629 : S.fld_15 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by linarith
  have hρ := hN.aux_sym_4694
  have hr : ∀ x, ⌈(a x : ℝ) * S.aux_sym_4694⌉₊ + 1 ≤ ⌈t ^ 3 * (S.aux_sym_4694 : ℝ)⌉₊ + 1 := fun x =>
    Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right (hax x) (Nat.cast_nonneg _))) 1
  have hrR : ((⌈t ^ 3 * (S.aux_sym_4694 : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ t ^ (b + 8) + 2 := by
    have h1 := Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg aux_sym_9449 3) (Nat.cast_nonneg S.aux_sym_4694))
    have h2 : t ^ 3 * (S.aux_sym_4694 : ℝ) ≤ t ^ (b + 8) := by
      calc t ^ 3 * (S.aux_sym_4694 : ℝ) ≤ t ^ 3 * t ^ (b + 5) := mul_le_mul_of_nonneg_left hρ (by positivity)
        _ = t ^ (b + 8) := by ring
    push_cast
    linarith
  have hKr : (((Fintype.card (σ × Fin n)) * (⌈t ^ 3 * (S.aux_sym_4694 : ℝ)⌉₊ + 1) : ℕ) : ℝ) ≤
      t ^ (b + 16) := by
    rw [Nat.cast_mul]
    have h1 : (Fintype.card (σ × Fin n) : ℝ) * ((⌈t ^ 3 * (S.aux_sym_4694 : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤
        t ^ 7 * (t ^ (b + 8) + 2) :=
      mul_le_mul hK hrR (Nat.cast_nonneg _) (by positivity)
    have e1 : t ^ 7 * (t ^ (b + 8) + 2) = t ^ (b + 15) + 2 * t ^ 7 := by ring
    have e2 : t ^ (b + 16) = t * t ^ (b + 15) := by ring
    have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ aux_sym_799 (by omega)
    have hpos : 0 ≤ t ^ (b + 15) := by positivity
    nlinarith
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    calc (t ^ (b + 16)) ^ 4 = t ^ (4 * b + 64) := by ring
      _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ aux_sym_799 (by omega)
      _ ≤ J := h_step_41093
  have aux_sym_8993 : t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
    calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
      _ = J ^ (1 / 4 : ℝ) := by norm_num
  have h_step_51115 : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.aux_sym_4694 : ℝ)⌉₊ + 1) ≤ S.aux_sym_4644 := by
    rw [hN.aux_sym_4644]; exact Nat.le_floor (hKr.trans aux_sym_8993)
  have h_step_2108 : (S.aux_sym_4644 : ℝ) ^ 2 ≤ J := by
    have h1 : (S.aux_sym_4644 : ℝ) ≤ J ^ (1 / 4 : ℝ) := by
      rw [hN.aux_sym_4644]; exact Nat.floor_le (Real.rpow_nonneg h_step_35628.le _)
    have h2 : (J ^ (1 / 4 : ℝ)) ^ 4 = J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_35628.le]; norm_num
    have h3 : (1 : ℝ) ≤ S.aux_sym_4644 := by exact_mod_cast S.one_le
    calc (S.aux_sym_4644 : ℝ) ^ 2 ≤ (S.aux_sym_4644 : ℝ) ^ 4 := pow_le_pow_right₀ h3 (by norm_num)
      _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
      _ = J := h2
  obtain ⟨y, aux_sym_7634, h_step_20368, hD, h_step_10557⟩ := h_step_8498 S Z z (max π 0) (J ^ (-1 / 3 : ℝ)) a _ hz' hr h_step_51115 h_step_19629
  have h_step_946 : S.hL = 3 / √t := hN.hL
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have h_step_27875 : 0 < √t := by linarith
  have h3s : 3 / √t ≤ 1 := (div_le_one h_step_27875).2 hsq
  have h_step_39953 : 0 ≤ 3 / √t := by positivity
  have h_step_18868 := S.fld_2906
  have hκ : S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2 := hN.aux_sym_10288.2.1.trans hN.aux_sym_10288.2.2.2
  set L : ℝ := (S.lam : ℝ) with h_step_47527
  set M : ℝ := ∑ α, aux_sym_127 n S.κ (fun j => a (α, j)) * z α with h_step_20107
  have hsplit := card_sum_eq_of_nnreal_lem S z a
  rw [← h_step_20107, h_step_946] at hsplit
  have hX : t ^ 26 ≤ L ^ 2 / t ^ 14 := by
    rw [le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ (t ^ b) ^ 2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ aux_sym_799 hb20) 2
      _ ≤ L ^ 2 := pow_le_pow_left₀ h_step_17426 aux_sym_9303 2
  have h_step_4123 : S.aux_sym_10696 * ∑ x, (a x : ℝ) ≤ L ^ 2 / t ^ 14 * J := by
    calc S.aux_sym_10696 * ∑ x, (a x : ℝ) ≤ L ^ 2 * J / t ^ 17 * t ^ 3 :=
          mul_le_mul hN.aux_sym_10696.2 ha ha0 (by positivity)
      _ = L ^ 2 / t ^ 14 * J := by field_simp <;> ring
  have hc : (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2) ≤ 2 * t ^ 9 * J := by
    have h1 : 2 * S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2 ≤ 2 * t ^ 2 * J := by
      have h_step_12408 : (0 : ℝ) ≤ (S.aux_sym_4644 : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hN.c₀ h_step_12408
      have := mul_le_mul_of_nonneg_left h_step_2108 (sq_nonneg t)
      linarith
    calc (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2)
        ≤ (Fintype.card (σ × Fin n) : ℝ) * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have h_step_41736 : S.aux_sym_10696 * ∑ x, (a x : ℝ) + (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2)
      ≤ L ^ 2 * J / t ^ 13 := by
    have e : L ^ 2 * J / t ^ 13 = L ^ 2 / t ^ 14 * t * J := by field_simp <;> ring
    rw [e]
    have h_step_256 : t ^ 9 ≤ t ^ 26 := pow_le_pow_right₀ aux_sym_799 (by norm_num)
    have h_step_54353 : 0 ≤ L ^ 2 / t ^ 14 := by positivity
    have : 2 * t ^ 9 ≤ L ^ 2 / t ^ 14 * (t - 1) := by
      have hA : t ^ 26 * 19 ≤ t ^ 26 * (t - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hB' := mul_le_mul_of_nonneg_right hX (by linarith : (0 : ℝ) ≤ t - 1)
      have : (0 : ℝ) ≤ t ^ 9 := by positivity
      linarith
    have h_step_45809 := mul_le_mul_of_nonneg_right this h_step_35628.le
    have e2 : L ^ 2 / t ^ 14 * (t - 1) * J = L ^ 2 / t ^ 14 * t * J - L ^ 2 / t ^ 14 * J := by ring
    have aux_sym_7858 : 2 * t ^ 9 * J = 2 * t ^ 9 * J := rfl
    linarith
  have h_step_29708 : aux_sym_9582 S z a ≤ (1 + 3 / √t) * M + L ^ 2 * J / t ^ 13 := by
    rw [hsplit]; linarith
  have hMb : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [h_step_20107, sum_lem_234]
    have h_step_12338 : ∀ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1) ≤
        (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
      intro x
      have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
        have : (x.2 : ℕ) + 1 ≤ n := x.2.isLt
        have : (((x.2 : ℕ) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this; linarith
      have hzx := hN.sizes _ (hz x.1).1
      have h_step_18726 : 0 ≤ z x.1 := (sq_nonneg t).trans hzx.1
      apply mul_le_mul_of_nonneg_left _ (a x).2
      apply mul_le_mul _ hzx.2 h_step_18726 (by positivity)
      exact mul_le_mul hj hκ h_step_18868 aux_sym_9449
    calc ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1)
        ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) :=
            Finset.sum_le_sum fun x _ => h_step_12338 x
      _ = (∑ x, (a x : ℝ)) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by rw [Finset.sum_mul]
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := mul_le_mul_of_nonneg_right ha (by positivity)
  have h_step_50226 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by
    have := pow_le_pow_left₀ h_step_14704 (by linarith : L ≤ 2 * t ^ b) 2
    linarith [show (2 * t ^ b) ^ 2 = 4 * (t ^ b) ^ 2 by ring]
  have hJ2 : t ^ (2 * b + 7) ≤ J := (pow_le_pow_right₀ aux_sym_799 (by omega)).trans h_step_41093
  have h_step_8656 : aux_sym_9582 S z a ≤ J ^ 3 / 2 := by
    have h1 : (1 + 3 / √t) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) := by
      calc (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_left hMb (by linarith)
        _ ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ aux_sym_799)
    have h3 : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J ≤ t ^ (2 * b + 7) * J := by
      have e : t ^ (2 * b + 7) = (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by ring
      have aux_sym_393 : 8000 ≤ t ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) h_step_32704 3
        norm_num at this; linarith
      have aux_sym_4785 : 1 ≤ t ^ 4 := one_le_pow₀ aux_sym_799
      have hA : 0 ≤ (t ^ b) ^ 2 * t ^ 4 := by positivity
      rw [e]
      have : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J =
          (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
      rw [this]
      have h_step_27117 : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) :=
        mul_le_mul_of_nonneg_left h_step_50226 (by positivity)
      have : (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) ≤ (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by
        have aux_sym_1323 := mul_le_mul_of_nonneg_left aux_sym_4785 (sq_nonneg (t ^ b))
        have aux_sym_1492 := mul_le_mul_of_nonneg_right aux_sym_393 hA
        linarith
      have := mul_le_mul_of_nonneg_right (h_step_27117.trans this) h_step_35628.le
      linarith
    have h4 : t ^ (2 * b + 7) * J ≤ J * J := mul_le_mul_of_nonneg_right hJ2 h_step_35628.le
    have h5 : J * J ≤ J ^ 3 / 2 := by
      have := mul_le_mul_of_nonneg_left h_step_1278 (mul_self_nonneg J)
      nlinarith [mul_self_nonneg J]
    linarith
  refine ⟨y, aux_sym_7634, h_step_20368.mono (Nat.le_floor hKr), ⟨aux_sym_7634, h_step_20368.mono h_step_51115, ?_⟩, hD.trans h_step_29708, ?_⟩
  · rw [hN.aux_sym_9049]; have : (0 : ℝ) ≤ J ^ 3 := by positivity
    linarith
  · refine h_step_9608 S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ h_step_10557 ?_ le_rfl ?_
    ·
      have hf := h_step_26612 _ aux_sym_2439 aux_sym_1386
      have h_step_47537 := hN.eL
      have h_step_200 : S.aux_sym_79 ≤ 3 := by
        have : J ^ (-7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
            (by norm_num)
        linarith
      have h_step_24722 : (Fintype.card (σ × Fin n) : ℝ) * (2 + S.aux_sym_79) ≤ 5 * t ^ 7 := by
        calc (Fintype.card (σ × Fin n) : ℝ) * (2 + S.aux_sym_79) ≤ (Fintype.card (σ × Fin n) : ℝ) * 5 :=
              mul_le_mul_of_nonneg_left (by linarith) hK0
          _ ≤ t ^ 7 * 5 := mul_le_mul_of_nonneg_right hK (by norm_num)
          _ = 5 * t ^ 7 := by ring
      have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
        have e : 1 / t ^ 5 + 1 / t ^ 6 = 1 / t ^ 4 * (1 / t + 1 / t ^ 2) := by field_simp <;> ring
        rw [e]
        have : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) h_step_32704
        have : 1 / t ^ 2 ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        have : 0 ≤ 1 / t ^ 4 := by positivity
        have := mul_le_mul_of_nonneg_left (by linarith : 1 / t + 1 / t ^ 2 ≤ 1) this
        linarith
      have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        have : t ^ 12 ≤ t ^ b := pow_le_pow_right₀ aux_sym_799 (by omega)
        have e : 5 * t ^ 7 * t ^ 4 = 5 * t ^ 11 := by ring
        have e2 : t ^ 12 = t * t ^ 11 := by ring
        have : 0 ≤ t ^ 11 := by positivity
        have := mul_le_mul_of_nonneg_right h_step_32704 this
        linarith
      set aux_sym_8460 : ℝ := ∑ x, (a x : ℝ) with h_step_49188
      calc aux_sym_8460 * (S.eL + S.aux_sym_2300 (S.fld_15 + max π 0 + J ^ (-1 / 3 : ℝ))) +
            (Fintype.card (σ × Fin n) : ℝ) * (2 + S.aux_sym_79)
          ≤ aux_sym_8460 * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
            add_le_add (mul_le_mul_of_nonneg_left (add_le_add h_step_47537 hf) ha0) h_step_24722
        _ = 4 * aux_sym_8460 * L / t ^ 3 + aux_sym_8460 * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
        _ ≤ 4 * aux_sym_8460 * L / t ^ 3 + aux_sym_8460 * L * (1 / t ^ 4) + L / t ^ 4 :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg ha0 h_step_14704))) h2
        _ = L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + aux_sym_8460) / t ^ 4) := by
            rw [← Finset.sum_div, ← h_step_49188]; ring
    ·
      rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
      have : 0 ≤ J ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right h_step_8656 this
      linarith

theorem aux_lem_31599 : auxDef_12096 := fun _ hW hR => aux_lem_2579 hW hR

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.aux_sym_25
