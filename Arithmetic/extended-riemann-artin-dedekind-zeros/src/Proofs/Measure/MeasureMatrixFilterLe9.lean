module
public import Proofs.Measure.MeasureZmodDistNe
public import Proofs.General.LogLt4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs1163

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {κ m N : ℕ} {𝓔 : Finset (AuxStruct196 κ m → ℤ)}

theorem aux_le_lem_4284 {c : ℕ} (hc : 10 ≤ c) {sc : AuxStruct286} {g : aux_sym_6503} (hE : aux_sym_6649 c sc g) {κ m : ℕ} (hκ : 1 ≤ κ)
    (h_step_24126 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 2000 : ℝ)) :
    (m : ℝ) / (g.β * sc.T) ^ c ≤ 1 / 4 ∧ 1 ≤ (g.β * sc.T) ^ c ∧
    (m : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * aux_sym_2300 (2 * ((m : ℝ) / (g.β * sc.T) ^ c)
      + 2 * sc.τ) sc.T))) ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  set T := sc.T with h_step_53689
  have h_step_49552 : (100 : ℝ) ≤ T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  obtain ⟨⟨he, -⟩, -, -, h_step_49283, -⟩ := hE.aux_sym_7415
  have h_step_13241 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ aux_sym_9572
  have h_step_10953 : (1 : ℝ) ≤ g.β := h_step_13241.trans h_step_49283
  have h_step_45884 : T ≤ g.β * T := by nlinarith
  set ρ : ℝ := (g.β * T) ^ c with h_step_44124
  have h_step_53901 : T ^ 10 ≤ ρ := by
    calc T ^ 10 ≤ T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
      _ ≤ ρ := pow_le_pow_left₀ aux_sym_4786.le h_step_45884 c
  have h_step_36804 : 1 ≤ ρ := le_trans (one_le_pow₀ aux_sym_9572) h_step_53901
  have h_step_22640 : 0 < ρ := by linarith
  have hrp : T ^ (1 / 2000 : ℝ) ≤ T := by
    calc T ^ (1 / 2000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = T := Real.rpow_one T
  have hm1 : (m : ℝ) + 1 ≤ T ^ (1 / 2000 : ℝ) := by
    have : (m : ℝ) + 1 ≤ (κ : ℝ) * (m + 1) := by
      have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      nlinarith
    linarith
  have h_step_25893 : (m : ℝ) ≤ T := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_step_5649 : (m : ℝ) / ρ ≤ (T ^ 9)⁻¹ := by
    rw [div_le_iff₀ h_step_22640]
    calc (m : ℝ) ≤ T := h_step_25893
      _ = (T ^ 9)⁻¹ * T ^ 10 := by
        rw [show T ^ 10 = T ^ 9 * T by ring, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 9 aux_sym_4786.ne'), one_mul]
      _ ≤ (T ^ 9)⁻¹ * ρ := by gcongr
  have h_step_24940 : (T ^ 9)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ T ^ 9 := le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by norm_num))
    simpa using this
  refine ⟨h_step_5649.trans h_step_24940, h_step_36804, ?_⟩
  set t : ℝ := 2 * ((m : ℝ) / ρ) + 2 * sc.τ with h_step_40009
  have h_step_31128 : 0 < sc.τ := sc.aux_sym_3445
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have h_step_14050 : sc.e ≤ 1 / T := sc.aux_sym_2272
  have h_step_11485 : sc.τ ≤ (T ^ 8)⁻¹ := by
    have h1 : sc.τ ≤ (sc.e / T) ^ 4 := sc.fld_2523
    have h2 : sc.e / T ≤ (T ^ 2)⁻¹ := by
      rw [div_le_iff₀ aux_sym_4786]
      calc sc.e ≤ 1 / T := h_step_14050
        _ = (T ^ 2)⁻¹ * T := by field_simp
    calc sc.τ ≤ (sc.e / T) ^ 4 := h1
      _ ≤ ((T ^ 2)⁻¹) ^ 4 := by gcongr
      _ = (T ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
  have h_step_27870 : (T ^ 9)⁻¹ ≤ (T ^ 8)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have aux_sym_9449 : 0 ≤ t := by positivity
  have ht : t ≤ 4 * (T ^ 8)⁻¹ := by
    have : (m : ℝ) / ρ ≤ (T ^ 8)⁻¹ := h_step_5649.trans h_step_27870
    linarith
  have h_step_9910 : 4 * (T ^ 8)⁻¹ ≤ 1 / 2 := by
    have : (8 : ℝ) ≤ T ^ 8 := le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by norm_num))
    have h_step_21241 : (T ^ 8)⁻¹ ≤ 1 / 8 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using this
    linarith
  have hsq : √t ≤ 2 * (T ^ 4)⁻¹ := by
    rw [Real.sqrt_le_left (by positivity)]
    calc t ≤ 4 * (T ^ 8)⁻¹ := ht
      _ = (2 * (T ^ 4)⁻¹) ^ 2 := by rw [mul_pow, inv_pow, ← pow_mul]; norm_num
  have h_step_24100 : Real.binEntropy t ≤ 6 * (T ^ 4)⁻¹ := by
    have := aux_le_lem_1358 aux_sym_9449 (ht.trans h_step_9910)
    linarith
  have htT : t * T ≤ 4 * (T ^ 4)⁻¹ := by
    calc t * T ≤ 4 * (T ^ 8)⁻¹ * T := by gcongr
      _ = 4 * (T ^ 4)⁻¹ * (T ^ 3)⁻¹ := by
        rw [show T ^ 8 = T ^ 4 * T ^ 3 * T by ring]
        field_simp
      _ ≤ 4 * (T ^ 4)⁻¹ * 1 := by
        gcongr
        exact inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
      _ = 4 * (T ^ 4)⁻¹ := by ring
  have h_step_26612 : aux_sym_2300 t T ≤ 4 * (T ^ 2)⁻¹ := by
    unfold aux_sym_2300
    rw [Real.sqrt_le_left (by positivity)]
    calc Real.binEntropy t + t * T ≤ 10 * (T ^ 4)⁻¹ := by linarith
      _ ≤ (4 * (T ^ 2)⁻¹) ^ 2 := by
        rw [mul_pow, inv_pow, ← pow_mul]
        have : (0 : ℝ) ≤ (T ^ 4)⁻¹ := inv_nonneg.2 (pow_nonneg aux_sym_4786.le 4)
        norm_num
        linarith
  have h_step_28178 : sc.e ≤ (T ^ 2)⁻¹ := by
    calc sc.e ≤ (T ^ c)⁻¹ := he
      _ ≤ (T ^ 2)⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_12338 : 50 * sc.e + (20 * sc.e + 20 * aux_sym_2300 t T) ≤ 150 * (T ^ 2)⁻¹ := by linarith
  have h_step_40890 : (m : ℝ) * ((κ * (m + 1) : ℕ) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
    push_cast
    have h2 : T ^ (1 / 1000 : ℝ) = T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) := by
      rw [← Real.rpow_add aux_sym_4786]; norm_num
    rw [h2]
    have h_step_30578 : (m : ℝ) ≤ T ^ (1 / 2000 : ℝ) := by linarith
    exact mul_le_mul h_step_30578 h_step_24126 (by positivity) (by positivity)
  have hfin : T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    unfold aux_sym_7357.aux_decl_302
    rw [← h_step_53689]
    have hA : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have hB : T ^ ((1 / 3 : ℝ) ^ 5) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have h_step_6520 : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
      rw [← Real.rpow_add aux_sym_4786]; norm_num
    have hneg : T ^ (-((1 / 3 : ℝ) ^ 5)) = (T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ := Real.rpow_neg aux_sym_4786.le _
    rw [hneg]
    have hpos : 0 < T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_pos_of_pos aux_sym_4786 _
    have hX : 0 < T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) :=
      mul_pos (Real.rpow_pos_of_pos aux_sym_4786 _) (mul_pos (by norm_num) (inv_pos.2 (pow_pos aux_sym_4786 2)))
    have h_step_3555 : (150 : ℝ) ≤ T :=
      le_trans (by norm_num : (150 : ℝ) ≤ 10 ^ 3)
        ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 3 ≤ 5000)).trans hE.aux_sym_4140.1)
    rw [show (T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ = 1 / T ^ ((1 / 3 : ℝ) ^ 5) from (one_div _).symm, le_div_iff₀ hpos]
    have hc0 : (0 : ℝ) ≤ 150 * (T ^ 2)⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.2 (sq_nonneg T))
    calc T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) * T ^ ((1 / 3 : ℝ) ^ 5)
        ≤ T ^ (1 / 2 : ℝ) * (150 * (T ^ 2)⁻¹) * T ^ (1 / 2 : ℝ) := by gcongr
      _ = 150 * (T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) * (T ^ 2)⁻¹ := by ring
      _ = 150 / T := by rw [h_step_6520]; field_simp
      _ ≤ 1 := by rw [div_le_one aux_sym_4786]; exact h_step_3555
  calc (m : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * aux_sym_2300 t T)))
      = ((m : ℝ) * ((κ * (m + 1) : ℕ) : ℝ)) * (50 * sc.e + (20 * sc.e + 20 * aux_sym_2300 t T)) := by ring
    _ ≤ T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) := by
      have aux_sym_706 : 0 ≤ aux_sym_2300 t T := Real.sqrt_nonneg _
      apply mul_le_mul h_step_40890 h_step_12338 (by linarith) (Real.rpow_nonneg aux_sym_4786.le _)
    _ ≤ aux_sym_7357.aux_decl_302 sc 5 := hfin

section AuxNs5479

variable {σ : Type} [Fintype σ]

omit [Fintype σ] in
private theorem aux_le_lem_4570 {m : ℕ} (a : ℤ) (ha : |a| ≤ 2) (Z : Fin (m + 1) → ℤ) (R : ℤ)
    (aux_sym_5944 : ∀ j, |Z j| ≤ R) (l : Fin (m + 1)) : |aux_sym_8814 a Z l| ≤ (m + 1) * 4 ^ m * R := by
  have h_step_12408 : 0 ≤ R := (abs_nonneg _).trans (aux_sym_5944 0)
  have h_step_12338 : ∀ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| ≤ 4 ^ m * R := by
    intro j
    have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
    have hc : (((j : ℕ).choose l : ℕ) : ℤ) ≤ 2 ^ m := by
      have := (Nat.choose_le_two_pow (j : ℕ) l).trans (Nat.pow_le_pow_right (by norm_num) hj)
      exact_mod_cast this
    have hp : |a| ^ ((j : ℕ) - l) ≤ 2 ^ m := by
      calc |a| ^ ((j : ℕ) - l) ≤ 2 ^ ((j : ℕ) - l) := pow_le_pow_left₀ (abs_nonneg a) ha _
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc (((j : ℕ).choose l : ℕ) : ℤ) * |a| ^ ((j : ℕ) - l) * |Z j| ≤ 2 ^ m * 2 ^ m * R := by
          apply mul_le_mul (mul_le_mul hc hp (by positivity) (by positivity)) (aux_sym_5944 j) (abs_nonneg _)
            (by positivity)
      _ = 4 ^ m * R := by rw [← mul_pow]; norm_num
  have hsum : aux_sym_8814 a Z l = ∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j := by
    simp [aux_sym_8814, matrixDef_314, Matrix.mulVec, dotProduct]
  rw [hsum]
  calc |∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j|
      ≤ ∑ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (m + 1), 4 ^ m * R := Finset.sum_le_sum fun j _ => h_step_12338 j
    _ = (m + 1) * 4 ^ m * R := by simp [Finset.sum_const, Finset.card_univ]; ring

theorem exp_finset_le_of_log_lem {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) {aux_sym_2776 : ℝ}
    (hR1 : 1 ≤ aux_sym_2776) (h_step_15686 : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776)
    (h_step_24126 : (κ : ℝ) * (m + 1) * (1 + Real.log aux_sym_2776) ≤ sc.T ^ (1 / 2000 : ℝ))
    (v : AuxNs269) (aux_sym_6589 : v = some (-1) ∨ v = some (-2) ∨ v = none) (i' : ℕ) :
    ((Finset.univ.image fun x : aux_sym_8954 𝓔 N => auxDef_10052 v i' (finsetDef_400 𝓔 N x)).card : ℝ) ≤ Real.exp sc.T := by
  classical
  set R : ℕ := ⌈aux_sym_2776⌉₊ with h_step_40938
  set B : ℕ := (m + 1) * 4 ^ m * R with h_step_18648
  have aux_sym_5944 : ∀ x α, |finsetDef_400 𝓔 N x α| ≤ (R : ℤ) := by
    intro x α
    have h1 := h_step_15686 x α
    have h2 : aux_sym_2776 ≤ (R : ℝ) := Nat.le_ceil _
    have : ((|finsetDef_400 𝓔 N x α| : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h_step_1308 : ∀ x p, |auxDef_10052 v i' (finsetDef_400 𝓔 N x) p| ≤ (B : ℤ) := by
    intro x p
    have h_step_12408 : (0 : ℤ) ≤ R := by positivity
    have hB1 : (R : ℤ) ≤ B := by
      have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by
        have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
        nlinarith
      push_cast [h_step_18648]
      nlinarith
    rcases aux_sym_6589 with rfl | rfl | rfl
    · simp only [auxDef_10052, auxDef_22]
      have := aux_le_lem_4570 (m := m) (-1) (by norm_num) (fun l => finsetDef_400 𝓔 N x (p.1, l)) R
        (fun j => aux_sym_5944 x _) p.2
      push_cast [h_step_18648]; exact this
    · simp only [auxDef_10052, auxDef_22]
      have := aux_le_lem_4570 (m := m) (-2) (by norm_num) (fun l => finsetDef_400 𝓔 N x (p.1, l)) R
        (fun j => aux_sym_5944 x _) p.2
      push_cast [h_step_18648]; exact this
    · simp only [auxDef_10052, auxDef_22, Function.comp]
      exact (aux_sym_5944 x _).trans hB1
  set aux_sym_9049 := Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i'}
  have hsub : (Finset.univ.image fun x : aux_sym_8954 𝓔 N => auxDef_10052 v i' (finsetDef_400 𝓔 N x)) ⊆
      Fintype.piFinset fun _ : aux_sym_9049 => Finset.Icc (-(B : ℤ)) B := by
    intro f hf
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hf
    rw [Fintype.mem_piFinset]
    intro p
    exact Finset.mem_Icc.2 (abs_le.1 (h_step_1308 x p))
  have h_step_35103 : Fintype.card aux_sym_9049 ≤ κ * (m + 1) := by
    simp only [aux_sym_9049, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))
  have hcard : (Finset.univ.image fun x : aux_sym_8954 𝓔 N => auxDef_10052 v i' (finsetDef_400 𝓔 N x)).card ≤
      (2 * B + 1) ^ Fintype.card aux_sym_9049 := by
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
    congr 1
    omega
  set T := sc.T with h_step_53689
  have h_step_49552 : (100 : ℝ) ≤ T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_46413 : 0 ≤ Real.log aux_sym_2776 := Real.log_nonneg hR1
  have hy0 : (0 : ℝ) < 2 * B + 1 := by positivity
  have h_step_31068 : (R : ℝ) ≤ 2 * aux_sym_2776 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ aux_sym_2776)
    linarith
  have h_step_46246 : (1 : ℝ) ≤ R := by
    have : (1 : ℕ) ≤ R := Nat.one_le_iff_ne_zero.2 (by
      intro h0; have := Nat.le_ceil aux_sym_2776; rw [← h_step_40938, h0] at this; push_cast at this; linarith)
    exact_mod_cast this
  have h_step_16264 : Real.log (2 * B + 1) ≤ 5 * (m + 1) * (1 + Real.log aux_sym_2776) := by
    have hy : (2 * (B : ℝ) + 1) ≤ 6 * ((m + 1) * (4 ^ m * aux_sym_2776)) := by
      have hB : (B : ℝ) = (m + 1) * 4 ^ m * R := by push_cast [h_step_18648]; ring
      have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have hm1 : (1 : ℝ) ≤ m + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
      rw [hB]
      have aux_sym_8200 : (1 : ℝ) ≤ (m + 1) * 4 ^ m := by nlinarith
      nlinarith
    have hpos : (0 : ℝ) < (m + 1) * (4 ^ m * aux_sym_2776) := by positivity
    have aux_sym_10106 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    have hm : Real.log (m + 1) ≤ m := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m + 1); linarith
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc Real.log (2 * B + 1) ≤ Real.log (6 * ((m + 1) * (4 ^ m * aux_sym_2776))) :=
          Real.log_le_log hy0 hy
      _ = Real.log 6 + (Real.log (m + 1) + (m * Real.log 4 + Real.log aux_sym_2776)) := by
          rw [Real.log_mul (by norm_num) hpos.ne', Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ 5 + (m + (3 * m + Real.log aux_sym_2776)) := by nlinarith
      _ ≤ 5 * (m + 1) * (1 + Real.log aux_sym_2776) := by nlinarith
  have hn : (Fintype.card aux_sym_9049 : ℝ) ≤ κ * (m + 1) := by exact_mod_cast h_step_35103
  have aux_sym_4200 : ((2 * B + 1 : ℕ) : ℝ) ^ Fintype.card aux_sym_9049 = Real.exp (Fintype.card aux_sym_9049 * Real.log (2 * B + 1)) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]; push_cast; ring
  calc ((Finset.univ.image fun x : aux_sym_8954 𝓔 N => auxDef_10052 v i' (finsetDef_400 𝓔 N x)).card : ℝ)
      ≤ ((2 * B + 1 : ℕ) : ℝ) ^ Fintype.card aux_sym_9049 := by exact_mod_cast hcard
    _ = Real.exp (Fintype.card aux_sym_9049 * Real.log (2 * B + 1)) := aux_sym_4200
    _ ≤ Real.exp T := by
      apply Real.exp_le_exp.2
      have h_step_35616 : 0 ≤ Real.log (2 * B + 1) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B])
      rcases Nat.eq_zero_or_pos κ with h_step_18868 | h_step_18868
      · have : Fintype.card aux_sym_9049 = 0 := Nat.eq_zero_of_le_zero (by simpa [h_step_18868] using h_step_35103)
        rw [this]; simp; linarith
      · have h_step_9480 : (1 : ℝ) ≤ κ := by exact_mod_cast h_step_18868
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h_step_54353 : (0 : ℝ) ≤ κ * (m + 1) * (1 + Real.log aux_sym_2776) := by positivity
        have hm1 : (m : ℝ) + 1 ≤ T ^ (1   / 2000 : ℝ) := by
          have h1 : (m : ℝ) + 1 ≤ κ *     (m + 1) * (1 + Real.log aux_sym_2776) := by
            have h2 : (m : ℝ) + 1 ≤ κ     * (m + 1) := by nlinarith
            have h3 : (κ : ℝ) * (m + 1)   ≤ κ * (m + 1) * (1 + Real.log aux_sym_2776) := by
              have : (0 : ℝ) ≤ κ * (m     + 1) := by positivity
              nlinarith
            linarith
          linarith
        have h_step_6520 : T ^ (1 / 2 : ℝ) *  T ^ (1 / 2 : ℝ) = T := by
          rw [← Real.rpow_add aux_sym_4786]; norm_num
        have h_step_41619 : T ^ (1 / 4 : ℝ)    * T ^ (1 / 4 : ℝ) = T ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add aux_sym_4786]; norm_num
        have hA : T ^ (1 / 2000 : ℝ) ≤    T ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h5 : (5 : ℝ) ≤ T ^ (1 / 2    : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) aux_sym_4786.le]; linarith
        have hp0 : 0 ≤ T ^ (1 / 2000 :    ℝ) := Real.rpow_nonneg aux_sym_4786.le _
        have aux_sym_2439 : 0 ≤ T ^ (1 / 4 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
        have aux_sym_8602 : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
        have aux_sym_8200 : ((m : ℝ) + 1) * (κ * (m + 1) * (1 + Real.log aux_sym_2776)) ≤
            T ^ (1 / 2000 : ℝ) * T ^ (1   / 2000 : ℝ) := mul_le_mul hm1 h_step_24126 h_step_54353 hp0
        have h_step_47187 : T ^ (1 / 2000 :    ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) :=
          mul_le_mul hA hA hp0 aux_sym_2439
        calc (Fintype.card aux_sym_9049 : ℝ) * Real.log (2 * B + 1)
            ≤ (κ * (m + 1)) * (5 * (m     + 1) * (1 + Real.log aux_sym_2776)) :=
              mul_le_mul hn h_step_16264 h_step_35616 (by positivity)
          _ = 5 * (((m : ℝ) + 1) * (κ     * (m + 1) * (1 + Real.log aux_sym_2776))) := by ring
          _ ≤ 5 * T ^ (1 / 2 : ℝ) := by   rw [← h_step_41619]; linarith
          _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1    / 2 : ℝ) := mul_le_mul_of_nonneg_right h5 aux_sym_8602
          _ = T := h_step_6520

end AuxNs5479

end aux_sym_10207.AuxNs1163
