module
public import Proofs.Measure.MeasurableMeasureIntegral66

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma aux_le_lem_4409 (M : ℕ) (hM : 0 < M) (r : ℤ) (a : ℝ) :
    ∃ n : ℤ, n ≡ r [ZMOD M] ∧ a ≤ n ∧ (n : ℝ) < a + M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have ht : (M : ℝ) * ((a - r) / M) = a - r := by field_simp
  refine ⟨r + M * ⌈(a - r) / M⌉, ?_, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨-⌈(a - r) / M⌉, by ring⟩
  · have h := mul_le_mul_of_nonneg_left (Int.le_ceil ((a - r) / M)) hM'.le
    push_cast
    linarith
  · have h := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((a - r) / M)) hM'
    push_cast
    linarith

theorem aux_lem_6047 : cardDef_6 := by
  intro M τ c₀ d₀ hM hy1 hy2
  set x := τ.re with hx
  set y := τ.im with hy
  have h_step_52482 : 0 < M := hM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hy0 : 0 < y := by linarith
  choose base hbase using aux_le_lem_4409 M h_step_52482
  set u := Real.sqrt (16 * M / y) with hu
  set v := Real.sqrt (16 * M * y) with aux_sym_6589
  set P := ⌊u⌋₊ with hP
  set Q := ⌊v⌋₊ with hQ
  have hu0 : 0 ≤ 16 * (M : ℝ) / y := by positivity
  have aux_sym_10642 : 0 ≤ 16 * (M : ℝ) * y := by positivity
  have h_step_22072 : u ^ 2 = 16 * M / y := Real.sq_sqrt hu0
  have h_step_51869 : v ^ 2 = 16 * M * y := Real.sq_sqrt aux_sym_10642
  have hu2 : 2 ≤ u := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hy0]; nlinarith)
  have aux_sym_3543 : 2 ≤ v := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have huv : u * v = 16 * M := by
    have h : (u * v) ^ 2 = (16 * M) ^ 2 := by
      rw [mul_pow, h_step_22072, h_step_51869]
      field_simp
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h
  have h_step_32599 : (P : ℝ) ≤ u := Nat.floor_le (Real.sqrt_nonneg _)
  have h_step_40344 : (Q : ℝ) ≤ v := Nat.floor_le (Real.sqrt_nonneg _)
  have h_step_16736 : (2 : ℝ) ≤ P := by exact_mod_cast Nat.le_floor (by exact_mod_cast hu2)
  have h_step_55171 : (2 : ℝ) ≤ Q := by exact_mod_cast Nat.le_floor (by exact_mod_cast aux_sym_3543)
  have h_step_51991 : u < P + 1 := Nat.lt_floor_add_one u
  have h_step_14988 : v < Q + 1 := Nat.lt_floor_add_one v
  have h_step_22366 : (P : ℝ) ^ 2 * y ≤ 16 * M := by
    have h : (P : ℝ) ^ 2 ≤ 16 * M / y := by rw [← h_step_22072]; gcongr
    rwa [le_div_iff₀ hy0] at h
  have h_step_29266 : (Q : ℝ) ^ 2 ≤ 16 * M * y := by rw [← h_step_51869]; gcongr
  have hPQ : 2 * M + 1 ≤ P * Q := by
    have h_step_34867 : 2 * u ≤ 3 * P := by linarith
    have h_step_44104 : 2 * v ≤ 3 * Q := by linarith
    have h_step_256 : (2 * u) * (2 * v) ≤ (3 * P) * (3 * Q) :=
      mul_le_mul h_step_34867 h_step_44104 (by linarith) (by positivity)
    have : (2 * M + 1 : ℝ) ≤ P * Q := by nlinarith
    exact_mod_cast this
  set c : ℕ → ℤ := fun j => base c₀ (-((M : ℝ) * P) / 2) + M * j with hc
  set g : ℕ × ℕ → ℤ × ℤ := fun p =>
    (c p.1, base d₀ (-((c p.1 : ℝ) * x) - M * Q / 2) + M * p.2) with hg
  have h_step_12873 : (M : ℤ) ≠ 0 := by exact_mod_cast h_step_52482.ne'
  have hginj : Function.Injective g := by
    rintro ⟨j, k⟩ ⟨j', k'⟩ h
    simp only [hg, hc, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hj : (j : ℤ) = j' := mul_left_cancel₀ h_step_12873 (by linarith)
    have hj' : j = j' := by exact_mod_cast hj
    subst hj'
    have hk : (k : ℤ) = k' := mul_left_cancel₀ h_step_12873 (by linarith)
    have hk' : k = k' := by exact_mod_cast hk
    rw [hk']
  refine ⟨((Finset.range P ×ˢ Finset.range Q).image g).erase 0, ?_, ?_⟩
  · have h1 := Finset.pred_card_le_card_erase (s := (Finset.range P ×ˢ Finset.range Q).image g) (a := 0)
    rw [Finset.card_image_of_injective _ hginj, Finset.card_product, Finset.card_range,
      Finset.card_range] at h1
    omega
  intro w hw
  rw [Finset.mem_erase, Finset.mem_image] at hw
  obtain ⟨hw0, ⟨j, k⟩, hjk, rfl⟩ := hw
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hjk
  obtain ⟨hj, hk⟩ := hjk
  refine ⟨hw0, Int.add_modulus_mul_modEq_iff.mpr (hbase _ _).1, Int.add_modulus_mul_modEq_iff.mpr (hbase _ _).1, ?_⟩
  obtain ⟨-, hc1, aux_sym_514⟩ := hbase c₀ (-((M : ℝ) * P) / 2)
  obtain ⟨-, aux_sym_1538, aux_sym_5488⟩ := hbase d₀ (-((c j : ℝ) * x) - M * Q / 2)
  have hj1 : (j : ℝ) + 1 ≤ P := by exact_mod_cast Nat.succ_le_of_lt hj
  have aux_sym_6640 : (k : ℝ) + 1 ≤ Q := by exact_mod_cast Nat.succ_le_of_lt hk
  have h_step_38990 := mul_le_mul_of_nonneg_left hj1 (Nat.cast_nonneg M)
  have hMk := mul_le_mul_of_nonneg_left aux_sym_6640 (Nat.cast_nonneg M)
  have h_step_23538 : (0 : ℝ) ≤ M * j := by positivity
  have h_step_30254 : (0 : ℝ) ≤ M * k := by positivity
  have hcj : ((c j : ℤ) : ℝ) = base c₀ (-((M : ℝ) * P) / 2) + M * j := by simp [hc]
  set aux_sym_4684 : ℤ := base d₀ (-((c j : ℝ) * x) - M * Q / 2) + M * k with h_step_12493
  have h_step_26702 : (aux_sym_4684 : ℝ) = base d₀ (-((c j : ℝ) * x) - M * Q / 2) + M * k := by simp [h_step_12493]
  have h_step_44304 : ((c j : ℝ)) ^ 2 ≤ ((M : ℝ) * P / 2) ^ 2 := by
    apply sq_le_sq' <;> linarith
  have h_step_28296 : ((c j : ℝ) * x + aux_sym_4684) ^ 2 ≤ ((M : ℝ) * Q / 2) ^ 2 := by
    apply sq_le_sq' <;> linarith
  have hnorm : ‖((c j : ℤ) : ℂ) * (τ : ℂ) + ((aux_sym_4684 : ℤ) : ℂ)‖ ^ 2 =
      ((c j : ℝ) * y) ^ 2 + ((c j : ℝ) * x + aux_sym_4684) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [hx, hy]
    ring
  show ‖((c j : ℤ) : ℂ) * (τ : ℂ) + ((aux_sym_4684 : ℤ) : ℂ)‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * y
  rw [hnorm]
  have h1 : ((c j : ℝ) * y) ^ 2 ≤ 4 * (M : ℝ) ^ 3 * y :=
    calc ((c j : ℝ) * y) ^ 2 = (c j : ℝ) ^ 2 * y ^ 2 := by ring
      _ ≤ ((M : ℝ) * P / 2) ^ 2 * y ^ 2 := by gcongr
      _ = (M : ℝ) ^ 2 / 4 * ((P : ℝ) ^ 2 * y) * y := by ring
      _ ≤ (M : ℝ) ^ 2 / 4 * (16 * M) * y := by gcongr
      _ = 4 * (M : ℝ) ^ 3 * y := by ring
  have h2 : ((c j : ℝ) * x + aux_sym_4684) ^ 2 ≤ 4 * (M : ℝ) ^ 3 * y :=
    calc ((c j : ℝ) * x + aux_sym_4684) ^ 2 ≤ ((M : ℝ) * Q / 2) ^ 2 := h_step_28296
      _ = (M : ℝ) ^ 2 / 4 * (Q : ℝ) ^ 2 := by ring
      _ ≤ (M : ℝ) ^ 2 / 4 * (16 * M * y) := by gcongr
      _ = 4 * (M : ℝ) ^ 3 * y := by ring
  linarith

end AuxNs3019
