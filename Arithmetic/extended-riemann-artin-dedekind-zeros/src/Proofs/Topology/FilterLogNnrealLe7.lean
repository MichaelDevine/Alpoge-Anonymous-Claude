module

public import Proofs.Topology.ZmodFilterLog6

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.FilterLogNs4

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.Filter

theorem log_le_lem_513 (aux_sym_8737 : ℕ) {κ m : ℕ} (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N : ℕ) [NeZero N] (hm : 1 ≤ m) (hκ : 1 ≤ κ)
    (h_step_34279 : finsetDef_284 aux_sym_8737 𝓔 N) :
    Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤
      κ * (m + 1) * (Real.log N + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * Real.log (κ * m)) := by
  obtain ⟨aux_sym_8036, hinj, aux_sym_7917⟩ := h_step_34279
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_9480 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have h_step_24126 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_step_9480 hm1
  have h_step_37019 : (0 : ℝ) ≤ aux_sym_8737 := Nat.cast_nonneg aux_sym_8737
  set B : ℝ := (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 with h_step_18648
  have hB0 : 0 ≤ B := by positivity
  set b : ℤ := ⌊B⌋ with h_step_48490
  have aux_sym_989 : 0 ≤ b := Int.floor_nonneg.mpr hB0
  have h_step_12549 : (b : ℝ) ≤ B := Int.floor_le B
  have h_step_22801 : (0 : ℝ) ≤ b := by exact_mod_cast aux_sym_989
  let T : Finset (AuxStruct196 κ m → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-b) b
  have hmem : ∀ x, finsetDef_400 𝓔 N x ∈ T := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    have h1 := abs_le.mp (aux_sym_7917 x α)
    rw [Finset.mem_Icc]
    constructor
    · have h2 : -(finsetDef_400 𝓔 N x α) ≤ b := Int.le_floor.mpr (by push_cast; linarith [h1.1])
      omega
    · exact Int.le_floor.mpr h1.2
  have hcard : Fintype.card (aux_sym_8954 𝓔 N) ≤ T.card := by
    have h := Fintype.card_le_of_injective (fun x => (⟨finsetDef_400 𝓔 N x, hmem x⟩ : T))
      (fun x y hxy => hinj (congrArg Subtype.val hxy))
    simpa using h
  have e2 : b + 1 - -b = 2 * b + 1 := by ring
  have h_step_13241 : T.card = (2 * b + 1).toNat ^ (κ * (m + 1)) := by
    simp only [T, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    rw [e2]
  have hcR : (Fintype.card (aux_sym_8954 𝓔 N) : ℝ) ≤ (2 * (b : ℝ) + 1) ^ (κ * (m + 1)) := by
    have h1 : ((2 * b + 1).toNat : ℝ) = 2 * (b : ℝ) + 1 := by
      have h0 : ((2 * b + 1).toNat : ℤ) = 2 * b + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h0
    calc (Fintype.card (aux_sym_8954 𝓔 N) : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
      _ = ((2 * b + 1).toNat : ℝ) ^ (κ * (m + 1)) := by rw [h_step_13241, Nat.cast_pow]
      _ = _ := by rw [h1]
  have hpos : (0 : ℝ) < Fintype.card (aux_sym_8954 𝓔 N) := by
    have : Nonempty (aux_sym_8954 𝓔 N) := by
      obtain ⟨e, he⟩ := aux_sym_8036
      exact ⟨(⟨e, he⟩, fun _ => 0)⟩
    exact_mod_cast Fintype.card_pos
  have hb1 : (0 : ℝ) < 2 * (b : ℝ) + 1 := by linarith
  have aux_sym_9303 : Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * (b : ℝ) + 1) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpos hcR
  have hL2 : Real.log (2 * (b : ℝ) + 1) ≤ Real.log (2 * B + 1) :=
    Real.log_le_log hb1 (by linarith)
  have aux_sym_2192 : B ≤ (N : ℝ) * ((aux_sym_8737 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 := by
    rw [h_step_18648]
    gcongr <;> linarith
  have h_step_40752 : (1 : ℝ) ≤ (N : ℝ) * ((aux_sym_8737 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 := by
    have h1 : (1 : ℝ) ≤ ((aux_sym_8737 : ℝ) + 1) ^ m := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ aux_sym_8737 := one_le_pow₀ h_step_24126
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 h1) h2
  have aux_sym_6804 : (N : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have aux_sym_9176 : ((aux_sym_8737 : ℝ) + 1) ^ m ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith))
  have hK0 : ((κ : ℝ) * m) ^ aux_sym_8737 ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith))
  have h_step_8188 : Real.log (3 * ((N : ℝ) * ((aux_sym_8737 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737)) =
      Real.log 3 + Real.log N + m * Real.log ((aux_sym_8737 : ℝ) + 1) + aux_sym_8737 * Real.log ((κ : ℝ) * m) := by
    have e : 3 * ((N : ℝ) * ((aux_sym_8737 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737) =
        3 * (N : ℝ) * ((aux_sym_8737 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 := by ring
    rw [e, Real.log_mul (mul_ne_zero (mul_ne_zero (by norm_num) aux_sym_6804) aux_sym_9176) hK0,
      Real.log_mul (mul_ne_zero (by norm_num) aux_sym_6804) aux_sym_9176, Real.log_mul (by norm_num) aux_sym_6804,
      Real.log_pow, Real.log_pow]
  have h_step_17757 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have h_step_55170 : Real.log ((aux_sym_8737 : ℝ) + 1) ≤ aux_sym_8737 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (aux_sym_8737 : ℝ) + 1)
    linarith
  have h_step_51460 : 0 ≤ Real.log ((κ : ℝ) * m) := Real.log_nonneg h_step_24126
  have hS : Real.log (2 * B + 1) ≤ Real.log N + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * Real.log (κ * m) := by
    have h3 : Real.log (2 * B + 1) ≤
        Real.log (3 * ((N : ℝ) * ((aux_sym_8737 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737)) :=
      Real.log_le_log (by linarith) (by linarith)
    have h_step_34844 : (m : ℝ) * Real.log ((aux_sym_8737 : ℝ) + 1) ≤ m * aux_sym_8737 :=
      mul_le_mul_of_nonneg_left h_step_55170 (by linarith)
    rw [h_step_8188] at h3
    nlinarith [h_step_34844, h3, h_step_17757, hm1, h_step_51460]
  have hK : (0 : ℝ) ≤ (κ : ℝ) * ((m : ℝ) + 1) := by positivity
  calc Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * (b : ℝ) + 1) := aux_sym_9303
    _ ≤ (κ : ℝ) * ((m : ℝ) + 1) * Real.log (2 * B + 1) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hL2 hK
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hK

end aux_sym_10207.Base.FilterLogNs4
