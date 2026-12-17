module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank19
public import Proofs.Finset.LogFinsetSum4
public import Proofs.NumberField.NumberFieldLogFinsetEq3
public import Proofs.NumberField.NumberFieldExpLogEq5
public import Proofs.NumberField.NumberFieldValuationFinsetLe
public import Proofs.NumberField.NumberFieldPlaceFinset4

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.AuxNs2861
open Finset Real NumberField IsDedekindDomain Module aux_sym_4157
open scoped Pointwise Classical

private theorem lt_of_log_lem_2 {y : WithZero (Multiplicative ℤ)} (hy : 0 < WithZero.log y) : 1 < y := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  rw [← WithZero.exp_log hy0]
  exact WithZero.one_lt_exp_iff.mpr hy

private theorem ne_zero_of_number_field_lem_6 {K : Type} [Field K] [NumberField K] (x : K) :
    {q : HeightOneSpectrum (𝓞 K) | aux_sym_61 q x ≠ 0}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 K) x).union
    (HeightOneSpectrum.Support.finite (𝓞 K) x⁻¹)).subset fun q hq => ?_
  simp only [Set.mem_ofPred_eq, aux_sym_61] at hq
  rcases lt_or_gt_of_ne hq with h | h
  · left
    exact lt_of_log_lem_2 (by omega)
  · right
    show 1 < q.valuation K x⁻¹
    apply lt_of_log_lem_2
    rw [map_inv₀, WithZero.log_inv]
    omega

private theorem of_number_field_lem_53 {K : Type} [Field K] [NumberField K] {κ κ' K₁ K₁' : ℝ} {R₀ : ℕ} (hκ : κ' ≤ κ)
    (hK : K₁ ≤ K₁') (hT : AuxNs253 K κ K₁ R₀) : AuxNs253 K κ' K₁' R₀ := by
  obtain ⟨T, wt, S, Δ, m, aux_sym_8036, hwt, hsum, aux_sym_446, h_step_34892, hS⟩ := hT
  refine ⟨T, wt, S, Δ, m, aux_sym_8036, hwt, hsum, aux_sym_446, h_step_34892, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hS q hq
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)), hκ.trans h3⟩

private theorem aux_le_lem_2844 {a b c : ℕ} (h : a + b ≤ c) : 2 ^ a * b ≤ 2 ^ c :=
  (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) h)

theorem aux_lem_10287 : auxDef_9008 := by
  intro h_step_12554 aux_sym_10485 aux_sym_5878 h_step_12500 h_step_40856 n u R₀ hu hR₀ K _ _ aux_sym_8921 A B C N hA hB hC h_step_37854 aux_sym_9176 hAN hBN h_step_12645 hN
    hAB hAC
  obtain ⟨s, hs⟩ : ∃ s, s = 70 * (n + 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ (16000 * s ^ 2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (n + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, h_step_47152⟩ : ∃ X, X = 3 * 10 ^ 8 * (n + 1) ^ 2 := ⟨_, rfl⟩
  rw [← h_step_47152] at hu
  have hX : X = 300000000 * m := by rw [h_step_47152, hm]; norm_num
  have hnm : n + 1 ≤ m := hm ▸ Nat.le_self_pow (by norm_num) _
  have aux_sym_4074 : s ^ 2 = 4900 * m := by rw [hs, hm]; ring
  have aux_sym_5944 : 2 ^ 2 ^ X ≤ u := Nat.lt_two_pow_self.le.trans hu
  have hY : 2 ^ X ≤ u := Nat.lt_two_pow_self.le.trans aux_sym_5944
  have aux_sym_2568 : 2000000000000 * m ≤ u :=
    (Nat.mul_le_mul_right m (by norm_num : 2000000000000 ≤ 2 ^ 41)).trans ((aux_le_lem_2844 (by omega)).trans hY)
  have aux_sym_4641 : 2 ^ (50 * s) * (120 * (n + 1)) ≤ u := (aux_le_lem_2844 (by omega)).trans hY
  have aux_sym_6735 : t ≤ u := by
    rw [ht]; exact (Nat.pow_le_pow_right (by norm_num) (by rw [aux_sym_4074]; omega)).trans hY
  have aux_sym_9959 : 2 ^ 2 ^ (200 * t ^ 3) ≤ u := by
    have h1 : 200 * t ^ 3 ≤ 2 ^ X := by
      rw [ht, ← pow_mul]
      calc 200 * 2 ^ (16000 * s ^ 2 * 3) ≤ 2 ^ 8 * 2 ^ (16000 * s ^ 2 * 3) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ (8 + 16000 * s ^ 2 * 3) := by rw [pow_add]
        _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) (by rw [aux_sym_4074]; omega)
    exact (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h1)).trans hu
  have hst : s ≤ t := Nat.lt_two_pow_self.le.trans (ht ▸ Nat.pow_le_pow_right (by norm_num) (by rw [aux_sym_4074]; omega))
  have h_step_51759 : 2 ^ (50 * s) ≤ t := ht ▸ Nat.pow_le_pow_right (by norm_num) (by rw [aux_sym_4074]; omega)
  set η : ℝ := 1 / ((n : ℝ) + 1) with hη
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_step_25833 : 0 < η := by positivity
  have h_step_21851 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  have h_step_2664 : (s : ℝ) = 70 * ((n : ℝ) + 1) := by rw [hs]; push_cast; ring
  have hs0 : (0 : ℝ) < s := by rw [h_step_2664]; positivity
  have h_step_41314 : (t : ℝ) = 2 ^ (16000 * s ^ 2) := by rw [ht]; push_cast; ring
  have hε0 : 0 < η / 70 := by positivity
  have aux_sym_3785 : η / 70 ≤ 1 := by linarith
  have h_step_18803 : 1 ≤ η / 70 * s := le_of_eq (by rw [h_step_2664, hη]; field_simp)
  have h_step_50033 : 1 ≤ η * s := by
    have : η * s = 70 := by rw [h_step_2664, hη]; field_simp
    linarith
  have h_step_18868 : (0 : ℝ) < 1 / 2 ^ (50 * s) := by positivity
  have h_step_38926 : (1 : ℝ) / 2 ^ (50 * s) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by omega))
  have aux_sym_9449 : (0 : ℝ) < t := by rw [h_step_41314]; positivity
  have h_step_215 : 1 ≤ η / 70 * t := by
    have : η / 70 * t = t / s := by rw [h_step_2664, hη]; field_simp
    rw [this, le_div_iff₀ hs0, one_mul]; exact_mod_cast hst
  have h_step_23183 : 1 ≤ 1 / 2 ^ (50 * s) * (t : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact_mod_cast h_step_51759
  have h_step_39021 : auxDef_9440 (η / 70) (1 / 2 ^ (50 * s)) := h_step_12554 s (η / 70) aux_sym_3785 h_step_18803
  have h_step_55947 : AuxNs6578 (η / 70) (1 / (t : ℝ)) t := by rw [h_step_41314]; exact aux_sym_10485 s (η / 70) aux_sym_3785 h_step_18803
  have hU : (1 : ℝ) ≤ u := by exact_mod_cast (Nat.one_le_two_pow.trans hY)
  have h_step_55367 : 2 ^ (u + 2) ^ 3 ≤ N := (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans hN
  have h_step_16038 : (10 * R₀) ^ (10 * (n + 1)) ≤ N := (Nat.le_mul_of_pos_left _ (by positivity)).trans hN
  have h_step_46586 : ((u : ℝ) + 2) ^ 3 * Real.log 2 ≤ Real.log N := by
    have h := Real.log_le_log (by positivity) (show (2 : ℝ) ^ ((u + 2) ^ 3) ≤ N by exact_mod_cast h_step_55367)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have h_step_47213 : 10 * ((n : ℝ) + 1) * Real.log (10 * R₀) ≤ Real.log N := by
    have h := Real.log_le_log (by positivity)
      (show (10 * (R₀ : ℝ)) ^ (10 * (n + 1)) ≤ N by exact_mod_cast h_step_16038)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have h_step_11388 := Real.log_two_gt_d9
  have h_step_41596 : (0 : ℝ) ≤ ((u : ℝ) + 2) ^ 3 := by positivity
  have h_step_6520 : ((u : ℝ) + 2) ^ 3 / 2 ≤ Real.log N := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤ Real.log 2) h_step_41596
    linarith
  have h_step_54979 : (u : ℝ) / 2 ≤ Real.log N := by
    have h1 : (u : ℝ) + 2 ≤ ((u : ℝ) + 2) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hd : (finrank ℚ K : ℝ) ≤ u := by exact_mod_cast aux_sym_8921
  have aux_sym_6653 : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have h_step_47144 : 0 ≤ Real.log (2 * (finrank ℚ K : ℝ) + 2) := Real.log_nonneg (by linarith)
  have h_step_40286 : Real.log (2 * (finrank ℚ K : ℝ) + 2) ≤ 2 * u + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (finrank ℚ K : ℝ) + 2); linarith
  have h_step_41330 : 2000000000000 * ((n : ℝ) + 1) ^ 2 ≤ u := by
    have : ((2000000000000 * m : ℕ) : ℝ) ≤ u := by exact_mod_cast aux_sym_2568
    rw [hm] at this; push_cast at this; exact this
  have h_step_13311 : 10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N := by
    have hq : ((u : ℝ) + 1) * (2 * u + 1) ≤ 2 * ((u : ℝ) + 2) ^ 2 := by nlinarith
    have hM : 490000000000 * ((n : ℝ) + 1) ^ 2 ≤ ((u : ℝ) + 2) / 4 := by linarith
    calc 10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2)
        ≤ 10 ^ 8 * (s : ℝ) ^ 2 * ((u : ℝ) + 1) * (2 * u + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) h_step_40286 h_step_47144 (by positivity)
      _ = 490000000000 * ((n : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * (2 * u + 1)) := by rw [h_step_2664]; ring
      _ ≤ ((u : ℝ) + 2) / 4 * (2 * ((u : ℝ) + 2) ^ 2) := mul_le_mul hM hq (by positivity) (by positivity)
      _ = ((u : ℝ) + 2) ^ 3 / 2 := by ring
      _ ≤ Real.log N := h_step_6520
  have hstart := aux_sym_5878 s η h_step_21851 h_step_50033 K A B C N hA hB hC h_step_37854 aux_sym_9176 hAN hBN h_step_12645 h_step_13311 hAB
  have hR : Real.log (10 * R₀) ≤ η * Real.log N / 10 := by
    rw [hη, one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]; linarith
  have h_step_12062 : 60 / (1 / 2 ^ (50 * s) * η) ≤ Real.log N := by
    have h_step_9864 : (2 : ℝ) ^ (50 * s) * (120 * ((n : ℝ) + 1)) ≤ u := by exact_mod_cast aux_sym_4641
    have : 60 / (1 / (2 : ℝ) ^ (50 * s) * η) = (2 : ℝ) ^ (50 * s) * (120 * ((n : ℝ) + 1)) / 2 := by
      rw [hη]; field_simp; ring
    rw [this]; linarith
  obtain ⟨p, hp0, hp⟩ := Ring.not_isField_iff_exists_prime.mp (RingOfIntegers.not_isField K)
  let P : Finset (HeightOneSpectrum (𝓞 K)) :=
    insert ⟨p, hp, hp0⟩ ((A ∪ C).biUnion fun x => (ne_zero_of_number_field_lem_6 x).toFinset)
  have hP : P.Nonempty := insert_nonempty _ _
  have h_step_13420 : ∀ q ∉ P, ∀ x ∈ A ∪ C, aux_sym_61 q x = 0 := by
    intro q hq x hx
    by_contra h
    exact hq (mem_insert_of_mem (mem_biUnion.mpr ⟨x, hx, (Set.Finite.mem_toFinset _).mpr h⟩))
  obtain ⟨σ, h_step_23387, hσ⟩ := aux_sym_2879 aux_sym_1560 aux_sym_1407 aux_decl_297 η (1 / 2 ^ (50 * s)) R₀ K P A B C N (aux_decl_198 K)
    h_step_25833 h_step_21851 h_step_18868 h_step_38926 hR₀ hA hB hC h_step_37854 aux_sym_9176 hAN hBN h_step_12645 hP h_step_13420 hR h_step_12062 hstart hAB hAC
  have aux_sym_6778 := aux_sym_590 (η / 70) (1 / 2 ^ (50 * s)) (1 / t) t (1 / 2 ^ 2 ^ (200 * t ^ 3)) R₀ K P A B C σ h_step_18868 h_step_38926 hR₀
    hB hC h_step_37854 aux_sym_9176 h_step_13420 h_step_23387 hσ fun q hq => by
      obtain ⟨Δ, m', hΔ⟩ := h_step_12500 (η / 70) (1 / 2 ^ (50 * s)) (1 / t) t hε0 aux_sym_3785 (by positivity) aux_sym_9449 h_step_55947 R₀ K P
        A B C σ hB hC h_step_37854 aux_sym_9176 hσ q hq
      exact ⟨Δ, m', hΔ, h_step_40856 t (η / 70) (1 / 2 ^ (50 * s)) h_step_215 h_step_23183 h_step_39021 R₀ K P A B C σ hB hC aux_sym_9176 hσ q hq Δ m' hΔ⟩
  refine of_number_field_lem_53 ?_ (by exact_mod_cast aux_sym_6735) aux_sym_6778
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast aux_sym_9959)

end AuxNs3019.AuxNs6261.AuxNs2861
