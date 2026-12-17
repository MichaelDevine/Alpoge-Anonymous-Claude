import Proofs.NumberField.NumberFieldPlaceMvpoly139
import Proofs.NumberField.NumberFieldPlaceIdealEq16

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681
open NumberField Module aux_sym_5167.aux_sym_349
open scoped nonZeroDivisors

namespace AuxNs3038

variable {F : Type} [Field F] [NumberField F]

theorem le_of_place_lem_39 (x : F) (B : ℝ) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ x‖₊)
  rw [house_eq_sup', hφ, coe_nnnorm, ← InfinitePlace.apply]
  exact h _

theorem aux_le_lem_9731 : 0 ≤ numberFieldFinrankLogDef_102 F :=
  div_nonneg aux_sym_5167.aux_sym_311.AuxNs5274.log_le_lem_384 (Nat.cast_nonneg _)

theorem log_le_lem_72 : Real.log (finrankExpDef F) ≤ 2 * aux_sym_7889 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hL := aux_le_lem_9731 (F := F)
  have hl := Real.log_nonneg hd
  have h2 := Real.log_two_lt_d9
  rw [finrankExpDef, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_pow, aux_sym_7889]
  push_cast
  nlinarith

theorem aux_le_lem_6995 : 2 ≤ finrankExpDef F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have he : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp aux_le_lem_9731
  have aux_sym_5488 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  rw [finrankExpDef]
  nlinarith

end AuxNs3038

open aux_sym_5167.aux_sym_311.AuxNs5274 AuxNs3038 in
theorem aux_lem_7028 : AuxNs3038 := by
  intro h_step_8171 F _ _ n A hA hfin hn
  classical
  have aux_sym_1930 : ∀ w, 0 ≤ n w := fun w => (hn w).elim (fun h => h.ge)
      (fun h => (ideal_log_lt_lem_2 w).le.trans h)
  set T := hfin.toFinset with hT
  have hsum : ∑ᶠ w, n w = ∑ w ∈ T, n w := finsum_eq_sum _ hfin
  have h_step_1239 : 0 ≤ ∑ᶠ w, n w := finsum_nonneg aux_sym_1930
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hd : (0 : ℝ) < finrank ℚ F := by linarith
  have hE : 0 ≤ aux_sym_7889 F :=
    add_nonneg (by linarith [Real.log_nonneg aux_sym_1538]) (aux_le_lem_9731 (F := F))
  have hrhs : 0 ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := div_nonneg (by linarith) hd.le
  by_cases h_step_39840 : T = ∅
  · refine ⟨1, ∅, one_ne_zero, ?_, by simp, ?_, ?_⟩
    · have h1 : aux_sym_2211 (1 : 𝓞 F) = 0 := by
        rw [aux_sym_2211, max_eq_left (le_of_place_lem_39 _ _ fun w => by simp), Real.log_one]
      rw [h1]
      linarith
    · intro w _
      left
      by_contra h
      have hw : w ∈ T := hfin.mem_toFinset.mpr h
      rw [h_step_39840] at hw
      exact absurd hw (Finset.notMem_empty w)
    · rw [Finset.sum_empty]
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  set k : FinitePlace F → ℕ := fun w =>
    ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ with hk
  choose a ha ha' using fun w => mem_of_place_lem w (k w)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T)
      (fun w => w.maximalIdeal.asIdeal)
    (fun w => k w + 1) (fun w _ => w.maximalIdeal.prime)
    (fun i _ j _ hij h => hij (FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.ext h)))
    (fun w => a w)
  set J : Ideal (𝓞 F) := ∏ w ∈ T, w.maximalIdeal.asIdeal ^ (k w + 1) with aux_sym_5952
  have h_step_35628 : J ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun w _ =>
        pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.maximalIdeal.ne_bot)
  have h_step_45966 : ∀ w ∈ T, J ≤ w.maximalIdeal.asIdeal ^ (k w + 1) := fun w hw =>
    Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun v => v.maximalIdeal.asIdeal ^ (k v + 1)) hw)
  have hx1 : (1 : ℝ) ≤ (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => h_step_35628 (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  set N₀ : ℝ := (Ideal.absNorm J : ℝ) ^ ((finrank ℚ F : ℝ)⁻¹) with hN₀
  have h_step_49735 : 1 ≤ N₀ := Real.one_le_rpow hx1 (inv_nonneg.mpr hd.le)
  have aux_sym_8200 : ∏ w : InfinitePlace F, N₀ ^ w.mult = (Ideal.absNorm J : ℝ) := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Real.rpow_inv_natCast_pow (by linarith) finrank_pos.ne']
  have h_step_33176 : (J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := (FractionalIdeal.coeIdeal_ne_zero).mpr h_step_35628
  obtain ⟨u', hu', aux_sym_446⟩ := h_step_8171 F (J : FractionalIdeal (𝓞 F)⁰ F) (fun _ => N₀) h_step_33176
      (fun _ => by linarith)
    (by rw [FractionalIdeal.coeIdeal_absNorm, aux_sym_8200, Rat.cast_natCast]) (mixedEmbedding F (y : F))
  obtain ⟨j, hj, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu'
  set z : 𝓞 F := y - j with hz
  have hzw : ∀ w ∈ T, z ∈ w.maximalIdeal.asIdeal ^ k w ∧
      z ∉ w.maximalIdeal.asIdeal ^ (k w + 1) := by
    intro w hw
    have hy' := mem_of_ideal_lem_49 _ _ (ha w) (ha' w) (hy w hw)
    apply mem_of_ideal_lem_49 _ _ hy'.1 hy'.2
    have hzy : z - y = -j := by rw [hz]; ring
    rw [hzy]
    exact neg_mem (h_step_45966 w hw hj)
  have h_step_6136 : ∀ w : InfinitePlace F, w (z : F) ≤ finrankExpDef F * N₀ := by
    intro w
    have h := aux_sym_446 w
    have e : ((z : 𝓞 F) : F) = (y : F) - algebraMap (𝓞 F) F j := by rw [hz]; push_cast; rfl
    rwa [← map_sub, mixedEmbedding.normAtPlace_apply, ← e] at h
  obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr h_step_39840
  have h_step_18726 : z ≠ 0 := by
    intro h0
    exact (hzw w₀ hw₀).2 (h0 ▸ Ideal.zero_mem _)
  have aux_sym_1515 : ∀ w ∈ T, w (z : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k w)⁻¹ :=
    fun w hw => ideal_eq_of_place_lem_4 w z _ (hzw w hw).1 (hzw w hw).2
  have aux_sym_5417 : ∀ w ∈ T, -Real.log (w (z : F)) =
      k w * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    intro w hw
    rw [aux_sym_1515 w hw, Real.log_inv, Real.log_pow, neg_neg]
  have hpos : ∀ w ∈ T, 0 < n w := fun w hw =>
    lt_of_le_of_ne (aux_sym_1930 w) (Ne.symm (hfin.mem_toFinset.mp hw))
  have h_step_34892 : ∀ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w hw =>
    (hn w).resolve_left (hpos w hw).ne'
  have hb := fun w (hw : w ∈ T) => aux_le_lem_5191 hA (hpos w hw) (ideal_log_lt_lem_2 w)
  have aux_sym_6640 : ∀ w ∈ T, 1 ≤ k w := fun w hw =>
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (hpos w hw) (by
      have := ideal_log_lt_lem_2 w
      have : (0 : ℝ) < A := by exact_mod_cast hA
      positivity))).ne'
  refine ⟨z, T.filter fun w => 2 ≤ k w, h_step_18726, ?_, ?_, ?_, ?_⟩
  · have h_step_53267 : Real.log (Ideal.absNorm J : ℝ) ≤ 3 * ∑ᶠ w, n w := by
      rw [aux_sym_5952, map_prod]
      simp_rw [map_pow]
      rw [Nat.cast_prod, Real.log_prod (fun w _ => by
        have := aux_sym_4864 w
        exact_mod_cast pow_ne_zero _ (by omega : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0)), hsum,
            Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w hw
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      exact (hb w hw).2.1 (h_step_34892 w hw)
    have hμ := aux_le_lem_6995 (F := F)
    have hlh : aux_sym_2211 z ≤ Real.log (finrankExpDef F) + Real.log N₀ := by
      rw [aux_sym_2211, ← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by positivity)
          (max_le (by nlinarith) (le_of_place_lem_39 _ _ h_step_6136))
    have hN : Real.log N₀ ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := by
      rw [hN₀, Real.log_rpow (by linarith), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right h_step_53267 hd.le
    linarith [log_le_lem_72 (F := F)]
  · intro w hw
    obtain ⟨h_step_41654, aux_sym_969⟩ := Finset.mem_filter.mp hw
    refine ⟨?_, ?_⟩
    · rw [aux_sym_1515 w h_step_41654]
      apply inv_lt_one_of_one_lt₀
      apply one_lt_pow₀ _ (by omega)
      have := aux_sym_4864 w
      exact_mod_cast (show 1 < Ideal.absNorm w.maximalIdeal.asIdeal by omega)
    · rw [aux_sym_5417 w h_step_41654]
      exact (hb w h_step_41654).1
  · intro w hw
    by_cases h_step_41654 : w ∈ T
    · right
      have aux_sym_969 : k w = 1 := by
        have := aux_sym_6640 w h_step_41654
        by_contra h
        exact hw (Finset.mem_filter.mpr ⟨h_step_41654, by omega⟩)
      refine ⟨by rw [aux_sym_1515 w h_step_41654, aux_sym_969, pow_one], ?_⟩
      have := (hb w h_step_41654).1
      rw [show ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ = 1 from aux_sym_969] at this
      simpa using this
    · left
      by_contra h
      exact h_step_41654 (hfin.mem_toFinset.mpr h)
  · calc ∑ w ∈ T.filter (fun w => 2 ≤ k w), -Real.log (w (z : F))
        ≤ ∑ w ∈ T.filter (fun w => 2 ≤ k w), 2 * n w / A := by
          apply Finset.sum_le_sum
          intro w hw
          obtain ⟨h_step_41654, aux_sym_969⟩ := Finset.mem_filter.mp hw
          rw [aux_sym_5417 w h_step_41654]
          exact (hb w h_step_41654).2.2 aux_sym_969
      _ ≤ ∑ w ∈ T, 2 * n w / A :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun w _ _ => div_nonneg (by linarith [aux_sym_1930 w]) (Nat.cast_nonneg _))
      _ = 2 * (∑ᶠ w, n w) / A := by
          rw [hsum, Finset.mul_sum, Finset.sum_div]

end aux_sym_5167.aux_sym_10058.aux_sym_5681
