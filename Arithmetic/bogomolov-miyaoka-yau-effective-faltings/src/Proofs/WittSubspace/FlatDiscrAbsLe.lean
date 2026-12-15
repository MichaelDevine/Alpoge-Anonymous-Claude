import Proofs.WittSubspace.FlatMatrixLinearStruct290
import Proofs.WittSubspace.WittSubspaceNs1026WittSubspaceEq
import Proofs.WittSubspace.FlatInfPlaceLe

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module

namespace WittSubspaceNs1098

variable {F : Type} [Field F] [NumberField F]

theorem discr_abs_le_lem_14 : 0 ≤ discrFinrankLogDef_4 F := by
  unfold discrFinrankLogDef_4
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem witt_subspace_eq_lem_794 : ¬ IsUnit ((2 : ℤ) : 𝓞 F) := by
  intro hu
  have h := hu.map (Algebra.norm ℤ (S := 𝓞 F))
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) 2, Algebra.norm_algebraMap] at h
  have hr : 0 < Module.finrank ℤ (𝓞 F) := Module.finrank_pos
  rw [isUnit_pow_iff hr.ne', Int.isUnit_iff] at h
  omega

theorem witt_subspace_le_lem_710 (z w : 𝓞 F) (j : ℕ) :
    house (((z + (j : 𝓞 F) * w : 𝓞 F)) : F) ≤ house (z : F) + j * house (w : F) := by
  have e : (((z + (j : 𝓞 F) * w : 𝓞 F)) : F) = (z : F) + j • (w : F) := by
    push_cast
    rw [nsmul_eq_mul]
  rw [e]
  unfold house
  rw [map_add, map_nsmul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl norm_nsmul_le)

end WittSubspaceNs1098

open WittSubspaceNs1098 WittSubspaceNs1026 in
theorem witt_subspace_eq_lem_1332 : WittSubspaceNs1098 := by
  intro h_step_hyp_21108 h_step_hyp_15928 h_step_hyp_12804 h_eq_hyp_8652 F _ _ ι κ Φ Ψ _ n k c H x hn hk hΦ hx
  classical
  obtain ⟨hw, matrix_eq_lem_1888, hinf, hnorm⟩ := hx
  obtain ⟨-, hE, hwl⟩ := c.size
  obtain ⟨h_tot_deg_le_hyp_72, h_le_hyp_13396, -, -, -⟩ := H.small
  obtain ⟨h_ne_zero_hyp_1772, -, -, hy'⟩ := H.flat
  have h_le_hyp_10234 : H.Δ ≠ 0 := H.ne.1
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < finrank ℚ F := by linarith
  have h_log_le_hyp_836 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg core_arithmetic_eq_lem_3242
  have h_step_hyp_34740 : 0 ≤ discrFinrankLogDef_4 F := discr_abs_le_lem_14
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
  have h_step_hyp_62166 : 40 * (1 + Real.log (finrank ℚ F)) ≤ idealFinrankLogDef_2 n F := by
    unfold idealFinrankLogDef_2
    have h1 : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by nlinarith
    have h2 : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + discrFinrankLogDef_4 F := by linarith
    have h3 : (1 + Real.log (finrank ℚ F)) ^ 2 + discrFinrankLogDef_4 F ≤
        (n : ℝ) ^ 3 * ((1 + Real.log (finrank ℚ F)) ^ 2 + discrFinrankLogDef_4 F) := by
      have := mul_le_mul_of_nonneg_right hn3 (by positivity : (0 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + discrFinrankLogDef_4 F)
      linarith
    linarith
  have hθ : 320 * (1 + Real.log (finrank ℚ F)) ≤ c.θ := by linarith
  have h_ne_zero_hyp_2022 : 0 ≤ c.θ := by linarith
  have h_step_hyp_43684 : 32 * (logHeightFinrankDef_2 H.Δ + Real.log (3 * finrankExpDef_4 F)) ≤ c.θ := by linarith
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have val_fld_1100 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hK 4
    norm_num at this
    linarith
  have h_le_hyp_12192 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_5390 : 81 * c.θ ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_right val_fld_1100 h_ne_zero_hyp_2022
  have h_log_eq_hyp_6 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h_log_le_hyp_570 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have val_fld_4140 : ∀ f, c.lam f ≤ k ^ 2 := fun f => (c.lead f).1.2.2.2
  have h_le_hyp_12632 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_hyp_13466 : k ≤ k ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ 3 by norm_num)
    simpa using this
  have h_step_hyp_4898 : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by have := val_fld_4140 f; omega
  have hz : ∀ m : Fin 2, logHeightFinrankDef_2 (c.z (x m)) ≤ c.θ := fun m => by
    have := (hwl (x m)).2.2.2
    rw [hw m] at this
    simpa using this
  obtain ⟨j, M, hj, prop_fld_1538, h_sum_hyp_274, hM3, h_ne_hyp_74, hst⟩ := h_eq_hyp_8652 F (c.z (x 0)) (c.z (x 1)) H.Δ c.θ h_le_hyp_10234 (hz 0) (hz 1)
    h_step_hyp_43684 (by linarith) hinf hnorm
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, a = c.z (x 0) + (j : 𝓞 F) * c.z (x 1) := ⟨_, rfl⟩
  rw [← ha] at h_ne_hyp_74 hst
  have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 := h_ne_hyp_74 (InfinitePlace.mk σ)
    have h2 : (InfinitePlace.mk σ) (((0 : 𝓞 F)) : F) = 0 := by simp
    rw [h0, h2, mul_zero] at h1
    linarith [Real.exp_pos (c.θ - 9)]
  have h_step_hyp_10502 : ∀ v : InfinitePlace F, c.θ - 9 - Real.log (finrank ℚ F) ≤ Real.log (v (a : F)) := by
    intro v
    have hpos : 0 < v (a : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast ha0)
    have h1 := Real.log_le_log (Real.exp_pos _) (h_ne_hyp_74 v)
    rw [Real.log_exp, Real.log_mul core_arithmetic_exists_lem_828.ne' hpos.ne'] at h1
    linarith
  have h_log_le_hyp_632 : c.θ - 9 - Real.log (finrank ℚ F) ≤ logNorm a := by
    have hs := WittSubspaceNs96.inf_place_log_prop_of_finrank_sum_lem a ha0
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c.θ - 9 - Real.log (finrank ℚ F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h_step_hyp_10502 w) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, hm, ← hs] at hle
    exact le_of_mul_le_mul_left hle core_arithmetic_exists_lem_828
  have h_step_hyp_7268 : house ((a : 𝓞 F) : F) ≤ (1 + 4 * finrank ℚ F) * Real.exp c.θ := by
    rw [ha]
    refine (witt_subspace_le_lem_710 _ _ j).trans ?_
    have h0 := (finrank_exp_le_lem_14 (c.z (x 0))).trans (Real.exp_le_exp.mpr (hz 0))
    have h1 := (finrank_exp_le_lem_14 (c.z (x 1))).trans (Real.exp_le_exp.mpr (hz 1))
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
      mul_le_mul_of_nonneg_right hj' (Real.exp_pos c.θ).le]
  have h_le_hyp_1254 : logHeightFinrankDef_2 a ≤ c.θ + (Real.log 5 + Real.log (finrank ℚ F)) := by
    have hB : (1 : ℝ) ≤ (1 + 4 * finrank ℚ F) * Real.exp c.θ :=
      one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp h_ne_zero_hyp_2022)
    refine (log_le_lem_598 hB h_step_hyp_7268).trans ?_
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log (1 + 4 * finrank ℚ F) ≤ Real.log 5 + Real.log (finrank ℚ F) := by
      rw [← Real.log_mul (by norm_num) core_arithmetic_exists_lem_828.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    linarith
  have hu0 : ((2 : ℤ) : 𝓞 F) * H.Δ ≠ 0 := mul_ne_zero (by exact_mod_cast (two_ne_zero : (2 : ℤ) ≠ 0)) h_le_hyp_10234
  obtain ⟨m, h_le_hyp_2972, h_le_hyp_1730⟩ := h_step_hyp_12804 F Φ H.y (((2 : ℤ) : 𝓞 F) * H.Δ) 1 (12 * k ^ 3 * c.θ) hu0 H.mean
  obtain ⟨β, hβ⟩ : ∃ β : 𝓞 F, β = ((1 : ℤ) : 𝓞 F) + m * (((2 : ℤ) : 𝓞 F) * H.Δ) := ⟨_, rfl⟩
  rw [← hβ] at h_le_hyp_2972 h_le_hyp_1730
  have h_ne_zero_hyp_1696 : β ≠ 0 := by
    intro h0
    apply witt_subspace_eq_lem_794 (F := F)
    refine isUnit_iff_exists_inv.mpr ⟨-(m * H.Δ), ?_⟩
    rw [hβ] at h0
    push_cast at h0 ⊢
    linear_combination -h0
  have h_step_hyp_36150 : logHeightFinrankDef_2 (((2 : ℤ) : 𝓞 F)) ≤ Real.log 2 := log_le_lem_598 (by norm_num) (by
    have e2 : ((((2 : ℤ) : 𝓞 F)) : F) = ((2 : ℤ) : F) := by norm_cast
    rw [e2, house_intCast]
    norm_num)
  have hcard : (Fintype.card Φ : ℝ) * (12 * k ^ 3 * c.θ) ≤ 12 * ((k : ℝ) ^ 4 * c.θ) := by
    have := mul_le_mul_of_nonneg_right (show (Fintype.card Φ : ℝ) ≤ k by exact_mod_cast hΦ)
      (by positivity : (0 : ℝ) ≤ 12 * k ^ 3 * c.θ)
    calc _ ≤ (k : ℝ) * (12 * k ^ 3 * c.θ) := this
      _ = 12 * ((k : ℝ) ^ 4 * c.θ) := by ring
  have h_eq_hyp_6070 : logHeightFinrankDef_2 (((2 : ℤ) : 𝓞 F) * H.Δ) + Fintype.card Φ * (12 * k ^ 3 * c.θ) + Real.log (3 * finrankExpDef_4 F) ≤
      Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) := by
    have mvpoly_poly_eq_lem_1986 := polynomial_rings_le_lem_316 (((2 : ℤ) : 𝓞 F)) H.Δ
    have polynomial_rings_eq_lem_4406 : logHeightFinrankDef_2 H.Δ + Real.log (3 * finrankExpDef_4 F) ≤ c.θ / 32 := by linarith
    have polynomial_rings_eq_lem_3516 : logHeightFinrankDef_2 (((2 : ℤ) : 𝓞 F) * H.Δ) ≤ Real.log 2 + logHeightFinrankDef_2 H.Δ := by linarith
    refine le_trans (add_le_add (add_le_add polynomial_rings_eq_lem_3516 hcard) le_rfl) ?_
    linarith
  have h_step_hyp_25398 : logHeightFinrankDef_2 β ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) := h_le_hyp_2972.trans h_eq_hyp_6070
  have h_step_hyp_37694 : ∀ f, logHeightFinrankDef_2 (β * H.y f) ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) :=
    fun f => (h_le_hyp_1730 f).trans h_eq_hyp_6070
  have h_step_hyp_38762 : SumStruct134 n β := by
    have hF := h_step_hyp_21108 (𝓞 F) n
    have e1 : β = ((1 : ℤ) : 𝓞 F) + H.Δ * (m * ((2 : ℤ) : 𝓞 F)) := by rw [hβ]; ring
    rw [e1]
    exact (hF.2.1 _ _ (hF.1 1) (h_ne_zero_hyp_1772 _)).1
  have h_step_hyp_61308 : SumStruct134 n a := by
    have hF := h_step_hyp_21108 (𝓞 F) n
    have h_step_hyp_21172 := (hwl (x 0)).2.2.1
    have matrix_linear_eq_lem_13028 := (hwl (x 1)).2.2.1
    have hj1 : SumStruct134 n ((j : ℤ) : 𝓞 F) := hF.1 j
    rw [Int.cast_natCast] at hj1
    rw [ha]
    exact (hF.2.1 _ _ h_step_hyp_21172 (hF.2.1 _ _ hj1 matrix_linear_eq_lem_13028).2.2).1
  refine ⟨j, a, M, β, hj, ha0, prop_fld_1538, h_ne_zero_hyp_1696, by linarith, by linarith, by linarith [WittSubspaceNs70.log_height_ne_zero_lem_4 M], by linarith, ?_⟩
  intro q i hq hi1 norm_le_lem_352 matrix_linear_eq_zero_lem_1390
  obtain ⟨Y', e', h_lt_hyp_340, hU, h_le_hyp_13354, h_mem_hyp_2276, h_finite_hyp_36, h_step_hyp_36056, h_sum_hyp_324⟩ := h_step_hyp_15928 F ι κ Φ Ψ n k c H q i hk hΦ hq hi1 norm_le_lem_352 matrix_linear_eq_zero_lem_1390
  have h_step_hyp_57272 : ∀ l, Y' (.inl l) = c.z l := fun l => (h_lt_hyp_340 l).1
  have h_step_hyp_49066 : ∀ l, e' (.inl l) = c.w l * i := fun l => (h_lt_hyp_340 l).2
  set L : ℝ := Real.log q with h_log_abs_hyp_20
  have polynomial_rings_eq_lem_774 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) polynomial_rings_eq_lem_774
  have h_log_lt_hyp_34 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hL : 0 < L := by linarith
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast matrix_linear_eq_zero_lem_1390
  have h_le_hyp_14560 : L ≤ i * L := by
    have := mul_le_mul_of_nonneg_right hi hL.le; linarith
  have h_mem_hyp_1158 : c.θ ≤ i * L + L := by linarith
  have h_le_hyp_8388 : 81 * L ≤ (k : ℝ) ^ 4 * L := mul_le_mul_of_nonneg_right val_fld_1100 hL.le
  have h_le_hyp_10850 : (k : ℝ) ^ 3 * L ≤ (k : ℝ) ^ 4 * L := mul_le_mul_of_nonneg_right h_le_hyp_12192 hL.le
  have h_le_hyp_662 : (k : ℝ) ^ 4 * c.θ ≤ (k : ℝ) ^ 4 * (i * L) + (k : ℝ) ^ 4 * L := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_mem_hyp_1158 (by positivity)
  have h_le_hyp_9656 : (k : ℝ) ^ 4 * (i * L) ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
  have h_le_hyp_454 : (i : ℝ) * L ≤ (k : ℝ) ^ 4 * (i * L) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (k : ℝ) ^ 4 by linarith) (by positivity : (0 : ℝ) ≤ i * L)
    linarith
  have h_le_hyp_11960 : 0 ≤ (k : ℝ) ^ 4 * c.θ := by positivity
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = i / 2 := ⟨_, rfl⟩
  have h_step_hyp_26740 : 2 * h ≤ i := by rw [hh]; exact Nat.mul_div_le i 2
  have h_log_height_hyp : i ≤ 2 * h + 1 := by omega
  have hNe : h ≤ 7 * i := by omega
  have h_step_hyp_24950 : 2 * (h : ℝ) ≤ i := by exact_mod_cast h_step_hyp_26740
  have h_le_hyp_5560 : (i : ℝ) ≤ 2 * h + 1 := by exact_mod_cast h_log_height_hyp
  have h_step_hyp_28814 : 2 * ((h : ℝ) * L) ≤ i * L := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_24950 hL.le; linarith
  have h_le_hyp_2794 : (i : ℝ) * L ≤ 2 * ((h : ℝ) * L) + L := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_5560 hL.le; linarith
  have h_le_hyp_3544 : 0 ≤ (h : ℝ) * L := by positivity
  have hcs : ((7 * i - h : ℕ) : ℝ) = 7 * (i : ℝ) - h := by rw [Nat.cast_sub hNe]; push_cast; ring
  have h_log_le_hyp_632 : Real.log (((q ^ (7 * i - h) : ℕ)) : ℝ) = (7 * (i : ℝ) - h) * L := by
    rw [Nat.cast_pow, Real.log_pow, hcs]
  have h_le_hyp_1950 : (0 : ℝ) < (((q ^ (7 * i - h) : ℕ)) : ℝ) := by
    rw [Nat.cast_pow]; exact pow_pos (by linarith) _
  have prop_fld_854 : Real.exp (3 * c.θ) ≤ (((q ^ (7 * i - h) : ℕ)) : ℝ) :=
    (Real.exp_le_exp.mpr (by rw [h_log_le_hyp_632]; linarith)).trans_eq (Real.exp_log h_le_hyp_1950)
  obtain ⟨s, t, h_step_hyp_25062, h_step_hyp_18922, hNM, hls, hlt⟩ := hst _ prop_fld_854
  rw [h_log_le_hyp_632] at hls hlt
  obtain ⟨Y, hY⟩ : ∃ Y : MvpolyPolyAbsStruct14 ι Φ Ψ → 𝓞 F, Y = Sum.elim Y' (Sum.elim ![a, s, t, M, β] fun f => β * H.y f) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : MvpolyPolyAbsStruct14 ι Φ Ψ → ℕ, e = Sum.elim e' (Sum.elim ![i, 6 * i, 6 * i, h, 13 * k ^ 4 * i]
      fun f => (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i) := ⟨_, rfl⟩
  have polynomial_rings_exists_lem_180 : ∀ l, Y (.inl l) = Y' l := fun l => by rw [hY]; rfl
  have va : Y (.inr (.inl 0)) = a := by rw [hY]; rfl
  have core_arithmetic_eq_lem_9548 : Y (.inr (.inl 1)) = s := by rw [hY]; rfl
  have witt_subspace_prop_lem_328 : Y (.inr (.inl 2)) = t := by rw [hY]; rfl
  have h_eq_hyp_8952 : Y (.inr (.inl 3)) = M := by rw [hY]; rfl
  have h_val_eq_hyp_2 : Y (.inr (.inl 4)) = β := by rw [hY]; rfl
  have polynomial_rings_eq_of_mvpoly_poly_lem_408 : ∀ f, Y (.inr (.inr f)) = β * H.y f := fun f => by rw [hY]; rfl
  have sumZmodDef_10 : ∀ l, e (.inl l) = e' l := fun l => by rw [he]; rfl
  have matrix_linear_eq_lem_13958 : e (.inr (.inl 0)) = i := by rw [he]; rfl
  have sum_eq_lem_1098 : e (.inr (.inl 1)) = 6 * i := by rw [he]; rfl
  have measurableDef_2 : e (.inr (.inl 2)) = 6 * i := by rw [he]; rfl
  have core_arithmetic_le_lem_5014 : e (.inr (.inl 3)) = h := by rw [he]; rfl
  have eβ : e (.inr (.inl 4)) = 13 * k ^ 4 * i := by rw [he]; rfl
  have mvpolyPolyMvpolyDef_202 : ∀ f, e (.inr (.inr f)) = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i := fun f => by rw [he]; rfl
  have h_step_hyp_18548 : ∀ (X : 𝓞 F) (E' : ℕ), 13 * k ^ 4 * i ≤ E' → E' ≤ 23 * k ^ 4 * i →
      logHeightFinrankDef_2 X ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) →
      (E' : ℝ) * Real.log q ≤ 200 * k ^ 4 * c.θ ∧
        logHeightFinrankDef_2 X - E' * Real.log q ≤ 20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F)) := by
    intro X E' h1 h2 hX
    have c1 : (13 : ℝ) * k ^ 4 * i ≤ E' := by exact_mod_cast h1
    have c2 : (E' : ℝ) ≤ 23 * k ^ 4 * i := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right c1 hL.le
    have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_right c2 hL.le
    rw [← h_log_abs_hyp_20]
    constructor <;> linarith
  have hef : ∀ f, 13 * k ^ 4 * i ≤ (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i ∧
      (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i ≤ 23 * k ^ 4 * i := fun f => by
    have h1 := h_step_hyp_4898 f
    have h3 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    constructor
    · exact Nat.mul_le_mul_right i (by omega)
    · exact Nat.mul_le_mul_right i (by omega)
  have matrix_linear_eq_lem_5150 : ∀ f ψ, (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i + c.mu f ψ * i =
      13 * k ^ 4 * i + (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * i := fun f ψ => by
    rw [← add_mul, ← add_mul]
    congr 1
    have := h_step_hyp_4898 f
    omega
  refine ⟨Y, e, fun l => ⟨by rw [polynomial_rings_exists_lem_180]; exact h_step_hyp_57272 l, by rw [sumZmodDef_10]; exact h_step_hyp_49066 l⟩, by rw [polynomial_rings_exists_lem_180]; exact hU,
    ⟨by rw [polynomial_rings_exists_lem_180]; exact h_le_hyp_13354, by rw [sumZmodDef_10]; exact h_mem_hyp_2276⟩, fun f ψ => by rw [sumZmodDef_10]; exact (h_finite_hyp_36 f ψ).1, ⟨va, matrix_linear_eq_lem_13958⟩,
    ⟨h_eq_hyp_8952, by rw [core_arithmetic_le_lem_5014, hh]⟩, fun f => ⟨polynomial_rings_eq_of_mvpoly_poly_lem_408 f, mvpolyPolyMvpolyDef_202 f⟩, ?_, ?_⟩
  ·
    intro l
    rcases l with l | r | f
    · rw [polynomial_rings_exists_lem_180, sumZmodDef_10]
      obtain ⟨h1, h2, h3⟩ := h_step_hyp_36056 l
      exact ⟨h1, h2, by linarith⟩
    · obtain rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
        fin_cases r <;> simp
      ·
        rw [va, matrix_linear_eq_lem_13958]
        refine ⟨h_step_hyp_61308, by linarith, by linarith⟩
      ·
        rw [core_arithmetic_eq_lem_9548, sum_eq_lem_1098]
        obtain ⟨s', hs'⟩ := h_step_hyp_25062
        refine ⟨by rw [hs']; exact h_ne_zero_hyp_1772 s', by push_cast; linarith, by push_cast; linarith⟩
      ·
        rw [witt_subspace_prop_lem_328, measurableDef_2]
        obtain ⟨t', ht'⟩ := h_step_hyp_18922
        refine ⟨by rw [ht']; exact h_ne_zero_hyp_1772 t', by push_cast; linarith, by push_cast; linarith⟩
      ·
        rw [h_eq_hyp_8952, core_arithmetic_le_lem_5014]
        obtain ⟨M', hM'⟩ := h_sum_hyp_274
        refine ⟨by rw [hM']; exact h_ne_zero_hyp_1772 M', by linarith, by linarith⟩
      ·
        rw [h_val_eq_hyp_2, eβ]
        exact ⟨h_step_hyp_38762, h_step_hyp_18548 β _ le_rfl (Nat.mul_le_mul_right i (by omega)) h_step_hyp_25398⟩
    ·
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_408, mvpolyPolyMvpolyDef_202]
      obtain ⟨y'', h_step_hyp_26576⟩ := hy' f
      refine ⟨by rw [h_step_hyp_26576, show β * (H.Δ * y'') = H.Δ * (β * y'') by ring]; exact h_ne_zero_hyp_1772 _,
        h_step_hyp_18548 _ _ (hef f).1 (hef f).2 (h_step_hyp_37694 f)⟩
  ·
    have polynomial_rings_eq_lem_1442 : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have core_arithmetic_eq_zero_lem_70 : (fun l => (Y l : F) / (q : F) ^ e l) ∘ Sum.inl = fun l => (Y' l : F) / (q : F) ^ e' l := by
      funext l; simp only [Function.comp_apply, polynomial_rings_exists_lem_180, sumZmodDef_10]
    have h_eq_hyp_1900 : (fun l => (Y l : F) / (q : F) ^ e l) ∘ (Sum.inl ∘ Sum.inl) =
        fun l => (c.z l : F) / (q : F) ^ (c.w l * i) := by
      funext l; simp only [Function.comp_apply, polynomial_rings_exists_lem_180, sumZmodDef_10, h_step_hyp_57272, h_step_hyp_49066]
    intro r
    rcases r with r | (_ | _) | ⟨f, ψ⟩
    · simp only [mvpolyPolyAbsDef_10]
      rw [aeval_rename, core_arithmetic_eq_zero_lem_70]
      exact h_sum_hyp_324 r
    ·
      simp only [mvpolyPolyAbsDef_10, map_sub, map_mul, map_natCast, aeval_X]
      simp only [va, matrix_linear_eq_lem_13958, polynomial_rings_exists_lem_180, sumZmodDef_10, h_step_hyp_57272, h_step_hyp_49066, hw 0, hw 1, one_mul]
      rw [ha]
      push_cast
      ring
    ·
      simp only [mvpolyPolyAbsDef_10, map_sub, map_mul, aeval_X]
      simp only [h_eq_hyp_8952, core_arithmetic_le_lem_5014, core_arithmetic_eq_lem_9548, sum_eq_lem_1098, va, matrix_linear_eq_lem_13958, witt_subspace_prop_lem_328, measurableDef_2, polynomial_rings_exists_lem_180, sumZmodDef_10, h_step_hyp_57272, h_step_hyp_49066, hw 1, one_mul]
      rw [witt_subspace_eq_lem_2836 _ _ (show 6 * i + i = 7 * i by ring),
        witt_subspace_eq_lem_2836 _ _ (show 6 * i + i = 7 * i by ring)]
      have deriv_coeff_nat_deg_le_lem_6 : (q : F) ^ (7 * i) = (q : F) ^ (7 * i - h) * (q : F) ^ h := by
        rw [← pow_add, Nat.sub_add_cancel hNe]
      have hMq : (M : F) / (q : F) ^ h = ((((q ^ (7 * i - h) : ℕ) : 𝓞 F) * M : 𝓞 F) : F) / (q : F) ^ (7 * i) := by
        rw [deriv_coeff_nat_deg_le_lem_6]
        push_cast
        rw [mul_div_mul_left _ _ (pow_ne_zero _ polynomial_rings_eq_lem_1442)]
      rw [hMq, ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      rw [hNM]
      push_cast
      ring
    ·
      simp only [mvpolyPolyAbsDef_10]
      split_ifs with hψ
      · have hμ := (c.term f ψ hψ).1
        have h_eq_hyp_9392 : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, aeval_X, aeval_rename, h_eq_hyp_1900, witt_subspace_eq_of_mvpoly_poly_lem_76 c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [h_val_eq_hyp_2, eβ, polynomial_rings_exists_lem_180, sumZmodDef_10, (h_finite_hyp_36 f ψ).2 hψ, (h_finite_hyp_36 f ψ).1, polynomial_rings_eq_of_mvpoly_poly_lem_408, mvpolyPolyMvpolyDef_202, min_eq_left h_eq_hyp_9392]
        rw [witt_subspace_eq_lem_2836 _ _ rfl, witt_subspace_eq_lem_2836 _ _ (matrix_linear_eq_lem_5150 f ψ)]
        push_cast
        ring
      · simp

end Arithmetic2.Flat
