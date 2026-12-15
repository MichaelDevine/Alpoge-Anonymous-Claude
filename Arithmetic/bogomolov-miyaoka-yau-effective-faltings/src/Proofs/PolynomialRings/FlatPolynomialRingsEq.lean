import Proofs.WittSubspace.WittSubspaceNs1026WittSubspaceEq

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

set_option maxHeartbeats 1600000 in
open WittSubspaceNs1026 in
theorem polynomial_rings_eq_lem_310 : WittSubspaceNs1026 := by
  intro _ h_step_hyp_12804 F _ _ ι κ Φ Ψ _ n k c H q i hk hΦ hq hi1 norm_le_lem_352 matrix_linear_eq_zero_lem_1390
  classical
  set L : ℝ := Real.log q with h_log_abs_hyp_20
  have polynomial_rings_eq_lem_774 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) polynomial_rings_eq_lem_774
  have h_log_eq_hyp_6 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h_log_le_hyp_354 : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hL : 0 < L := by linarith
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast matrix_linear_eq_zero_lem_1390
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hθ : 40 ≤ c.θ := H.small.2.1
  have h_le_hyp_14560 : L ≤ i * L := by nlinarith
  have h_step_hyp_16452 : c.θ ≤ 2 * (i * L) := by nlinarith
  obtain ⟨hfl, hE, hw⟩ := c.size
  obtain ⟨h_tot_deg_le_hyp_72, -, hM, hU, -⟩ := H.small
  obtain ⟨h_ne_zero_hyp_1772, ⟨U', hU'⟩, ⟨M', hM'⟩, hy'⟩ := H.flat
  have h_le_hyp_6554 : H.U ≠ 0 := H.ne.2.1
  have val_fld_4140 : ∀ f, c.lam f ≤ k ^ 2 := fun f => (c.lead f).1.2.2.2
  have h_le_hyp_13466 : k ≤ k ^ 3 := by nlinarith [Nat.one_le_pow 2 k (by omega)]
  have h_le_hyp_12632 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_hyp_4898 : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by have := val_fld_4140 f; omega
  have hK2 : 3 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have h_step_hyp_9344 : 3 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have h_step_hyp_23960 : 3 * (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith
  have h_mvpoly_poly_eq_hyp_2 : (27 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
  have val_fld_1100 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have h_le_hyp_14116 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have h_step_hyp_59776 : (c.E : ℝ) ≤ k := by exact_mod_cast hE
  have h_step_hyp_12662 : ∀ f, (c.lam f : ℝ) ≤ (k : ℝ) ^ 2 := fun f => by exact_mod_cast val_fld_4140 f
  have h_eq_hyp_8904 : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast hΦ
  set combinatoricsGraphDef_120 : ℕ := ⌈logHeightFinrankDef_2 H.U / L⌉₊ with h_step_hyp_5420
  have h_le_hyp_5764 : logHeightFinrankDef_2 H.U ≤ combinatoricsGraphDef_120 * L := by
    have := Nat.le_ceil (logHeightFinrankDef_2 H.U / L)
    rwa [div_le_iff₀ hL] at this
  have h_le_hyp_8286 : (combinatoricsGraphDef_120 : ℝ) * L ≤ logHeightFinrankDef_2 H.U + L := by
    have h := Nat.ceil_lt_add_one (div_nonneg (WittSubspaceNs1026.log_height_ne_zero_lem_4 H.U) hL.le)
    have := mul_lt_mul_of_pos_right h hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at this
    linarith
  set e0 : ℕ := 60 * k ^ 4 * i with h_step_hyp_58232
  have he0 : (e0 : ℝ) * L = 60 * (k : ℝ) ^ 4 * (i * L) := by rw [h_step_hyp_58232]; push_cast; ring
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ c.θ := by linarith
  have val_fld_1424 : (k : ℝ) ^ 4 * c.θ ≤ 2 * ((k : ℝ) ^ 4 * (i * L)) := by
    have := mul_le_mul_of_nonneg_left h_step_hyp_16452 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 4); linarith
  have val_fld_2760 : 3 * ((k : ℝ) ^ 3 * c.θ) ≤ (k : ℝ) ^ 4 * c.θ := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_23960 h_ne_zero_hyp_2022; linarith
  have val_fld_6084 : 3 * ((k : ℝ) ^ 2 * c.θ) ≤ (k : ℝ) ^ 3 * c.θ := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_9344 h_ne_zero_hyp_2022; linarith
  have val_fld_4034 : 81 * c.θ ≤ (k : ℝ) ^ 4 * c.θ := by
    have := mul_le_mul_of_nonneg_right val_fld_1100 h_ne_zero_hyp_2022; linarith
  obtain ⟨m', h_le_hyp_2972, h_le_hyp_1730⟩ := h_step_hyp_12804 F Φ H.y (H.Δ * H.U) ((q : ℤ) ^ e0) (12 * k ^ 3 * c.θ)
    (mul_ne_zero H.ne.1 h_le_hyp_6554) H.mean
  set β : 𝓞 F := (((q : ℤ) ^ e0 : ℤ) : 𝓞 F) + m' * (H.Δ * H.U) with h_step_hyp_31898
  have hS : logHeightFinrankDef_2 (H.Δ * H.U) + Fintype.card Φ * (12 * k ^ 3 * c.θ) + Real.log (3 * finrankExpDef_4 F) ≤
      30 * (k : ℝ) ^ 4 * c.θ := by
    have h1 := WittSubspaceNs1026.polynomial_rings_le_lem_316 H.Δ H.U
    have h2 : (Fintype.card Φ : ℝ) * (12 * k ^ 3 * c.θ) ≤ k * (12 * k ^ 3 * c.θ) :=
      mul_le_mul_of_nonneg_right h_eq_hyp_8904 (by positivity)
    have h3 : (k : ℝ) * (12 * k ^ 3 * c.θ) = 12 * ((k : ℝ) ^ 4 * c.θ) := by ring
    linarith
  have h_sum_hyp_216 : 30 * (k : ℝ) ^ 4 * c.θ ≤ e0 * L := by rw [he0]; linarith
  have h_step_hyp_25398 : ∀ f, logHeightFinrankDef_2 (β * H.y f) ≤ e0 * L := fun f => by have := h_le_hyp_1730 f; linarith
  have h_le_hyp_14274 : combinatoricsGraphDef_120 ≤ e0 := by
    have h : (combinatoricsGraphDef_120 : ℝ) * L ≤ e0 * L := by linarith
    exact_mod_cast le_of_mul_le_mul_right h hL
  obtain ⟨PolynomialRingsNs498, B, h_step_hyp_26574, h_ne_zero_hyp_1368, hB⟩ := H.solve β
  have log_height_le_lem_26 : ∀ f ψ, ∃ a : 𝓞 F, ψ ∈ c.use f → B f * aeval c.z (c.μ f ψ) = H.Δ * H.U * a := by
    intro f ψ
    by_cases h : ψ ∈ c.use f
    · obtain ⟨a, ha⟩ := (hB f).2.2 ψ h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose a ha using log_height_le_lem_26
  set eT : ℕ := e0 + (10 * k ^ 3 - c.E + 1) * i with h_step_hyp_62042
  have h_le_hyp_1326 : c.E ≤ 10 * k ^ 3 := by omega
  have hG : ∀ f, ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) = 10 * (k : ℝ) ^ 3 - c.E - c.lam f := fun f => by
    rw [Nat.sub_sub, Nat.cast_sub (h_step_hyp_4898 f)]; push_cast; ring
  have h_ideal_eq_hyp_18 : (eT : ℝ) * L = e0 * L + (10 * (k : ℝ) ^ 3 - c.E + 1) * (i * L) := by
    rw [h_step_hyp_62042]; push_cast [Nat.cast_sub h_le_hyp_1326]; ring
  have h_le_hyp_6888 : ∀ f, c.lam f * i ≤ eT := fun f => by
    have h1 : c.lam f ≤ 10 * k ^ 3 - c.E + 1 := by have := h_step_hyp_4898 f; omega
    exact (Nat.mul_le_mul_right i h1).trans (Nat.le_add_left _ _)
  have h_le_hyp_70 : ∀ f, e0 ≤ eT - c.lam f * i := fun f => by
    have h1 : c.lam f ≤ 10 * k ^ 3 - c.E + 1 := by have := h_step_hyp_4898 f; omega
    have := Nat.mul_le_mul_right i h1
    omega
  clear_value β eT e0 combinatoricsGraphDef_120 L
  obtain ⟨Y, hY⟩ : ∃ Y : Ext ι Φ Ψ → 𝓞 F, Y = Sum.elim c.z (Sum.elim ![H.U, H.M, m' * H.Δ, PolynomialRingsNs498]
      (Sum.elim (fun p : Φ × Bool => if p.2 then B p.1 else β * H.y p.1)
        (fun t : Φ × Ψ × Bool => if t.2.1 ∈ c.use t.1 then
          (if t.2.2 then H.Δ * a t.1 t.2.1 else H.y t.1 * aeval c.z (c.μ t.1 t.2.1)) else 0))) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Ext ι Φ Ψ → ℕ, e = Sum.elim (fun l => c.w l * i) (Sum.elim ![combinatoricsGraphDef_120, i, e0 - combinatoricsGraphDef_120, eT - combinatoricsGraphDef_120]
      (Sum.elim (fun p : Φ × Bool => if p.2 then eT - c.lam p.1 * i else e0 + (10 * k ^ 3 - c.E - c.lam p.1) * i)
        (fun t : Φ × Ψ × Bool => if t.2.2 then eT - c.lam t.1 * i + min (c.mu t.1 t.2.1) (k ^ 2) * i - combinatoricsGraphDef_120
          else (10 * k ^ 3 - c.E - c.lam t.1 + min (c.mu t.1 t.2.1) (k ^ 2)) * i))) := ⟨_, rfl⟩
  have coeffDef_70 : ∀ l, Y (.inl l) = c.z l := fun l => by rw [hY]; rfl
  have artinGaloisDef_1546 : Y (.inr (.inl 0)) = H.U := by rw [hY]; rfl
  have h_eq_hyp_8952 : Y (.inr (.inl 1)) = H.M := by rw [hY]; rfl
  have polynomial_rings_eq_lem_7108 : Y (.inr (.inl 2)) = m' * H.Δ := by rw [hY]; rfl
  have h_step_hyp_9726 : Y (.inr (.inl 3)) = PolynomialRingsNs498 := by rw [hY]; rfl
  have polynomial_rings_eq_of_mvpoly_poly_lem_408 : ∀ f, Y (.inr (.inr (.inl (f, false)))) = β * H.y f := fun f => by rw [hY]; rfl
  have core_arithmetic_le_lem_4344 : ∀ f, Y (.inr (.inr (.inl (f, true)))) = B f := fun f => by rw [hY]; rfl
  have coreArithmeticDef_928 : ∀ f ψ, Y (.inr (.inr (.inr (f, ψ, false)))) =
      if ψ ∈ c.use f then H.y f * aeval c.z (c.μ f ψ) else 0 := fun f ψ => by rw [hY]; rfl
  have vA : ∀ f ψ, Y (.inr (.inr (.inr (f, ψ, true)))) = if ψ ∈ c.use f then H.Δ * a f ψ else 0 :=
    fun f ψ => by rw [hY]; rfl
  have complexAnalyticDef_58 : ∀ l, e (.inl l) = c.w l * i := fun l => by rw [he]; rfl
  have h_step_hyp_9164 : e (.inr (.inl 0)) = combinatoricsGraphDef_120 := by rw [he]; rfl
  have core_arithmetic_le_lem_5014 : e (.inr (.inl 1)) = i := by rw [he]; rfl
  have em : e (.inr (.inl 2)) = e0 - combinatoricsGraphDef_120 := by rw [he]; rfl
  have h_step_hyp_24720 : e (.inr (.inl 3)) = eT - combinatoricsGraphDef_120 := by rw [he]; rfl
  have mvpolyPolyMvpolyDef_202 : ∀ f, e (.inr (.inr (.inl (f, false)))) = e0 + (10 * k ^ 3 - c.E - c.lam f) * i := fun f => by
    rw [he]; rfl
  have eB : ∀ f, e (.inr (.inr (.inl (f, true)))) = eT - c.lam f * i := fun f => by rw [he]; rfl
  have zmodDef_270 : ∀ f ψ, e (.inr (.inr (.inr (f, ψ, false)))) =
      (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i := fun f ψ => by rw [he]; rfl
  have eA : ∀ f ψ, e (.inr (.inr (.inr (f, ψ, true)))) =
      eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i - combinatoricsGraphDef_120 := fun f ψ => by rw [he]; rfl
  refine ⟨Y, e, fun l => ⟨coeffDef_70 l, complexAnalyticDef_58 l⟩, artinGaloisDef_1546, h_eq_hyp_8952, core_arithmetic_le_lem_5014, fun f ψ => ⟨zmodDef_270 f ψ, fun h => by rw [coreArithmeticDef_928, if_pos h]⟩, ?_, ?_⟩
  ·
    have h_mem_hyp_1158 : c.θ ≤ i * L + L := by linarith only [norm_le_lem_352]
    have h_le_hyp_6390 : combinatoricsGraphDef_120 ≤ eT := by rw [h_step_hyp_62042]; exact h_le_hyp_14274.trans (Nat.le_add_right _ _)
    have val_fld_5668 : (1 : ℝ) / 2 ≤ L := by linarith only [hL2, h_log_eq_hyp_6]
    have h_le_hyp_9318 : 27 * L ≤ (k : ℝ) ^ 3 * L := mul_le_mul_of_nonneg_right h_mvpoly_poly_eq_hyp_2 hL.le
    have h_step_hyp_1128 : 3 * ((k : ℝ) ^ 2 * L) ≤ (k : ℝ) ^ 3 * L := by
      have := mul_le_mul_of_nonneg_right h_step_hyp_9344 hL.le; linarith
    have h_step_hyp_1870 : 3 * ((k : ℝ) * L) ≤ (k : ℝ) ^ 2 * L := by
      have := mul_le_mul_of_nonneg_right hK2 hL.le; linarith
    have hKL : (k : ℝ) ≤ 2 * ((k : ℝ) * L) := by
      have := mul_le_mul_of_nonneg_left val_fld_5668 (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    have h_le_hyp_4330 : 0 ≤ (i : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have h_le_hyp_1296 : 0 ≤ (e0 : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have h_le_hyp_13544 : (0 : ℝ) ≤ combinatoricsGraphDef_120 * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have h_le_hyp_7922 : (k : ℝ) ^ 4 * (i * L) ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have h_le_hyp_1128 : (k : ℝ) ^ 3 * (i * L) ≤ (k : ℝ) ^ 3 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have h_le_hyp_816 : (k : ℝ) ^ 2 * (i * L) ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have h_step_hyp_2940 : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by unfold logHeightFinrankDef_2; simp [house]
    have h_step_hyp_23906 : SumStruct134 n (0 : 𝓞 F) := by simpa using h_ne_zero_hyp_1772 0
    have h_le_hyp_12830 : logHeightFinrankDef_2 H.U ≤ e0 * L := by linarith only [hU, val_fld_2760, val_fld_4034, h_ne_zero_hyp_2022, h_sum_hyp_216]
    have h_le_hyp_2330 : 0 ≤ (1 + (k : ℝ) ^ 2) * c.θ := mul_nonneg (by positivity) h_ne_zero_hyp_2022
    have h_le_hyp_5808 : (eT : ℝ) * L ≤ 71 * (k : ℝ) ^ 4 * c.θ := by
      have h1 : (c.E : ℝ) * (i * L) ≥ 0 := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_4330
      rw [h_ideal_eq_hyp_18, he0]; linarith only [h1, h_le_hyp_7922, h_le_hyp_1128, hi1, val_fld_2760, val_fld_4034, h_ne_zero_hyp_2022]
    intro l
    rcases l with l | j | ⟨f, _ | _⟩ | ⟨f, ψ, _ | _⟩
    · rw [coeffDef_70, complexAnalyticDef_58]
      obtain ⟨-, hwk, hzf, h_log_height_finrank_le_hyp⟩ := hw l
      have hwr : (c.w l : ℝ) ≤ k := by exact_mod_cast hwk
      have h1 : (c.w l : ℝ) * (i * L) ≤ k * c.θ := mul_le_mul hwr hi1 h_le_hyp_4330 (by positivity)
      have h2 : (k : ℝ) * c.θ ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_right h_le_hyp_14116 h_ne_zero_hyp_2022
      have h3 : (c.w l : ℝ) * c.θ ≤ c.w l * (i * L) + c.w l * L := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_mem_hyp_1158 (by positivity)
      have h4 : (c.w l : ℝ) * L ≤ k * L := mul_le_mul_of_nonneg_right hwr hL.le
      refine ⟨hzf, ?_, ?_⟩ <;> rw [Nat.cast_mul]
      · linarith only [h1, h2, val_fld_4034, h_ne_zero_hyp_2022]
      · linarith only [h_log_height_finrank_le_hyp, h3, h4, h_step_hyp_1870, h_step_hyp_1128, h_le_hyp_9318, hL]
    · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      · rw [artinGaloisDef_1546, h_step_hyp_9164]
        refine ⟨by rw [hU']; exact h_ne_zero_hyp_1772 U', by linarith only [h_le_hyp_8286, hU, h_le_hyp_14560, hi1, val_fld_2760, val_fld_4034, h_ne_zero_hyp_2022],
          by linarith only [h_le_hyp_5764, h_le_hyp_9318, hL]⟩
      · rw [h_eq_hyp_8952, core_arithmetic_le_lem_5014]
        refine ⟨by rw [hM']; exact h_ne_zero_hyp_1772 M', by linarith only [hi1, val_fld_4034, h_ne_zero_hyp_2022], by linarith only [hM, h_mem_hyp_1158, h_le_hyp_9318, hL]⟩
      · rw [polynomial_rings_eq_lem_7108, em]
        have hN : logHeightFinrankDef_2 ((((q : ℤ) ^ e0 : ℤ) : 𝓞 F)) ≤ e0 * L := by
          have hc : (((((q : ℤ) ^ e0 : ℤ) : 𝓞 F) : F)) = (((q : ℤ) ^ e0 : ℤ) : F) := by simp
          have h1 : house (((((q : ℤ) ^ e0 : ℤ) : 𝓞 F) : F)) ≤ (q : ℝ) ^ e0 := by
            rw [hc, house_intCast]; push_cast; exact (abs_of_nonneg (by positivity)).le
          have h2 : (1 : ℝ) ≤ (q : ℝ) ^ e0 := one_le_pow₀ (by linarith)
          have := log_le_lem_598 h2 h1
          rw [Real.log_pow, ← h_log_abs_hyp_20] at this
          exact this
        have h_le_hyp_5088 : logHeightFinrankDef_2 β ≤ e0 * L := by linarith
        have h_step_hyp_2074 : logHeightFinrankDef_2 (m' * H.Δ * H.U) ≤ Real.log 2 + e0 * L := by
          have : m' * H.Δ * H.U = β - (((q : ℤ) ^ e0 : ℤ) : 𝓞 F) := by rw [h_step_hyp_31898]; ring
          rw [this]
          exact log_le_lem_426 h_le_hyp_1296 h_le_hyp_5088 hN
        have hm := finrank_le_lem_320 (x := m' * H.Δ) (Y := Real.log 2 + e0 * L      - logHeightFinrankDef_2 H.U) H.place.1 h_le_hyp_6554 (by linarith only [h_le_hyp_12830, h_log_eq_hyp_6]) (by rw [sub_add_cancel]; exact h_step_hyp_2074)
        have abs_eq_lem_1044 : ((e0 - combinatoricsGraphDef_120 : ℕ) : ℝ) = e0 - combinatoricsGraphDef_120 := Nat.cast_sub h_le_hyp_14274
        refine ⟨by rw [mul_comm]; exact h_ne_zero_hyp_1772 m', ?_, ?_⟩ <;> rw [abs_eq_lem_1044]
        · linarith only [he0, h_le_hyp_7922, h_le_hyp_13544, val_fld_4034, h_ne_zero_hyp_2022]
        · linarith only [hm, h_le_hyp_8286, h_log_le_hyp_354, hL2, h_le_hyp_9318, hL]
      · rw [h_step_hyp_9726, h_step_hyp_24720]
        obtain ⟨h_step_hyp_45544, h_coeff_hyp_76⟩ := h_ne_zero_hyp_1368
        have hsum : PolynomialRingsNs498 * H.U = ∑ f, (H.M * (β * H.y f * aeval c.z (c.Λ f)) - B f * aeval c.z (c.Λ f)) := by
          rw [Finset.sum_sub_distrib]
          have h2 : ∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f)) = H.M * (∑ f, H.y f * aeval c.z (c.Λ f)) * β := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
          rw [h2, h_step_hyp_26574]; ring
        have polynomial_rings_eq_lem_496 : 0 ≤ e0 * L + (1 + (k : ℝ) ^ 2) * c.θ := add_nonneg h_le_hyp_1296 (mul_nonneg (by positivity) h_ne_zero_hyp_2022)
        have h_abs_hyp_36 : ∀ f ∈ (Finset.univ : Finset Φ),
            logHeightFinrankDef_2 (H.M * (β * H.y f * aeval c.z (c.Λ f)) - B f * aeval c.z (c.Λ f)) ≤
              Real.log 2 + (e0 * L + (1 + (k : ℝ) ^ 2) * c.θ) := by
          intro f _
          have hl := (c.lead f).2.2
          have hlt : (c.lam f : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right (h_step_hyp_12662 f) h_ne_zero_hyp_2022
          refine log_le_lem_426 polynomial_rings_eq_lem_496 ?_ ?_
          · have t1 := WittSubspaceNs1026.polynomial_rings_le_lem_316 H.M (β * H.y f * aeval c.z (c.Λ f))
            have t2 := WittSubspaceNs1026.polynomial_rings_le_lem_316 (β * H.y f) (aeval c.z (c.Λ f))
            have matrix_linear_le_lem_2088 := h_step_hyp_25398 f
            linarith only [t1, t2, matrix_linear_le_lem_2088, hl, hlt, hM]
          · have t1 := WittSubspaceNs1026.polynomial_rings_le_lem_316 (B f) (aeval c.z (c.Λ f))
            have t2 := (hB f).2.1
            linarith only [t1, t2, hl, hlt, h_le_hyp_12830]
        have h_log_eq_hyp_32 := card_sum_le_lem_26 Finset.univ _ (add_nonneg (Real.log_nonneg (by norm_num)) polynomial_rings_eq_lem_496) h_abs_hyp_36
        rw [← hsum, Finset.card_univ] at h_log_eq_hyp_32
        have h_log_hyp_482 : Real.log (Fintype.card Φ + 1) ≤ k := by
          have t := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Fintype.card Φ + 1)
          linarith only [t, h_eq_hyp_8904]
        have h_log_le_hyp_1216 : 0 ≤ Real.log (Fintype.card Φ + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card Φ)])
        have hA := finrank_le_lem_320 (x := PolynomialRingsNs498) (Y := Real.log (Fintype.card Φ + 1) + (Real.log 2 + (e0 * L + (1 + (k : ℝ) ^ 2) * c.θ)) - logHeightFinrankDef_2 H.U)
          H.place.1 h_le_hyp_6554 (by linarith only [h_log_le_hyp_1216, h_log_eq_hyp_6, h_le_hyp_12830, h_le_hyp_2330]) (by linarith only [h_log_eq_hyp_32])
        have hP1 : (1 + (k : ℝ) ^ 2) * c.θ ≤ (1 + (k : ℝ) ^ 2) * (i * L) + (1 + (k : ℝ) ^ 2) * L := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_mem_hyp_1158 (by positivity)
        have hP2 : 0 ≤ (10 * (k : ℝ) ^ 3 - c.E - (k : ℝ) ^ 2) * (i * L) := mul_nonneg (by linarith) h_le_hyp_4330
        have h_card_hyp_30 : ((eT - combinatoricsGraphDef_120 : ℕ) : ℝ) = eT - combinatoricsGraphDef_120 := Nat.cast_sub h_le_hyp_6390
        refine ⟨by rw [h_coeff_hyp_76]; exact h_ne_zero_hyp_1772 _, ?_, ?_⟩ <;> rw [h_card_hyp_30]
        · linarith only [h_le_hyp_5808, h_le_hyp_13544, val_fld_4034, h_ne_zero_hyp_2022]
        · linarith only [hA, h_ideal_eq_hyp_18, h_le_hyp_8286, hP1, hP2, h_log_hyp_482, hKL, h_log_le_hyp_354, hL2, h_step_hyp_1870, h_step_hyp_1128, h_le_hyp_9318, hL, h_log_eq_hyp_6]
    ·
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_408, mvpolyPolyMvpolyDef_202]
      obtain ⟨y'', h_step_hyp_26576⟩ := hy' f
      have hGf := hG f
      have h_step_hyp_31806 : 0 ≤ ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_4330
      have h_det_hyp_70 : ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * (i * L) ≤ 10 * ((k : ℝ) ^ 3 * c.θ) := by
        have h_lt_hyp_2190 : 0 ≤ (c.E : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_4330
        have hli : 0 ≤ (c.lam f : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_4330
        rw [hGf]; linarith only [h_le_hyp_1128, h_lt_hyp_2190, hli]
      refine ⟨by rw [h_step_hyp_26576, show β * (H.Δ * y'') = H.Δ * (β * y'') by ring]; exact h_ne_zero_hyp_1772 _, ?_, ?_⟩
      · rw [Nat.cast_add, Nat.cast_mul]; linarith only [h_det_hyp_70, h_le_hyp_7922, he0, val_fld_2760, val_fld_4034, h_ne_zero_hyp_2022]
      · have h_eq_hyp_4084 := h_step_hyp_25398 f; rw [Nat.cast_add, Nat.cast_mul]; linarith only [h_eq_hyp_4084, h_step_hyp_31806, h_le_hyp_9318, hL]
    ·
      rw [core_arithmetic_le_lem_4344, eB]
      obtain ⟨b', hb'⟩ := (hB f).1
      have h_coeff_nat_deg_eq_hyp_2 := (hB f).2.1
      have h1 : (e0 : ℝ) ≤ ((eT - c.lam f * i : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_70 f
      have h2 : ((eT - c.lam f * i : ℕ) : ℝ) ≤ eT := by exact_mod_cast Nat.sub_le _ _
      have h5 : ((eT - c.lam f * i : ℕ) : ℝ) * L ≤ eT * L := mul_le_mul_of_nonneg_right h2 hL.le
      have core_arithmetic_eq_lem_23628 : (e0 : ℝ) * L ≤ ((eT - c.lam f * i : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      refine ⟨by rw [hb']; exact h_ne_zero_hyp_1772 _, ?_, ?_⟩
      · linarith only [h5, h_le_hyp_5808, val_fld_4034, h_ne_zero_hyp_2022]
      · linarith only [h_coeff_nat_deg_eq_hyp_2, core_arithmetic_eq_lem_23628, hU, h_sum_hyp_216, val_fld_2760, val_fld_4034, h_ne_zero_hyp_2022, h_le_hyp_9318, hL]
    ·
      rw [coreArithmeticDef_928, zmodDef_270]
      have artin_galois_exists_of_submodule_matrix_lem : (min (c.mu f ψ) (k ^ 2) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_right _ _
      have hcast : (((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i : ℕ) : ℝ) * L =
          (10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ)) * (i * L) := by
        push_cast [Nat.cast_sub (h_step_hyp_4898 f), Nat.sub_sub]; ring
      have val_fld_5594 : 0 ≤ 10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ) := by
        have t1 := h_step_hyp_12662 f; have t2 : (0 : ℝ) ≤ (min (c.mu f ψ) (k ^ 2) : ℕ) := Nat.cast_nonneg _
        linarith only [t1, t2, h_step_hyp_59776, hK2, h_step_hyp_9344]
      have val_fld_5610 : 10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ) ≤ 10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2 := by
        have t1 : (0 : ℝ) ≤ c.lam f := Nat.cast_nonneg _
        have t2 : (0 : ℝ) ≤ c.E := Nat.cast_nonneg _
        push_cast at artin_galois_exists_of_submodule_matrix_lem ⊢; linarith only [t1, t2, artin_galois_exists_of_submodule_matrix_lem]
      have mvpoly_poly_ideal_exists_lem_42 : (10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ)) * (i * L) ≤
          (10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2) * c.θ :=
        mul_le_mul val_fld_5610 hi1 h_le_hyp_4330 (by positivity)
      have h_eq_hyp_1362 := mul_nonneg val_fld_5594 h_le_hyp_4330
      split_ifs with h
      · have hμ := c.term f ψ h
        have h_eq_hyp_9392 : c.mu f ψ ≤ k ^ 2 := hμ.1.2.2.2
        have h_abs_hyp_36 := H.term f ψ h
        obtain ⟨y'', h_step_hyp_26576⟩ := hy' f
        have h_step_hyp_29378 : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) = c.mu f ψ := by rw [min_eq_left h_eq_hyp_9392]
        rw [h_step_hyp_29378] at hcast val_fld_5594 val_fld_5610 mvpoly_poly_ideal_exists_lem_42 h_eq_hyp_1362
        have hP : (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ ≤
            (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * (i * L) + (10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2) * L := by
          have t1 := mul_le_mul_of_nonneg_left h_mem_hyp_1158 val_fld_5594
          have t2 := mul_le_mul_of_nonneg_right val_fld_5610 hL.le
          linarith only [t1, t2]
        refine ⟨by rw [h_step_hyp_26576, mul_assoc]; exact h_ne_zero_hyp_1772 _, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [mvpoly_poly_ideal_exists_lem_42, val_fld_2760, val_fld_6084, val_fld_4034, h_ne_zero_hyp_2022]
        · linarith only [h_abs_hyp_36, hP, h_step_hyp_1128, h_le_hyp_9318, hL]
      · refine ⟨h_step_hyp_23906, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [mvpoly_poly_ideal_exists_lem_42, val_fld_2760, val_fld_6084, val_fld_4034, h_ne_zero_hyp_2022]
        · rw [h_step_hyp_2940]; linarith only [h_eq_hyp_1362, h_le_hyp_9318, hL]
    ·
      rw [vA, eA]
      have artin_galois_exists_of_submodule_matrix_lem : (min (c.mu f ψ) (k ^ 2) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_right _ _
      have hle : combinatoricsGraphDef_120 ≤ eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i :=
        (h_le_hyp_14274.trans (h_le_hyp_70 f)).trans (Nat.le_add_right _ _)
      have hcast : ((eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i - combinatoricsGraphDef_120 : ℕ) : ℝ) * L =
          ((eT - c.lam f * i : ℕ) : ℝ) * L + (min (c.mu f ψ) (k ^ 2) : ℕ) * (i * L) - combinatoricsGraphDef_120 * L := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have h1 : (e0 : ℝ) ≤ ((eT - c.lam f * i : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_70 f
      have h2 : ((eT - c.lam f * i : ℕ) : ℝ) ≤ eT := by exact_mod_cast Nat.sub_le _ _
      have h3 : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * (i * L) ≤ (k : ℝ) ^ 2 * c.θ := by
        push_cast at artin_galois_exists_of_submodule_matrix_lem ⊢; exact mul_le_mul artin_galois_exists_of_submodule_matrix_lem hi1 h_le_hyp_4330 (by positivity)
      have h4 : 0 ≤ ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_4330
      have h5 : ((eT - c.lam f * i : ℕ) : ℝ) * L ≤ eT * L := mul_le_mul_of_nonneg_right h2 hL.le
      have core_arithmetic_eq_lem_23628 : (e0 : ℝ) * L ≤ ((eT - c.lam f * i : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      split_ifs with h
      · have hμ := c.term f ψ h
        have h_eq_hyp_9392 : (c.mu f ψ : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hμ.1.2.2.2
        have h_step_hyp_33440 : H.Δ * a f ψ * H.U = B f * aeval c.z (c.μ f ψ) := by rw [ha f ψ h]; ring
        have hl : logHeightFinrankDef_2 (H.Δ * a f ψ * H.U) ≤ (c.θ + c.mu f ψ * c.θ) + logHeightFinrankDef_2 H.U := by
          rw [h_step_hyp_33440]
          have t1 := WittSubspaceNs1026.polynomial_rings_le_lem_316 (B f) (aeval c.z (c.μ f ψ))
          have t2 := (hB f).2.1
          have matrix_linear_le_lem_2088 := hμ.2
          linarith only [t1, t2, matrix_linear_le_lem_2088]
        have hmt : (c.mu f ψ : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right h_eq_hyp_9392 h_ne_zero_hyp_2022
        have hA := finrank_le_lem_320 H.place.1 h_le_hyp_6554 (add_nonneg h_ne_zero_hyp_2022 (mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_2022)) hl
        refine ⟨h_ne_zero_hyp_1772 _, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [h5, h3, h_le_hyp_13544, h_le_hyp_5808, val_fld_2760, val_fld_6084, val_fld_4034, h_ne_zero_hyp_2022]
        · linarith only [hA, core_arithmetic_eq_lem_23628, h4, h_le_hyp_8286, hU, h_sum_hyp_216, hmt, val_fld_2760, val_fld_6084, val_fld_4034, h_ne_zero_hyp_2022, h_log_le_hyp_354, hL2, h_le_hyp_9318, hL]
      · refine ⟨h_step_hyp_23906, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [h5, h3, h_le_hyp_13544, h_le_hyp_5808, val_fld_2760, val_fld_6084, val_fld_4034, h_ne_zero_hyp_2022]
        · rw [h_step_hyp_2940]; linarith only [core_arithmetic_eq_lem_23628, h4, h_le_hyp_8286, hU, h_sum_hyp_216, val_fld_2760, val_fld_4034, h_ne_zero_hyp_2022, h_le_hyp_9318, hL]
  ·
    have polynomial_rings_eq_lem_1442 : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have core_arithmetic_eq_zero_lem_70 : (fun l => (Y l : F) / (q : F) ^ e l) ∘ Sum.inl = fun l => (c.z l : F) / (q : F) ^ (c.w l * i) := by
      funext l; simp only [Function.comp_apply, coeffDef_70, complexAnalyticDef_58]
    have hΛ : ∀ f, aeval (fun l => (c.z l : F) / (q : F) ^ (c.w l * i)) (c.Λ f) =
        ((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i) :=
      fun f => witt_subspace_eq_of_mvpoly_poly_lem_76 _ _ _ _ _ (c.lead f).1.2.2.1
    have h_le_hyp_6390 : combinatoricsGraphDef_120 ≤ eT := by rw [h_step_hyp_62042]; exact h_le_hyp_14274.trans (Nat.le_add_right _ _)
    intro j
    rcases j with j | _ | ⟨f, ψ, _ | _⟩
    · obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
      simp only [mvpolyPolyAbsDef_66]
      rw [aeval_rename, core_arithmetic_eq_zero_lem_70, witt_subspace_eq_of_mvpoly_poly_lem_76 c.w c.z (q : F) i D hD.2.2.1, hz]
      simp
    · simp only [mvpolyPolyAbsDef_66, map_sub, map_mul, map_sum, aeval_X, aeval_rename, core_arithmetic_eq_zero_lem_70, hΛ]
      simp only [h_eq_hyp_8952, core_arithmetic_le_lem_5014, polynomial_rings_eq_of_mvpoly_poly_lem_408, mvpolyPolyMvpolyDef_202, h_step_hyp_9726, h_step_hyp_24720, artinGaloisDef_1546, h_step_hyp_9164, core_arithmetic_le_lem_4344, eB]
      have hx : ∀ f, i + (e0 + (10 * k ^ 3 - c.E - c.lam f) * i + c.lam f * i) = eT := fun f => by
        have h1 : 10 * k ^ 3 - c.E - c.lam f + 1 + c.lam f = 10 * k ^ 3 - c.E + 1 := by have := h_step_hyp_4898 f; omega
        rw [h_step_hyp_62042, ← h1]; ring
      have t1 : ∀ f, (H.M : F) / (q : F) ^ i * (((β * H.y f : 𝓞 F) : F) / (q : F) ^ (e0 + (10 * k ^ 3 - c.E - c.lam f) * i) *
          (((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i))) =
          ((H.M * (β * H.y f * aeval c.z (c.Λ f)) : 𝓞 F) : F) / (q : F) ^ eT := fun f => by
        rw [witt_subspace_eq_lem_2836 _ _ rfl, witt_subspace_eq_lem_2836 _ _ (hx f)]; push_cast; ring
      have t2 : ∀ f, ((B f : 𝓞 F) : F) / (q : F) ^ (eT - c.lam f * i) *
          (((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i)) =
          ((B f * aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ eT := fun f => by
        rw [witt_subspace_eq_lem_2836 _ _ (Nat.sub_add_cancel (h_le_hyp_6888 f))]; push_cast; ring
      have matrix_linear_le_lem_2088 : (PolynomialRingsNs498 : F) / (q : F) ^ (eT - combinatoricsGraphDef_120) * ((H.U : F) / (q : F) ^ combinatoricsGraphDef_120) = ((PolynomialRingsNs498 * H.U : 𝓞 F) : F) / (q : F) ^ eT := by
        rw [witt_subspace_eq_lem_2836 _ _ (Nat.sub_add_cancel h_le_hyp_6390)]; push_cast; ring
      rw [Finset.mul_sum]
      simp only [t1, t2, matrix_linear_le_lem_2088]
      rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      have key : (∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f))) - PolynomialRingsNs498 * H.U - ∑ f, B f * aeval c.z (c.Λ f) = 0 := by
        have h2 : ∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f)) = H.M * (∑ f, H.y f * aeval c.z (c.Λ f)) * β := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
        rw [h2, h_step_hyp_26574]; ring
      have := congrArg ((↑) : 𝓞 F → F) key
      push_cast at this ⊢
      exact this
    · by_cases h : ψ ∈ c.use f
      · simp only [mvpolyPolyAbsDef_66, if_pos h]
        have hμ := (c.term f ψ h).1
        have h_eq_hyp_9392 : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, map_add, map_one, aeval_X, aeval_rename, core_arithmetic_eq_zero_lem_70,
          witt_subspace_eq_of_mvpoly_poly_lem_76 c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [polynomial_rings_eq_lem_7108, em, artinGaloisDef_1546, h_step_hyp_9164, coreArithmeticDef_928, zmodDef_270, polynomial_rings_eq_of_mvpoly_poly_lem_408, mvpolyPolyMvpolyDef_202, if_pos h, min_eq_left h_eq_hyp_9392]
        have h_eq_hyp_3080 : e0 + (10 * k ^ 3 - c.E - c.lam f) * i + c.mu f ψ * i =
            e0 + (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * i := by ring
        rw [witt_subspace_eq_lem_2836 _ _ (Nat.sub_add_cancel h_le_hyp_14274), witt_subspace_eq_lem_2836 _ _ h_eq_hyp_3080, pow_add]
        rw [h_step_hyp_31898]
        field_simp
        push_cast
        ring
      · simp only [mvpolyPolyAbsDef_66, if_neg h, map_zero]
    · by_cases h : ψ ∈ c.use f
      · simp only [mvpolyPolyAbsDef_66, if_pos h]
        have hμ := (c.term f ψ h).1
        have h_eq_hyp_9392 : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, aeval_X, aeval_rename, core_arithmetic_eq_zero_lem_70, witt_subspace_eq_of_mvpoly_poly_lem_76 c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [core_arithmetic_le_lem_4344, eB, vA, eA, if_pos h, artinGaloisDef_1546, h_step_hyp_9164, min_eq_left h_eq_hyp_9392]
        have hle : combinatoricsGraphDef_120 ≤ eT - c.lam f * i + c.mu f ψ * i := (h_le_hyp_14274.trans (h_le_hyp_70 f)).trans (Nat.le_add_right _ _)
        rw [witt_subspace_eq_lem_2836 _ _ rfl, witt_subspace_eq_lem_2836 _ _ (Nat.sub_add_cancel hle), ← sub_div,
          div_eq_zero_iff]
        left
        have := congrArg ((↑) : 𝓞 F → F) (ha f ψ h)
        push_cast at this ⊢
        rw [this]; ring
      · simp only [mvpolyPolyAbsDef_66, if_neg h, map_zero]

end Arithmetic2.Flat
