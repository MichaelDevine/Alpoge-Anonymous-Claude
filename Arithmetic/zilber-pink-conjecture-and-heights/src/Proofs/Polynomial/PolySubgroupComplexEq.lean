import Mathlib
import Proofs.Polynomial.PolyComplexAnalyticNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.P.AuxNs1651

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem eq_of_complex_lem_936 (x : ℂ) (k : ℤ) : aux_sym_2758 (x - k) = aux_sym_2758 x := by
  unfold aux_sym_2758
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x - k) =
      2 * Real.pi * Complex.I * x + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem eq_of_complex_lem_365 (k : ℤ) {w : ℂ} (hw : w ∈ AuxNs14) : aux_sym_1354 (ModularGroup.T ^ k) w = w + k := by
  have h := complex_eq_lem_405 (ModularGroup.T ^ k) ⟨w, hw⟩
  rw [ModularGroup.coe_T_zpow_smul_eq] at h
  exact h

theorem complex_eq_lem_361 (M : ℕ+) (aux_sym_2778 : ℝ) (w : ℂ) (a : ℝ) (ha : a * M = w.re) :
    (M : ℂ) * (((a : ℝ) : ℂ) + Complex.I * ((w.im / M - aux_sym_2778 : ℝ) : ℂ)) +
      Complex.I * ((M : ℂ) * aux_sym_2778) = w := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast PNat.ne_zero M
  apply Complex.ext
  · simp
    linarith [mul_comm a (M : ℝ)]
  · simp
    field_simp
    ring

theorem aux_lem_22534 : aux_sym_3402 1 (AuxNs4916.complexAnalyticDef_4 aux_sym_10283 aux_sym_1422.J.aux_lem_6848.2.2.2.1) := by
  intro p hp aux_sym_398
  have hJ1 := aux_sym_1422.J.aux_lem_6848
  obtain ⟨aux_sym_3415, C, h_step_33655⟩ := hJ1.2.2.2.2.2
  have hfB := AuxNs4916.nhds_of_complex_analytic_lem_3 aux_sym_10283 hJ1.2.2.2.1
  have hf1 : aux_sym_262 (1 : AuxStruct4) =ᶠ[𝓝 0] 1 := nhds_of_complex_lem_13 _ _ rfl
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp (aux_sym_398.and (hfB.and hf1))
  obtain ⟨h_step_24939, h_step_5794, h_step_47049⟩ := norm_le_lem_258 hε
  set Y' := max (max h_step_24939 aux_sym_3415) 0 with hY'
  have aux_sym_5102 : ∀ z : ℂ, Y' < z.im → p.eval (aux_sym_5590 z) = 0 := by
    intro z hz
    have h1 : h_step_24939 ≤ z.im := by linarith [le_max_left h_step_24939 aux_sym_3415, le_max_left (max h_step_24939 aux_sym_3415) 0]
    have h2 : aux_sym_3415 ≤ z.im := by linarith [le_max_right h_step_24939 aux_sym_3415, le_max_left (max h_step_24939 aux_sym_3415) 0]
    obtain ⟨hn, hB, h_step_48525⟩ := hb (show dist (aux_sym_2758 z) 0 < ε by rw [dist_zero_right]; exact h_step_47049 z h1)
    have hB' : aux_sym_262 (AuxNs4916.complexAnalyticDef_4 aux_sym_10283 hJ1.2.2.2.1) (aux_sym_2758 z) = aux_sym_10283 (aux_sym_2758 z) := hB
    have h_step_16367 : aux_sym_262 (1 : AuxStruct4) (aux_sym_2758 z) = 1 := h_step_48525
    have hj := (h_step_33655 z h2).1
    have aux_sym_8036 : aux_sym_10283 (aux_sym_2758 z) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact zero_ne_one hj
    have hn2 : ¬(aux_sym_262 (AuxNs4916.complexAnalyticDef_4 aux_sym_10283 hJ1.2.2.2.1) (aux_sym_2758 z) ≠ 0 ∧
        p.eval (aux_sym_262 (1 : AuxStruct4) (aux_sym_2758 z) / aux_sym_262 (AuxNs4916.complexAnalyticDef_4 aux_sym_10283 hJ1.2.2.2.1) (aux_sym_2758 z)) ≠ 0) := hn
    rw [hB', h_step_16367] at hn2
    have aux_sym_1515 : 1 / aux_sym_10283 (aux_sym_2758 z) = aux_sym_5590 z := by
      rw [one_div]
      exact (eq_inv_of_mul_eq_one_left hj).symm
    rw [aux_sym_1515] at hn2
    by_contra hc
    exact hn2 ⟨aux_sym_8036, hc⟩
  have hUo : IsOpen {z : ℂ | Y' < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h_step_54005 : {z : ℂ | Y' < z.im} ⊆ AuxNs14 := fun z hz => by
    show 0 < z.im
    have : (0 : ℝ) ≤ Y' := le_max_right _ _
    exact lt_of_le_of_lt this hz
  have hUne : ({z : ℂ | Y' < z.im}).Nonempty := ⟨Complex.I * ((Y' + 1 : ℝ) : ℂ), by simp⟩
  refine of_complex_lem_266 hJ1 hUo h_step_54005 hUne ((Polynomial.finite_setOf_isRoot hp).subset ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact aux_sym_5102 z hz

theorem aux_lem_6408 (h_step_7660 : auxDef_10666) : aux_decl_800 := by
  classical
  intro n V i hi
  have hJ1 := aux_sym_1422.J.aux_lem_6848
  obtain ⟨aux_sym_3415, C, h_step_33655⟩ := hJ1.2.2.2.2.2
  set h_step_14586 := AuxNs4916.complexAnalyticDef_4 aux_sym_10283 hJ1.2.2.2.1 with h_step_9526
  obtain ⟨M, h_step_13202, -, h_step_20283⟩ := aux_sym_216 h_step_7660 V i hi 1 h_step_14586 aux_lem_22534
  have aux_sym_7333 : (M : ℕ) ≠ 0 := PNat.ne_zero M
  have hMr : (0 : ℝ) < M := by exact_mod_cast PNat.pos M
  have hfB := AuxNs4916.nhds_of_complex_analytic_lem_3 aux_sym_10283 hJ1.2.2.2.1
  have hf1 : aux_sym_262 (1 : AuxStruct4) =ᶠ[𝓝 0] 1 := nhds_of_complex_lem_13 _ _ rfl
  obtain ⟨h_step_49238, aux_sym_3785, hb1⟩ := Metric.eventually_nhds_iff.mp (hfB.and hf1)
  obtain ⟨h_step_24939, -, h_step_47049⟩ := norm_le_lem_258 aux_sym_3785
  set aux_sym_2778 := max h_step_13202 1 with h_step_21946
  have h_step_21818 : 1 ≤ aux_sym_2778 := le_max_right _ _
  set h_step_45438 : ℂ → ℂ := fun _ => Complex.I * ((M : ℂ) * aux_sym_2778) with h_step_32295
  have h_step_38643 : ∀ q, (h_step_45438 q).im = M * aux_sym_2778 := fun q => by simp [h_step_32295]
  obtain ⟨aux_sym_5487, h_step_48839, h_step_45365⟩ := h_step_20283 aux_sym_2778 (le_max_left _ _) M h_step_45438 (differentiableOn_const _)
    ⟨‖Complex.I * ((M : ℂ) * aux_sym_2778)‖, fun _ _ => le_rfl⟩
    ⟨M * aux_sym_2778, by positivity, fun q _ => (h_step_38643 q).ge⟩
  obtain ⟨aux_sym_9424, h_step_39829⟩ := complex_le_of_mvpoly_finset_lem hJ1 aux_sym_5487 V.G
  set aux_sym_990 := max aux_sym_9424 1 with h_step_23437
  have h_step_28613 : 1 ≤ aux_sym_990 := le_max_right _ _
  set Y := max (M * (aux_sym_990 + aux_sym_2778)) (max h_step_24939 aux_sym_3415) with h_step_47949
  have h_step_11827 : ∀ β ∈ aux_sym_5487, ∀ u : ℂ, β.β u i = (M : ℂ) * u + Complex.I * ((M : ℂ) * aux_sym_2778) := by
    intro β hβ u
    obtain ⟨he, hφ, -⟩ := h_step_48839 β hβ
    simp [AuxStruct203.β, he, hφ, h_step_32295]
  have h_step_17290 : ∀ β ∈ aux_sym_5487, ∀ w : ℂ, M * aux_sym_2778 < w.im → ∃ u ∈ AuxNs14, β.β u i = w := by
    intro β hβ w hw
    refine ⟨((w.re / M : ℝ) : ℂ) + Complex.I * ((w.im / M - aux_sym_2778 : ℝ) : ℂ), ?_, ?_⟩
    · show 0 < (((w.re / M : ℝ) : ℂ) + Complex.I * ((w.im / M - aux_sym_2778 : ℝ) : ℂ)).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      rw [sub_pos, lt_div_iff₀ hMr]
      linarith
    · rw [h_step_11827 β hβ]
      exact complex_eq_lem_361 M aux_sym_2778 w _ (by field_simp)
  have aux_sym_3171 : ∀ β ∈ aux_sym_5487, ∀ u : ℂ, aux_sym_990 ≤ u.im → aux_sym_3524 (β.β u) ∈ V.V → Over β V := by
    intro β hβ u hu hV
    refine aux_lem_6010 V β i (fun k hk => ?_) ?_ (h_step_39829 β hβ u (le_trans (le_max_left _ _) hu) hV)
    · obtain ⟨-, -, hc⟩ := h_step_48839 β hβ
      obtain ⟨he, w, hw⟩ := hc k hk
      exact ⟨he, w, fun u _ => by simp [AuxStruct203.β, he, hw]⟩
    · have hUo : IsOpen {w : ℂ | M * aux_sym_2778 < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have h_step_54005 : {w : ℂ | M * aux_sym_2778 < w.im} ⊆ AuxNs14 := fun w hw => by
        show 0 < w.im
        have : (0 : ℝ) ≤ M * aux_sym_2778 := by positivity
        exact lt_of_le_of_lt this hw
      have hUne : ({w : ℂ | M * aux_sym_2778 < w.im}).Nonempty :=
        ⟨Complex.I * ((M * aux_sym_2778 + 1 : ℝ) : ℂ), by simp⟩
      refine (of_complex_lem_266 hJ1 hUo h_step_54005 hUne).mono (Set.image_mono ?_)
      intro w hw
      obtain ⟨u, hu, h_step_29485⟩ := h_step_17290 β hβ w hw
      exact ⟨u, hu, h_step_29485⟩
  have h_step_9368 : M * (aux_sym_990 + aux_sym_2778) ≤ Y := le_max_left _ _
  refine ⟨Y, ↑(aux_sym_5487.filter (fun β => Over β V)), Finset.finite_toSet _, fun β hβ => ?_, ?_,
    fun β hβ w hw => h_step_17290 β (Finset.mem_filter.mp hβ).1 w ?_⟩
  · obtain ⟨h_step_47962, hO⟩ := Finset.mem_filter.mp hβ
    refine ⟨hO, ?_⟩
    rw [(h_step_48839 β h_step_47962).1]
    exact PNat.pos M
  · intro z hz hV hzi
    have h_step_48921 : aux_sym_3415 ≤ (z i).im := by linarith [le_max_right h_step_24939 aux_sym_3415, le_max_right (M * (aux_sym_990 + aux_sym_2778)) (max h_step_24939 aux_sym_3415)]
    have h_step_40471 : h_step_24939 ≤ (z i).im := by linarith [le_max_left h_step_24939 aux_sym_3415, le_max_right (M * (aux_sym_990 + aux_sym_2778)) (max h_step_24939 aux_sym_3415)]
    set x := (z i).re / M with h_step_5469
    set aux_sym_2730 : ℤ := ⌊x⌋ * ((M : ℕ) : ℤ) with h_step_17949
    set u : ℂ := ((Int.fract x : ℝ) : ℂ) + Complex.I * (((z i).im / M - aux_sym_2778 : ℝ) : ℂ) with h_step_37092
    have hfr : Int.fract x * M = (z i - aux_sym_2730).re := by
      rw [Complex.sub_re, Complex.intCast_re, h_step_17949]
      push_cast
      rw [← Int.self_sub_floor, h_step_5469]
      field_simp
    have hzu : (M : ℂ) * u + Complex.I * ((M : ℂ) * aux_sym_2778) = z i - aux_sym_2730 := by
      have h := complex_eq_lem_361 M aux_sym_2778 (z i - aux_sym_2730) (Int.fract x) hfr
      rw [Complex.sub_im, Complex.intCast_im, sub_zero] at h
      exact h
    have h_step_55143 : u.im = (z i).im / M - aux_sym_2778 := by simp [h_step_37092]
    have h_step_18239 : aux_sym_990 ≤ u.im := by
      rw [h_step_55143, le_sub_iff_add_le, le_div_iff₀ hMr]
      linarith
    have hu0 : 0 < u.im := by linarith
    have h_step_1129 : u ∈ R := ⟨by simp [h_step_37092, Int.fract_nonneg], by
      have h := (Int.fract_lt_one x).le
      simpa [h_step_37092] using h, by linarith⟩
    have hq : aux_sym_2758 (u + Complex.I * aux_sym_2778) ^ (M : ℕ) = aux_sym_2758 (z i) := by
      rw [← eq_of_complex_lem_936 (z i) aux_sym_2730, ← hzu, ← add_zero ((M : ℂ) * u + _), show
        (M : ℂ) * u + Complex.I * ((M : ℂ) * aux_sym_2778) + 0 = ((M : ℕ) : ℂ) * (u + Complex.I * aux_sym_2778) + 0 by
          push_cast
          ring, complex_eq_lem_284]
      simp [aux_sym_2758]
    have ht : dist (aux_sym_2758 (z i)) 0 < h_step_49238 := by
      rw [dist_zero_right]
      exact h_step_47049 _ h_step_40471
    obtain ⟨hB1, h_step_11541⟩ := hb1 ht
    have h_step_46224 : aux_sym_262 h_step_14586 (aux_sym_2758 (z i)) = aux_sym_10283 (aux_sym_2758 (z i)) := hB1
    have h_step_8952 : aux_sym_262 (1 : AuxStruct4) (aux_sym_2758 (z i)) = 1 := h_step_11541
    have hj := (h_step_33655 (z i) h_step_48921).1
    have aux_sym_8036 : aux_sym_10283 (aux_sym_2758 (z i)) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact zero_ne_one hj
    obtain ⟨β, hβ, hg⟩ := h_step_45365 z hz hV u hu0 (by rw [hq, h_step_46224]; exact aux_sym_8036)
      (by rw [hq, h_step_46224, h_step_8952, one_div]; exact eq_inv_of_mul_eq_one_left hj)
    choose g hg' using hg
    let γ : Fin n → SL(2, ℤ) := fun k => if h : k = i then ModularGroup.T ^ aux_sym_2730 else g k h
    have aux_sym_6363 : z = aux_sym_47 γ (β.β u) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [aux_sym_47, γ, dif_pos rfl]
        rw [eq_of_complex_lem_365 aux_sym_2730 (mem_of_complex_lem_175 β hu0 _), h_step_11827 β hβ u, hzu]
        ring
      · simp only [aux_sym_47, γ, dif_neg hk]
        exact hg' k hk
    have h_step_52612 : aux_sym_3524 (β.β u) ∈ V.V := by
      rw [← eq_of_complex_lem_811 hJ1 γ (fun k => mem_of_complex_lem_175 β hu0 k), ← aux_sym_6363]
      exact hV
    refine ⟨β, Finset.mem_filter.mpr ⟨hβ, aux_sym_3171 β hβ u h_step_18239 h_step_52612⟩, u, h_step_1129, γ, ?_, aux_sym_6363⟩
    simp only [γ, dif_pos rfl]
    exact Subgroup.zpow_mem_zpowers _ _
  · have : (0 : ℝ) ≤ M * aux_sym_990 := by positivity
    nlinarith

end

end aux_sym_1422.P.AuxNs1651

namespace aux_sym_1422.P

theorem aux_lem_31949 (aux_sym_9446 : aux_sym_8014) : aux_sym_2948 :=
  ⟨AuxNs1651.aux_lem_30648 aux_sym_9446.2.2, AuxNs1651.aux_lem_6408 aux_sym_9446.2.2⟩

end aux_sym_1422.P
