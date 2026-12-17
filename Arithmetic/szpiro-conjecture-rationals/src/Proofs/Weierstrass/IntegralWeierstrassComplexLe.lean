module
public import Proofs.General.AuxLemmas1289

namespace AuxNs3019

open Real Filter Topology UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem card_le_lem_293 (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * √(n : ℝ) := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n.sqrt ∪ (Finset.Icc 1 n.sqrt).image (n / ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨e, he⟩, hn⟩ := hd
    have aux_sym_6653 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    rcases Nat.le_sqrt_of_eq_mul he with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨aux_sym_6653, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨he0, h⟩, ?_⟩)
      rw [he, Nat.mul_div_cancel _ he0]
  have hcard : n.divisors.card ≤ 2 * n.sqrt := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_image_le (s := Finset.Icc 1 n.sqrt) (f := (n / ·))
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1 h2
    omega
  calc (n.divisors.card : ℝ) ≤ ((2 * n.sqrt : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * √(n : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)

private theorem complex_norm_le_lem_56 (a : ℕ → ℤ) (ha : cardDef_11 a) {s : ℂ}
    (hs : 4 ≤ s.re) (n : ℕ) :
    ‖LSeries.term (fun n => (a n : ℂ)) s n‖ ≤ 2 / ((n : ℝ) ^ 3) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have aux_sym_1930 : (0 : ℝ) < n := by linarith
    have h1 : ‖(a n : ℂ)‖ ≤ 2 * n := by
      rw [Complex.norm_intCast]
      calc |(a n : ℝ)| ≤ n.divisors.card * √(n : ℝ) := ha n
        _ ≤ 2 * √(n : ℝ) * √(n : ℝ) := by
          gcongr; exact card_le_lem_293   n
        _ = 2 * n := by rw [mul_assoc, Real.mul_self_sqrt aux_sym_1930.le]
    have h2 : (n : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
    have h3 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 : ℕ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖(a n : ℂ)‖ * (n : ℝ) ^ 3 ≤ 2 * n * n ^ 3 := by gcongr
      _ = 2 * (n : ℝ) ^ (4 : ℝ) := by rw [h3]; ring
      _ ≤ 2 * (n : ℝ) ^ s.re := by gcongr

private theorem sum_le_lem_405 : ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) ≤ 1 / 2 := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, 2 / (((i : ℝ) + 2) ^ 3) ≤
      1 / 2 - 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hx : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have he : 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) - 1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) =
          2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        field_simp; ring
      have hb : 2 / (((N : ℝ) + 2) ^ 3) ≤ 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have hc : 1 / ((((N + 1 : ℕ) : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) + 2)) =
          1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        push_cast; ring_nf
      rw [hc]
      linarith
  exact Real.tsum_le_of_sum_range_le (fun n => by positivity)
    fun N => (key N).trans (sub_le_self _ (by positivity))

private theorem norm_le_of_complex_lem_170 (a : ℕ → ℤ) (G : ℂ → ℂ) (h1 : a 1 = 1) (ha : cardDef_11 a)
    (hG : complexDerivDef_29 a G) (s : ℂ) (hs : 4 ≤ s.re) : ‖G s - 1‖ ≤ 1 / 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, T = LSeries.term (fun n => (a n : ℂ)) s := ⟨_, rfl⟩
  have hb : ∀ n : ℕ, ‖T (n + 2)‖ ≤ 2 / (((n : ℝ) + 2) ^ 3) := fun n => by
    have := complex_norm_le_lem_56 a ha hs (n + 2)
    rw [hT]; push_cast at this; exact this
  have hsum : Summable fun n : ℕ => 2 / (((n : ℝ) + 2) ^ 3) := by
    have h := (summable_nat_add_iff 2).2 ((Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num))
    refine (h.mul_left 2).congr fun n => ?_
    push_cast; ring
  have h_step_53037 : Summable fun n => ‖T (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  have hT' : Summable T := (summable_nat_add_iff 2).1 (Summable.of_norm h_step_53037)
  have h_step_22058 : G s = 1 + ∑' n, T (n + 2) := by
    rw [hG.2 s (by linarith), LSeries, ← hT, ← hT'.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, hT, h1]
  rw [h_step_22058, add_sub_cancel_left]
  calc ‖∑' n, T (n + 2)‖ ≤ ∑' n, ‖T (n + 2)‖ := norm_tsum_le_tsum_norm h_step_53037
    _ ≤ ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) := h_step_53037.tsum_le_tsum hb hsum
    _ ≤ 1 / 2 := sum_le_lem_405

private theorem le_of_weierstrass_lem_7 (W : WeierstrassCurve ℤ) : 1 ≤ aux_sym_5228 W := by
  unfold aux_sym_5228 prodDef_40
  refine Finset.one_le_prod fun p hp => ?_
  have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
  split_ifs
  · exact Nat.one_le_pow _ _ (by omega)
  · omega

private theorem complex_lt_of_deriv_lem_3 {a : ℕ → ℤ} {G L : ℂ → ℂ} {σ : ℝ} (hG : complexDerivDef_29 a G)
    (hL : DifferentiableOn ℂ L {s : ℂ | σ < s.re})
    (h_step_8232 : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => (a n : ℂ)) s) (hσ : σ < 1) :
    Set.EqOn L G {s : ℂ | σ < s.re} := by
  have hU : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h_step_20551 : AnalyticOnNhd ℂ L {s : ℂ | σ < s.re} := hL.analyticOnNhd hU
  have h_step_16401 : AnalyticOnNhd ℂ G {s : ℂ | σ < s.re} :=
    (hG.1.differentiableOn).analyticOnNhd hU
  have h3 : (3 : ℂ) ∈ {s : ℂ | σ < s.re} := by
    change σ < (3 : ℂ).re
    norm_num; linarith
  refine h_step_20551.eqOn_of_preconnected_of_eventuallyEq h_step_16401 (convex_halfSpace_re_gt σ).isPreconnected
    h3 ?_
  have hV : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hV.mem_nhds (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with s hs
  have hs' : 2 < s.re := hs
  rw [h_step_8232 s (by linarith), hG.2 s hs']

private theorem log_le_lem_464 : Real.log 110592 ≤ 12 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he := Real.exp_one_gt_d9
  calc (110592 : ℝ) ≤ 2.7 ^ 12 := by norm_num
    _ ≤ Real.exp 1 ^ 12 := by gcongr; linarith
    _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num

private theorem log_le_lem_725 {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (h : M ≤ 110592 * N) :
    1 + Real.log M ≤ 13 + Real.log N := by
  have h1 : Real.log M ≤ Real.log (110592 * N) := Real.log_le_log (by linarith) h
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  linarith [log_le_lem_464]

private theorem aux_le_lem_6623 {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (h : M ≤ 110592 * N) :
    M ^ (1 / 4 : ℝ) ≤ 19 * N ^ (1 / 4 : ℝ) := by
  have h_step_9170 : (19 : ℝ) = ((19 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  calc M ^ (1 / 4 : ℝ) ≤ ((19 : ℝ) ^ (4 : ℝ) * N) ^ (1 / 4 : ℝ) := by
        apply Real.rpow_le_rpow hM _ (by norm_num)
        have : (19 : ℝ) ^ (4 : ℝ) = 130321 := by norm_num
        rw [this]; nlinarith
    _ = 19 * N ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by positivity) hN, ← h_step_9170]

private theorem exp_log_le_lem_3 {M N : ℝ} (hM : 1 ≤ M) (hN : 0 ≤ N) (h : M ≤ 110592 * N) (n : ℕ) :
    Real.exp (Real.log M / (n + 1)) ≤ 110592 * N ^ (1 / (n + 1 : ℝ)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hn]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [show Real.log M / (n + 1) = Real.log M * (1 / (n + 1 : ℝ)) by ring,
    ← Real.rpow_def_of_pos (by linarith)]
  calc M ^ (1 / (n + 1 : ℝ)) ≤ (110592 * N) ^ (1 / (n + 1 : ℝ)) :=
        Real.rpow_le_rpow (by linarith) h (by positivity)
    _ = (110592 : ℝ) ^ (1 / (n + 1 : ℝ)) * N ^ (1 / (n + 1 : ℝ)) :=
        Real.mul_rpow (by norm_num) hN
    _ ≤ (110592 : ℝ) ^ (1 : ℝ) * N ^ (1 / (n + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hn1)
          (by positivity)
    _ = 110592 * N ^ (1 / (n + 1 : ℝ)) := by rw [Real.rpow_one]

private theorem complex_of_weierstrass_lem_2 (W : WeierstrassCurve ℤ) :
    auxDef_564 (W.map (Int.castRingHom ℂ)) =
      max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) := by
  simp only [auxDef_564, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast,
    Complex.norm_intCast, sq_abs]

private theorem lt_of_weierstrass_lem_14 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < auxDef_564 (W.map (Int.castRingHom ℂ)) := by
  rw [complex_of_weierstrass_lem_2]
  simp only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast]
  by_contra hle
  rw [not_lt] at hle
  have h4 : |(W.c₄ : ℝ)| ^ 3 ≤ 0 := (le_max_left _ _).trans hle
  have aux_sym_10106 : (W.c₆ : ℝ) ^ 2 ≤ 0 := (le_max_right _ _).trans hle
  have h_step_8279 : (W.c₄ : ℝ) = 0 := by
    have := pow_eq_zero_iff (n := 3) (a := |(W.c₄ : ℝ)|) (by norm_num) |>.1
      (le_antisymm h4 (by positivity))
    exact abs_eq_zero.1 this
  have h_step_46974 : (W.c₆ : ℝ) = 0 := by nlinarith [sq_nonneg (W.c₆ : ℝ)]
  have hrel := W.c_relation
  have h0 : (1728 : ℝ) * W.Δ = 0 := by
    have : ((1728 * W.Δ : ℤ) : ℝ) = ((W.c₄ ^ 3 - W.c₆ ^ 2 : ℤ) : ℝ) := by rw [hrel]
    push_cast at this
    rw [this, h_step_8279, h_step_46974]; ring
  exact hΔ (by exact_mod_cast (mul_eq_zero.1 h0).resolve_left (by norm_num))

private theorem le_of_integral_weierstrass_lem (hSA : weierstrassComplexDef_35) (h_step_33053 : weierstrassDef_37)
    (hSP : weierstrassComplexNormDef_2) {ε K : ℝ} (hε : 0 < ε) (h_step_55810 : ε < 1 / 5) (hK : 1 ≤ K)
    (hA : aux_sym_4157.NaturalInequalityAtInternal ε K) {W : WeierstrassCurve ℤ} {Λ : PeriodPair} {Ω : ℝ} (hΔ : W.Δ ≠ 0)
    (aux_sym_2099 : IsGloballyMinimalInternal W) (hg₂ : Λ.g₂ = (W.c₄ : ℂ) / 12) (hg₃ : Λ.g₃ = (W.c₆ : ℂ) / 216)
    (h_step_54887 : (∃ ω ∈ Λ.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) ∨
      Ω = 2 * ∫ x in {x : ℝ | 0 < 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆},
        (Real.sqrt (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆))⁻¹) :
    1 ≤ 3 * aux_sym_7981 ε K (aux_sym_5228 W) * Ω := by
  set S := auxDef_564 (W.map (Int.castRingHom ℂ)) with hS
  have hS0 : 0 < S := lt_of_weierstrass_lem_14 W hΔ
  have h_step_16524 : S ^ (1 / 12 : ℝ) ≤ aux_sym_7981 ε K (aux_sym_5228 W) := hSA ε K hε h_step_55810 hK hA W hΔ aux_sym_2099
  have hinv : S ^ (1 / 12 : ℝ) * S ^ (-(1 / 12 : ℝ)) = 1 := by
    rw [← Real.rpow_add hS0]; norm_num
  have hpos : 0 < S ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have aux_sym_8976 : (1 / 3) * S ^ (-(1 / 12 : ℝ)) ≤ Ω := by
    rcases h_step_54887 with ⟨ω, hω, h_step_2164, rfl⟩ | h_step_54887
    · have hL : weierstrassComplexDef_10 (W.map (Int.castRingHom ℂ)) Λ := by
        refine ⟨?_, ?_⟩
        · rw [hg₂, WeierstrassCurve.map_c₄, eq_intCast]
        · rw [hg₃, WeierstrassCurve.map_c₆, eq_intCast]
      have h1 := hSP _ Λ hL ω hω h_step_2164
      have h2 : 0 ≤ S ^ (-(1 / 12 : ℝ)) := (Real.rpow_pos_of_pos hS0 _).le
      linarith
    · have h_step_49070 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
        rw [WeierstrassCurve.map_Δ, eq_intCast]; exact_mod_cast hΔ
      have h1 := h_step_33053 _ h_step_49070
      rw [← complex_of_weierstrass_lem_2] at h1
      have h2 : integralWeierstrassDef (W.map (Int.castRingHom ℝ)) = Ω := by
        rw [h_step_54887]
        simp only [integralWeierstrassDef, aux_sym_6085, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
          WeierstrassCurve.map_b₆, eq_intCast]
      rw [h2] at h1
      exact h1
  have h_step_16064 : 0 < Ω := lt_of_lt_of_le (by positivity) aux_sym_8976
  calc (1 : ℝ) = 3 * S ^ (1 / 12 : ℝ) * ((1 / 3) * S ^ (-(1 / 12 : ℝ))) := by
        rw [show 3 * S ^ (1 / 12 : ℝ) * ((1 / 3) * S ^ (-(1 / 12 : ℝ))) =
          S ^ (1 / 12 : ℝ) * S ^ (-(1 / 12 : ℝ)) by ring, hinv]
    _ ≤ 3 * S ^ (1 / 12 : ℝ) * Ω := by gcongr
    _ ≤ 3 * aux_sym_7981 ε K (aux_sym_5228 W) * Ω := by gcongr

private theorem aux_le_lem_7462 {D X B R Ω : ℝ} (hD : D ≤ X) (hX : 0 ≤ X) (hB : 3 * X ≤ B)
    (h3 : 1 ≤ 3 * R * Ω) : D ≤ B * R * Ω := by
  have h_step_15249 : 0 ≤ R * Ω := by nlinarith
  calc D ≤ X := hD
    _ ≤ X * (3 * R * Ω) := le_mul_of_one_le_right hX h3
    _ = (3 * X) * (R * Ω) := by ring
    _ ≤ B * (R * Ω) := mul_le_mul_of_nonneg_right hB h_step_15249
    _ = B * R * Ω := by ring

private theorem aux_le_lem_6195 {c e T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (he : e ≤ 110592 * T) :
    3 * (c * e) ≤ 10 ^ 6 * c * T := by
  nlinarith [mul_le_mul_of_nonneg_left he hc, mul_nonneg hc hT]

private theorem deriv_eq_of_complex_lem_3 {L G : ℂ → ℂ} {σ : ℝ} (hσ : σ < 1)
    (h_step_22934 : Set.EqOn L G {s : ℂ | σ < s.re}) (r : ℕ) :
    iteratedDeriv r L 1 = iteratedDeriv r G 1 := by
  have hU : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1 : (1 : ℂ) ∈ {s : ℂ | σ < s.re} := by
    change σ < (1 : ℂ).re
    simpa using hσ
  have aux_sym_398 : L =ᶠ[𝓝 1] G := by
    filter_upwards [hU.mem_nhds h1] with s hs using h_step_22934 hs
  exact aux_sym_398.iteratedDeriv_eq r

private theorem complex_le_of_weierstrass_deriv_lem (aux_sym_2575 : auxDef_12913) (h_step_6363 : weierstrassDef_57)
    (aux_sym_3307 : complexDef_469) (hLE : AuxNs1978) (hCB : AuxNs4869)
    {W : WeierstrassCurve ℤ} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {w : ℤ} {σ : ℝ} {L : ℂ → ℂ}
    (hΔ : W.Δ ≠ 0) (aux_sym_2099 : IsGloballyMinimalInternal W) (hM : 1 ≤ M)
    (hf : ∀ n : ℕ, (qExpansion 1 f).coeff n = (((W.baseChange ℚ).LFunction n : ℤ) : ℂ))
    (hw : w = 1 ∨ w = -1) (hfr : ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
      f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ)
    (hσ : σ < 1) (hL : DifferentiableOn ℂ L {s : ℂ | σ < s.re})
    (h_step_8232 : ∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) :
    ∃ G : ℂ → ℂ, complexDerivDef_29 (W.baseChange ℚ).LFunction G ∧
      Set.EqOn L G {s : ℂ | σ < s.re} ∧ cardDef_11 (W.baseChange ℚ).LFunction ∧
      (W.baseChange ℚ).LFunction 1 = 1 ∧ complexDef_604 f ∧
      (M : ℝ) ≤ 110592 * (aux_sym_5228 W : ℝ) := by
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : weierstrassPrimeDef_23 W a := hLE W hΔ aux_sym_2099
  have hR : cardDef_11 a := hCB W a hE
  have h_step_36023 : AuxNs4803 f a := hf
  have h_step_34781 : complexDef_604 f := by
    rcases hw with rfl | rfl
    · exact ⟨1, fun τ τ' h => by simpa using hfr τ τ' h⟩
    · exact ⟨-1, fun τ τ' h => by simpa using hfr τ τ' h⟩
  have h_step_22483 : primeDef_160 a M := aux_sym_2575 M f a hM h_step_36023 (by rw [hE.2.1]; norm_num) h_step_34781
  have hdvd : M ∣ 2 ^ 12 * 3 ^ 3 * aux_sym_5228 W := h_step_6363 W a M hΔ hE h_step_22483
  have h_step_35219 : M ≤ 110592 * aux_sym_5228 W := by
    have hpos : 0 < 2 ^ 12 * 3 ^ 3 * aux_sym_5228 W :=
      Nat.mul_pos (by norm_num) (le_of_weierstrass_lem_7 W)
    have := Nat.le_of_dvd hpos hdvd
    norm_num at this ⊢; exact this
  obtain ⟨G, hG⟩ := (aux_sym_3307 M f a hM h_step_36023).1
  refine ⟨G, hG, complex_lt_of_deriv_lem_3 hG hL h_step_8232 hσ, hR, hE.2.1, h_step_34781, ?_⟩
  exact_mod_cast h_step_35219

public theorem aux_lem_30419 : auxDef_9839 := by
  intro h_step_35719 h_step_27925 aux_sym_7648 hSA h_step_33053 hSP aux_sym_2575 h_step_6363 aux_sym_3307 hLE hCB ε K hε h_step_55810 hK hA r
  constructor
  · intro W Λ M f w σ L Ω hΔ aux_sym_2099 hg₂ hg₃ hM hf hw hfr hσ hL h_step_8232 _ h_step_54887
    obtain ⟨G, hG, h_step_22934, hR, aux_sym_4153, h_step_34781, hMN⟩ :=
      complex_le_of_weierstrass_deriv_lem aux_sym_2575 h_step_6363 aux_sym_3307 hLE hCB hΔ aux_sym_2099 hM hf hw hfr hσ hL h_step_8232
    have h3 := le_of_integral_weierstrass_lem hSA h_step_33053 hSP hε h_step_55810 hK hA hΔ aux_sym_2099 hg₂ hg₃ h_step_54887
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hN1 : (1 : ℝ) ≤ (aux_sym_5228 W : ℝ) := by exact_mod_cast le_of_weierstrass_lem_7 W
    have hX := h_step_35719 r M f _ G hM hf hR hG h_step_34781
    have h_step_2446 : 0 ≤ 1 + Real.log M := by linarith [Real.log_nonneg hM1]
    have aux_sym_5417 := log_le_lem_725 hM1 hN1 hMN
    have hq := aux_le_lem_6623 (by positivity) (by positivity) hMN
    have h13 : 0 ≤ 13 + Real.log (aux_sym_5228 W) := by linarith [Real.log_nonneg hN1]
    have e1 : (M : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log M) ^ (r + 1) ≤
        (19 * (aux_sym_5228 W : ℝ) ^ (1 / 4 : ℝ)) * (13 + Real.log (aux_sym_5228 W)) ^ (r + 1) :=
      mul_le_mul hq (pow_le_pow_left₀ h_step_2446 aux_sym_5417 _) (pow_nonneg h_step_2446 _) (by positivity)
    have hP : 0 ≤ (r.factorial : ℝ) * 4 ^ r * (13 + Real.log (aux_sym_5228 W)) ^ (r + 1) *
        (aux_sym_5228 W : ℝ) ^ (1 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h13 _)) (by positivity)
    have hB : 3 * ((r.factorial : ℝ) * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) *
        (1 + Real.log M) ^ (r + 1)) ≤ 10 ^ 6 * r.factorial * 4 ^ r *
          (13 + Real.log (aux_sym_5228 W)) ^ (r + 1) * (aux_sym_5228 W : ℝ) ^ (1 / 4 : ℝ) := by
      calc 3 * ((r.factorial : ℝ) * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) *
            (1 + Real.log M) ^ (r + 1)) =
            (3 * ((r.factorial : ℝ) * 10 ^ 4 * 4 ^ r)) *
              ((M : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log M) ^ (r + 1)) := by ring
        _ ≤ (3 * ((r.factorial : ℝ) * 10 ^ 4 * 4 ^ r)) *
              ((19 * (aux_sym_5228 W : ℝ) ^ (1 / 4 : ℝ)) *
                (13 + Real.log (aux_sym_5228 W)) ^ (r + 1)) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = 570000 * ((r.factorial : ℝ) * 4 ^ r * (13 + Real.log (aux_sym_5228 W)) ^ (r + 1) *
              (aux_sym_5228 W : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ ≤ 10 ^ 6 * ((r.factorial : ℝ) * 4 ^ r * (13 + Real.log (aux_sym_5228 W)) ^ (r + 1) *
              (aux_sym_5228 W : ℝ) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hP
        _ = _ := by ring
    rw [deriv_eq_of_complex_lem_3 hσ h_step_22934 r]
    exact aux_le_lem_7462 hX (by positivity) hB h3
  · intro n W Λ M f w σ L Ω hΔ aux_sym_2099 hg₂ hg₃ hM hf hw hfr hσ hL h_step_8232 aux_sym_5944 h_step_54887
    obtain ⟨G, hG, h_step_22934, hR, aux_sym_4153, h_step_34781, hMN⟩ :=
      complex_le_of_weierstrass_deriv_lem aux_sym_2575 h_step_6363 aux_sym_3307 hLE hCB hΔ aux_sym_2099 hM hf hw hfr hσ hL h_step_8232
    have h3 := le_of_integral_weierstrass_lem hSA h_step_33053 hSP hε h_step_55810 hK hA hΔ aux_sym_2099 hg₂ hg₃ h_step_54887
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have aux_sym_6647 : ∀ s : ℂ, 1 < s.re → G s ≠ 0 := fun s hs => by
      rw [← h_step_22934 (show σ < s.re by linarith)]
      exact aux_sym_5944 s hs
    have hX := aux_sym_7648 r n G (Real.log M) (Real.log_nonneg hM1) hG.1 aux_sym_6647
      (norm_le_of_complex_lem_170 _ G aux_sym_4153 hR hG) (h_step_27925 M f _ G hM hf hR hG)
    have aux_sym_4200 := exp_log_le_lem_3 hM1 (Nat.cast_nonneg (aux_sym_5228 W)) hMN n
    have hB := aux_le_lem_6195 (Nat.cast_nonneg (auxDef_7102 r n))
      (by positivity) aux_sym_4200
    rw [deriv_eq_of_complex_lem_3 hσ h_step_22934 r]
    exact aux_le_lem_7462 hX (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hB h3

end AuxNs3019
