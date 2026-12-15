import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.CoreArithmetic.ArtinGaloisNs2220CoreArithmeticEq

noncomputable section

namespace Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220

open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open PolynomialRingsNs50 (ConvexMeasureNs20)
open LinearRecurrenceNs140 (IsAnalyticNatDegNormEventuallyPred IsSeparableProdEventuallyPred)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace MatrixLinearMapsNs

section Maps

variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ}

theorem map_mul' (ρ : R →+* R') (x y : R⸨X⸩) : (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

theorem ideal_mem_of_mvpoly_poly_lem_50 (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') {y : R⸨X⸩}
    (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y.map ρ ∈ Submodule.span R' (Set.range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    have h : (0 : R⸨X⸩).map ρ = 0 := by ext n; simp
    rw [h]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h : (x + y).map ρ = x.map ρ + y.map ρ := by ext n; simp
    rw [h]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have h : (a • x).map ρ = ρ a • x.map ρ := by ext n; simp
    rw [h]; exact Submodule.smul_mem _ _ hx

theorem artin_galois_prop_lem_444 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (ρ : R →+* R') : (C.map ρ).CoreArithmeticModelNs where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one]; ext n
    show ρ ((1 : R⸨X⸩).coeff n) = _
    rw [HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj]; ext n; simp
  mvpoly_poly_submodule_exists_lem_28 j hj i hi := by
    show ρ ((C.f j).coeff _) = _
    rw [hC.mvpoly_poly_submodule_exists_lem_28 j hj i hi]; split_ifs <;> simp
  mul i j := by
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← map_mul']
    exact ideal_mem_of_mvpoly_poly_lem_50 C ρ (hC.mul i j)

theorem matrix_linear_prop_lem_74 {S₀ : Finset ℕ} {C : CoreArithmeticNs2430 R g} (hC : C.IsForm S₀) (ρ : R →+* R') :
    (C.map ρ).IsForm S₀ := by
  refine ⟨artin_galois_prop_lem_444 hC.1 ρ, ?_, ⟨?_, ?_⟩, hC.2.2.2⟩
  · intro j w hw
    show ρ (C.c j w) = 0
    rw [hC.2.1 j w hw, map_zero]
  · ext n
    show ρ ((C.f (2 * g)).coeff n) = _
    rw [hC.2.2.1.1, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  · intro h hh hgp
    show ρ ((C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ))) = 0
    rw [hC.2.2.1.2 h hh hgp, map_zero]

end Maps

theorem val_eq_lem_350 {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

section Values

variable {K : Type} [Field K] (O : ValuationSubring K) (s : Kˣ)

theorem val_lt_lem_6 (n : ℤ) : O.valuation ((s ^ n : Kˣ) : K) = O.valuation (s : K) ^ n := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀]

theorem supp_lt_lem_16 : 0 < O.valuation (s : K) :=
  zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 s.ne_zero)

variable {O s}

theorem core_arithmetic_iff_lem_630 (hs : O.valuation (s : K) < 1) (a b : ℤ) :
    O.valuation (s : K) ^ a ≤ O.valuation (s : K) ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (supp_lt_lem_16 O s) hs

theorem matrix_linear_eq_of_val_lem_2 (hs : O.valuation (s : K) < 1) {a b : ℤ}
    (h : O.valuation (s : K) ^ a = O.valuation (s : K) ^ b) : a = b :=
  le_antisymm ((core_arithmetic_iff_lem_630 hs b a).1 h.ge) ((core_arithmetic_iff_lem_630 hs a b).1 h.le)

theorem matrix_linear_le_lem_20 (hs : O.valuation (s : K) < 1) {ι ι' : Type} {a : ι → K} {b : ι' → K}
    {n n' : ℤ} (ha : IsValExistsPred64 O s a n) (hb : IsValExistsPred64 O s b n')
    (h : ∀ l, ∃ l', O.valuation (a l) ≤ O.valuation (b l')) : n' ≤ n := by
  obtain ⟨l, hl⟩ := ha.2
  obtain ⟨l', hl'⟩ := h l
  have h1 := (hl.symm.le.trans hl').trans (hb.1 l')
  rw [val_lt_lem_6, val_lt_lem_6] at h1
  exact (core_arithmetic_iff_lem_630 hs n n').1 h1

theorem artin_galois_iff_of_inj_lem_2 (hs : O.valuation (s : K) < 1) {ι₀ ι₁ : Type} {a₀ : ι₀ → K} {a₁ : ι₁ → K}
    {n₀ n₁ : ℤ} (h₀ : IsValExistsPred64 O s a₀ n₀) (h₁ : IsValExistsPred64 O s a₁ n₁) (j : ℤ) (m : ℕ) :
    (∀ l', ∃ l, O.valuation (((s ^ j : Kˣ) : K) ^ m * a₁ l') ≤ O.valuation (a₀ l)) ↔
      n₀ ≤ j * m + n₁ := by
  have core_arithmetic_eq_lem_15176 : ∀ x, O.valuation (((s ^ j : Kˣ) : K) ^ m * x) =
      O.valuation (s : K) ^ (j * m) * O.valuation x := by
    intro x
    rw [map_mul, map_pow, val_lt_lem_6, ← zpow_natCast, ← zpow_mul]
  rw [← core_arithmetic_iff_lem_630 hs (j * m + n₁) n₀, zpow_add₀ (supp_lt_lem_16 O s).ne']
  constructor
  · intro h
    obtain ⟨l', hl'⟩ := h₁.2
    obtain ⟨l, hl⟩ := h l'
    rw [core_arithmetic_eq_lem_15176, hl', val_lt_lem_6] at hl
    exact hl.trans ((h₀.1 l).trans_eq (val_lt_lem_6 O s n₀))
  · intro h l'
    obtain ⟨l, hl⟩ := h₀.2
    refine ⟨l, ?_⟩
    rw [core_arithmetic_eq_lem_15176, hl, val_lt_lem_6]
    refine le_trans ?_ h
    have h2 := h₁.1 l'
    rw [val_lt_lem_6] at h2
    exact mul_le_mul_right h2 _

theorem matrix_linear_dvd_of_val_lem (hs : O.valuation (s : K) < 1) {τ : K →+* K} {M : ℕ}
    (hτ : ∀ a, O.valuation (τ a) = O.valuation a ^ M)
    (hd : ∀ a ≠ (0 : K), ∃ n : ℤ, O.valuation a = O.valuation ((s ^ n : Kˣ) : K))
    {ι : Type} {b : ι → K} {n : ℤ} (h : IsValExistsPred64 O s (τ ∘ b) n) : (M : ℤ) ∣ n := by
  obtain ⟨l, hl⟩ := h.2
  simp only [Function.comp_apply] at hl
  have hb : b l ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero, val_lt_lem_6] at hl
    exact (zpow_ne_zero n (supp_lt_lem_16 O s).ne') hl.symm
  obtain ⟨k, hk⟩ := hd (b l) hb
  rw [hτ, hk, val_lt_lem_6, val_lt_lem_6, ← zpow_natCast, ← zpow_mul] at hl
  exact ⟨k, by rw [← matrix_linear_eq_of_val_lem_2 hs hl]; ring⟩

theorem val_eq_lem_132 {τ : K →+* K} {m q : ℕ} (hτ : ∀ a, O.valuation (τ a) = O.valuation a ^ (m * q))
    (hd : ∀ a ≠ (0 : K), ∃ n : ℤ, O.valuation a = O.valuation ((s ^ n : Kˣ) : K))
    (c : K) (hc : τ c ≠ 0) :
    ∃ n : ℤ, O.valuation (τ c) = O.valuation ((s ^ n : Kˣ) : K) ^ q := by
  have hc' : c ≠ 0 := by
    rintro rfl
    exact hc (map_zero τ)
  obtain ⟨k, hk⟩ := hd c hc'
  refine ⟨k * m, ?_⟩
  rw [hτ, hk, val_lt_lem_6, val_lt_lem_6, zpow_mul, zpow_natCast, ← pow_mul]

end Values

section WittSubspaceNs1140

variable {X : Type} {σ : ℂ → X} {φ φ' : X → ℝ} {a b : ℝ}

theorem matrix_linear_prop_lem_488 (h : IsLogNormAbsEventuallyPred σ φ a) (h' : IsLogNormAbsEventuallyPred σ φ' b) :
    IsLogNormAbsEventuallyPred σ (φ - φ') (a - b) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with s h1 h2
  have e : (φ - φ') (σ s) - (a - b) * Real.log (‖s‖ ^ 2) =
      (φ (σ s) - a * Real.log (‖s‖ ^ 2)) - (φ' (σ s) - b * Real.log (‖s‖ ^ 2)) := by
    simp only [Pi.sub_apply]; ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem matrix_linear_eq_lem_8778 (k : ℝ) (h : IsLogNormAbsEventuallyPred σ φ a) : IsLogNormAbsEventuallyPred σ (k • φ) (k * a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨|k| * c, ?_⟩
  filter_upwards [hc] with s h1
  have e : (k • φ) (σ s) - k * a * Real.log (‖s‖ ^ 2) =
      k * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg k)

theorem log_exp_norm_eventually_lem (B : ℝ) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Real.log (‖s‖ ^ 2) < B := by
  have hr : 0 < min 1 (Real.exp B) := lt_min one_pos (Real.exp_pos B)
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) (min 1 (Real.exp B)) :=
    nhdsWithin_le_nhds (ball_mem_nhds 0 hr)
  filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0
  rw [mem_ball, dist_zero_right] at hs
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 (by simpa using hs0)
  have h_lt_hyp_516 : ‖s‖ < 1 := hs.trans_le (min_le_left _ _)
  have h_exp_norm_lt_hyp_2 : ‖s‖ < Real.exp B := hs.trans_le (min_le_right _ _)
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  nlinarith

theorem matrix_linear_eq_lem_11584 (h : IsLogNormAbsEventuallyPred σ φ a) (h' : IsLogNormAbsEventuallyPred σ φ b) : a = b := by
  by_contra hab
  obtain ⟨c, hc⟩ := matrix_linear_prop_lem_488 h h'
  have hd : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  obtain ⟨s, hs1, det_eq_lem_132⟩ := (hc.and (log_exp_norm_eventually_lem (-((|c| + 1) / |a - b|)))).exists
  simp only [Pi.sub_apply, sub_self, zero_sub, abs_neg, abs_mul] at hs1
  have hq : 0 < (|c| + 1) / |a - b| := div_pos (by positivity) hd
  have hneg : Real.log (‖s‖ ^ 2) < 0 := by linarith
  rw [abs_of_neg hneg] at hs1
  have h3 : (|c| + 1) / |a - b| * |a - b| = |c| + 1 := div_mul_cancel₀ _ hd.ne'
  nlinarith [le_abs_self c]

end WittSubspaceNs1140

end MatrixLinearMapsNs

open MatrixLinearMapsNs

theorem MatrixLinearMapsNs : IsCoreArithmeticEqPred438 := by
  intro h_step_hyp_40584 h_step_hyp_6966 hGE h_eq_hyp_9156 h_det_mem_hyp_6 h_step_hyp_5940 h_eq_hyp_244 h_eq_hyp_862 h_step_hyp_17684 h_step_hyp_24266 h_step_hyp_55074 g S₀ Q co cell hg hD R _ _ _
    C len m n w X _ U ρ hC hm hR hU absDef_164 σ hσ
  obtain ⟨G⟩ := hGE
  obtain ⟨h_step_hyp_53692, hs1, hdisc, deriv_coeff_nat_deg_le_lem_6, h_step_hyp_58956⟩ := h_eq_hyp_9156 G
  obtain ⟨IsCoreArithmeticExistsPred468, h_lt_hyp_894⟩ := h_step_hyp_58956 R (ρ ∘ σ) fun a => ((h_step_hyp_40584 n X U hU).1 σ hσ).1 _ (absDef_164 a)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : 0 < m * small g := Nat.mul_pos hm (Nat.pos_of_ne_zero (Nat.factorial_ne_zero _))
  obtain ⟨h_le_hyp_8912, hτ1, h_lt_hyp_1350⟩ := deriv_coeff_nat_deg_le_lem_6 (m * small g) polynomial_rings_eq_of_mvpoly_poly_lem_560
  have val_fld_5594 : (C.map IsCoreArithmeticExistsPred468).CoreArithmeticModelNs := artin_galois_prop_lem_444 hC.1 IsCoreArithmeticExistsPred468
  obtain ⟨MatrixLinearNs996, val_fld_4070, h_lt_hyp_930, r, C', h_le_hyp_8702, h_log_le_hyp_1052⟩ := (h_eq_hyp_244 g hg).2 G (C.map IsCoreArithmeticExistsPred468) val_fld_5594
  set ρ' : R →+* G.K := h_le_hyp_8912.comp (h_lt_hyp_930.comp IsCoreArithmeticExistsPred468) with h_le_hyp_10960
  have hN : 0 < m * small g * MatrixLinearNs996 := Nat.mul_pos polynomial_rings_eq_of_mvpoly_poly_lem_560 val_fld_4070
  have h_step_hyp_43276 : G.CoreArithmeticNs3258 (ρ ∘ σ) (m * small g * MatrixLinearNs996) ρ' := by
    intro a
    show G.ι (h_le_hyp_8912 (h_lt_hyp_930 (IsCoreArithmeticExistsPred468 a))) = _
    rw [hτ1 _ _ (h_le_hyp_8702 _ _ (h_lt_hyp_894 a))]
    congr 1
    funext s
    simp only [Function.comp, pow_one, ← pow_mul]
  have h_eq_hyp_1120 : (C.map ρ').IsForm S₀ := matrix_linear_prop_lem_74 hC ρ'
  obtain ⟨h_step_hyp_29500, coeff_ne_zero_of_val_lem, h_step_hyp_18912⟩ := hR G.K ρ'
  have h_step_hyp_17622 : Q.IsWittSubspacePropPred52 ((C.map ρ').combinatorics_graph_eq_of_finrank_lem co) := h_step_hyp_29500
  have h_step_hyp_18126 : (C.map ρ').IsPolynomialRingsExistsPred114 fun a => (C' a).map h_le_hyp_8912 :=
    (h_eq_hyp_244 g hg).1 G.K G.K (Fin r) h_le_hyp_8912 ((C.map IsCoreArithmeticExistsPred468).map h_lt_hyp_930) C' (val_eq_lem_350 g)
      (artin_galois_prop_lem_444 val_fld_5594 h_lt_hyp_930) h_log_le_hyp_1052
  obtain ⟨h_step_hyp_49206, -, -, -⟩ := h_eq_hyp_862 g S₀ Q co cell hg hD G.K r (C.map ρ') _ h_eq_hyp_1120 h_step_hyp_17622 h_step_hyp_18126
  obtain ⟨e, h_eq_hyp_6066, hS1, hS2⟩ := h_step_hyp_17684 g S₀ Q co cell hg hD G.K r (C.map ρ') _ h_eq_hyp_1120 h_step_hyp_17622 h_step_hyp_18126
    G.O G.s hs1 fun a j w' h => val_eq_lem_132 h_lt_hyp_1350 hdisc ((C' a).c j w') h
  obtain ⟨n0, h_le_hyp_4022, h_mem_hyp_552⟩ := h_det_mem_hyp_6 G R X ρ σ _ len ρ' (w 0) hN h_step_hyp_43276 (coeff_ne_zero_of_val_lem 0)
  obtain ⟨n1, val_fld_5668, h_step_hyp_37896⟩ := h_det_mem_hyp_6 G R X ρ σ _ len ρ' (w 1) hN h_step_hyp_43276 (coeff_ne_zero_of_val_lem 1)
  obtain ⟨polynomial_rings_not_lem_24, hL2, h_step_hyp_5546⟩ := h_det_mem_hyp_6 G R X ρ σ _ len ρ' (w 2) hN h_step_hyp_43276 (coeff_ne_zero_of_val_lem 2)
  obtain ⟨convexMeasureDef_106, val_fld_4420, h_step_hyp_31912⟩ := h_det_mem_hyp_6 G R X ρ σ _ len ρ' (w 3) hN h_step_hyp_43276 (coeff_ne_zero_of_val_lem 3)
  have h_step_hyp_42908 : ∀ {k : ℤ} {i : Fin 5}, IsValExistsPred64 G.O G.s (ρ' ∘ w i) k → (m : ℤ) ∣ k := by
    intro k i h
    have h' := matrix_linear_dvd_of_val_lem (b := fun l => h_lt_hyp_930 (IsCoreArithmeticExistsPred468 (w i l))) hs1 h_lt_hyp_1350 hdisc h
    exact dvd_trans ⟨(small g : ℤ), by push_cast; ring⟩ h'
  have h_le_hyp_8554 := ((h_step_hyp_18912 G.O).2 h_step_hyp_49206).1
  have key : ∀ j : ℤ, -e ≤ j ↔ n0 ≤ j * m + n1 := fun j =>
    (h_eq_hyp_6066 j).symm.trans ((h_le_hyp_8554 _).trans (artin_galois_iff_of_inj_lem_2 hs1 h_le_hyp_4022 val_fld_5668 j m))
  have schemes_curves_mem_lem_272 := (key (-e)).1 le_rfl
  have core_arithmetic_eq_lem_1694 : ¬ n0 ≤ (-e - 1) * m + n1 := fun h => by
    have := (key _).2 h
    omega
  obtain ⟨a0, rfl⟩ := h_step_hyp_42908 h_le_hyp_4022
  obtain ⟨a1, rfl⟩ := h_step_hyp_42908 val_fld_5668
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have t1 : a0 - a1 + e ≤ 0 := by
    by_contra hc
    have : (m : ℤ) * 1 ≤ m * (a0 - a1 + e) := mul_le_mul_of_nonneg_left (by omega) hm'.le
    nlinarith
  have t2 : 0 ≤ a0 - a1 + e := by
    by_contra hc
    have : (m : ℤ) * (a0 - a1 + e + 1) ≤ m * 0 := mul_le_mul_of_nonneg_left (by omega) hm'.le
    apply core_arithmetic_eq_lem_1694
    nlinarith
  have hdiff : (m : ℤ) * a0 - m * a1 = -e * m := by
    have : a0 - a1 = -e := by omega
    linear_combination (m : ℤ) * this
  have hψ : IsLogNormAbsEventuallyPred σ ((m : ℝ)⁻¹ • (mvpolyPolyIdealDef ρ (w 0) - mvpolyPolyIdealDef ρ (w 1)))
      ((m : ℝ)⁻¹ * (((m : ℤ) * a0 : ℤ) / ((m * small g * MatrixLinearNs996 : ℕ) : ℝ) -
        ((m : ℤ) * a1 : ℤ) / ((m * small g * MatrixLinearNs996 : ℕ) : ℝ))) :=
    matrix_linear_eq_lem_8778 _ (matrix_linear_prop_lem_488 h_mem_hyp_552 h_step_hyp_37896)
  refine ⟨?_, ?_⟩
  · obtain ⟨D, Φ, h_step_hyp_43102, h_exists_hyp_264, h_step_hyp_42678, h_step_hyp_61488, h_step_hyp_28888⟩ := h_step_hyp_24266 g S₀ Q co cell hg hD G.K r (C.map ρ') _
      h_eq_hyp_1120 h_step_hyp_17622 h_step_hyp_18126 G.O G.ev (G.s ^ e) h_step_hyp_53692 hS1 hS2
    obtain ⟨C'', hMod, h0⟩ := h_step_hyp_5940 G g _ e R C (ρ ∘ σ) ρ' D Φ hg hN hC.1 h_step_hyp_43276 h_step_hyp_43102 h_exists_hyp_264 h_step_hyp_42678
    refine ⟨_, e, C'', hMod, by rw [h0]; exact h_step_hyp_61488, ?_, ?_⟩
    · convert hψ using 1
      have hd' : ((m : ℤ) * a0 : ℝ) - (m : ℤ) * a1 = -e * m := by exact_mod_cast hdiff
      rw [← sub_div]
      push_cast at hd' ⊢
      rw [hd']
      field_simp
    · intro he h_le_hyp_2146
      subst he
      have h_eq_hyp_7670 := h_step_hyp_28888 (zpow_zero _) (h0 ▸ h_le_hyp_2146)
      obtain ⟨l', hl'⟩ := ((h_step_hyp_18912 G.O).2 h_step_hyp_49206).2.1 h_eq_hyp_7670
      have h23 : polynomial_rings_not_lem_24 = convexMeasureDef_106 :=
        le_antisymm (matrix_linear_le_lem_20 hs1 val_fld_4420 hL2 (h_step_hyp_18912 G.O).1) (matrix_linear_le_lem_20 hs1 hL2 val_fld_4420 fun l => ⟨l', hl' l⟩)
      have h := matrix_linear_prop_lem_488 h_step_hyp_5546 h_step_hyp_31912
      rw [h23, sub_self] at h
      exact h
  · intro hθ
    have h23 : polynomial_rings_not_lem_24 = convexMeasureDef_106 := by
      have h := matrix_linear_eq_lem_11584 (matrix_linear_prop_lem_488 h_step_hyp_5546 h_step_hyp_31912) hθ
      rw [← sub_div, div_eq_zero_iff] at h
      rcases h with h | h
      · exact_mod_cast sub_eq_zero.1 h
      · exact absurd h (Nat.cast_ne_zero.2 hN.ne')
    have h_eq_hyp_7670 : Q.CoreArithmeticNs3170 ((C.map ρ').combinatorics_graph_eq_of_finrank_lem co) G.O := by
      apply ((h_step_hyp_18912 G.O).2 h_step_hyp_49206).2.2
      obtain ⟨l', hl'⟩ := val_fld_4420.2
      exact ⟨l', fun l => (hL2.1 l).trans (le_of_eq (by rw [h23]; exact hl'.symm))⟩
    obtain ⟨D, Φ, h_step_hyp_43102, h_exists_hyp_264, h_step_hyp_42678, h_le_hyp_2146⟩ := h_step_hyp_55074 g S₀ Q co cell hg hD G.K r (C.map ρ') _
      h_eq_hyp_1120 h_step_hyp_17622 h_step_hyp_18126 G.O G.ev h_step_hyp_53692 h_eq_hyp_7670
    have h_eq_hyp_3492 : (C.map ρ').MatrixLinearNs62 (D.map G.O.subtype) (G.s ^ (0 : ℤ)) Φ := by
      rw [zpow_zero]; exact h_step_hyp_42678
    obtain ⟨C'', hMod, h0⟩ := h_step_hyp_5940 G g _ 0 R C (ρ ∘ σ) ρ' D Φ hg hN hC.1 h_step_hyp_43276 h_step_hyp_43102 h_exists_hyp_264 h_eq_hyp_3492
    exact ⟨_, C'', hMod, by rw [h0]; exact h_le_hyp_2146⟩

end Arithmetic2.MilnorWood.Genus.ArtinGaloisNs2220
