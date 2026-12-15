import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs1042ConvexMeasureStruct48

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042

open Genus.ArtinGaloisNs2220
open Genus.ArtinGaloisNs2220 Set Cone Genus
open scoped LaurentSeries

open Filter Topology Metric

namespace MatrixLinearMapsNs

section Maps

variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

theorem artin_galois_eq_lem_9782 (M : SchemesCurvesNs12 R g n) (ρ : R →+* R') : (M.map ρ).wittSubspaceDef_20 = ρ ∘ M.wittSubspaceDef_20 := by
  funext p
  cases p <;> rfl

theorem matrix_linear_prop_lem_74 {S₀ : Finset ℕ} {C : CoreArithmeticNs2430 R g} (hC : C.IsForm S₀) (ρ : R →+* R')
    (hV : (C.map ρ).CoreArithmeticModelNs) : (C.map ρ).IsForm S₀ := by
  refine ⟨hV, ?_, ⟨?_, ?_⟩, hC.2.2.2⟩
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

theorem core_arithmetic_prop_lem_3704 {R : Type} [CommRing R] [Algebra ℚ R] (g : ℕ) :
    IsUnit (small g : R) := by
  have h := (val_eq_lem_350 (K := ℚ) g).map (algebraMap ℚ R)
  rwa [map_natCast] at h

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
  intro hG h_finrank_le_hyp_18 val_fld_1746 h_step_hyp_57816 h_finrank_le_hyp_28 h_eq_hyp_9294 h_mem_hyp_2498 g n S₀ Q co cell hg hD R _ _ _ M len m k w X _ U ρ hM hm hR
    hU absDef_164 σ hσ
  obtain ⟨G⟩ := hG.val_fld_1510
  obtain ⟨h_step_hyp_53692, hs1, hdisc, deriv_coeff_nat_deg_le_lem_6, h_step_hyp_58956⟩ := hG.val_fld_3282 G
  obtain ⟨IsCoreArithmeticExistsPred468, h_lt_hyp_894⟩ := h_step_hyp_58956 R (ρ ∘ σ) fun a => ((hG.val_fld_4028 k X U hU).1 σ hσ).1 _ (absDef_164 a)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : 0 < m * small g := Nat.mul_pos hm (Nat.pos_of_ne_zero (Nat.factorial_ne_zero _))
  obtain ⟨h_le_hyp_8912, hτ1, h_lt_hyp_1350⟩ := deriv_coeff_nat_deg_le_lem_6 (m * small g) polynomial_rings_eq_of_mvpoly_poly_lem_560
  have val_fld_5594 : (M.map IsCoreArithmeticExistsPred468).CoreArithmeticModelNs :=
    (val_fld_1746 g n R G.K Unit IsCoreArithmeticExistsPred468 M hg (core_arithmetic_prop_lem_3704 g) hM.2).1
  obtain ⟨MatrixLinearNs996, val_fld_4070, h_lt_hyp_930, r, C', h_le_hyp_8702, h_log_le_hyp_1052⟩ := (hG.val_fld_4426 g hg).2 G (M.map IsCoreArithmeticExistsPred468).toCoreArithmeticNs2430 val_fld_5594.1
  have val_fld_5610 : ((M.map IsCoreArithmeticExistsPred468).map h_lt_hyp_930).CoreArithmeticModelNs :=
    (val_fld_1746 g n G.K G.K Unit h_lt_hyp_930 (M.map IsCoreArithmeticExistsPred468) hg (val_eq_lem_350 g) val_fld_5594).1
  obtain ⟨p, hp⟩ := hG.val_fld_2182.1 G.K (Fin r) g n ((M.map IsCoreArithmeticExistsPred468).map h_lt_hyp_930) C' hg (val_eq_lem_350 g)
    val_fld_5610 h_log_le_hyp_1052
  set ρ' : R →+* G.K := h_le_hyp_8912.comp (h_lt_hyp_930.comp IsCoreArithmeticExistsPred468) with h_le_hyp_10960
  have hN : 0 < m * small g * MatrixLinearNs996 := Nat.mul_pos polynomial_rings_eq_of_mvpoly_poly_lem_560 val_fld_4070
  have h_step_hyp_43276 : G.CoreArithmeticNs3258 (ρ ∘ σ) (m * small g * MatrixLinearNs996) ρ' := by
    intro a
    show G.ι (h_le_hyp_8912 (h_lt_hyp_930 (IsCoreArithmeticExistsPred468 a))) = _
    rw [hτ1 _ _ (h_le_hyp_8702 _ _ (h_lt_hyp_894 a))]
    congr 1
    funext s
    simp only [Function.comp, pow_one, ← pow_mul]
  have h_eq_hyp_7770 := val_fld_1746 g n G.K G.K (Fin r) h_le_hyp_8912 ((M.map IsCoreArithmeticExistsPred468).map h_lt_hyp_930) hg (val_eq_lem_350 g) val_fld_5610
  have hV' : (M.map ρ').CoreArithmeticModelNs := h_eq_hyp_7770.1
  have h_step_hyp_18126 : (M.map ρ').IsPolynomialRingsExistsPred114 fun a => (⟨C' a, p a⟩ : SchemesCurvesNs12 G.K g n).map h_le_hyp_8912 := h_eq_hyp_7770.2.2 _ hp
  have h_eq_hyp_1120 : (M.map ρ').IsForm S₀ := ⟨matrix_linear_prop_lem_74 hM.1 ρ' hV'.1, hV'⟩
  have hx : (M.map ρ').wittSubspaceDef_20 ∘ co = ρ' ∘ (M.wittSubspaceDef_20 ∘ co) := by
    rw [artin_galois_eq_lem_9782]; rfl
  obtain ⟨h_step_hyp_29500, coeff_ne_zero_of_val_lem, h_step_hyp_18912⟩ := hR G.K ρ'
  have h_step_hyp_17622 : Q.IsWittSubspacePropPred52 ((M.map ρ').wittSubspaceDef_20 ∘ co) := by rw [hx]; exact h_step_hyp_29500
  obtain ⟨h_step_hyp_49206, -, -, -⟩ := h_step_hyp_57816 g n S₀ Q co cell hg hD G.K r (M.map ρ') _ h_eq_hyp_1120 h_step_hyp_17622 h_step_hyp_18126
  rw [hx] at h_step_hyp_49206
  obtain ⟨e, h_eq_hyp_6066, hS1, hS2⟩ := h_finrank_le_hyp_28 g n S₀ Q co cell hg hD G.K r (M.map ρ') _ h_eq_hyp_1120 h_step_hyp_17622 h_step_hyp_18126
    G.O G.s hs1 fun a q h => by
      simp only [artin_galois_eq_lem_9782, Function.comp_apply] at h ⊢
      exact val_eq_lem_132 h_lt_hyp_1350 hdisc _ h
  rw [hx] at h_eq_hyp_6066
  obtain ⟨n0, h_le_hyp_4022, h_mem_hyp_552⟩ := hG.val_fld_2780 G R X ρ σ _ len ρ' (w 0) hN h_step_hyp_43276 (coeff_ne_zero_of_val_lem 0)
  obtain ⟨n1, val_fld_5668, h_step_hyp_37896⟩ := hG.val_fld_2780 G R X ρ σ _ len ρ' (w 1) hN h_step_hyp_43276 (coeff_ne_zero_of_val_lem 1)
  obtain ⟨polynomial_rings_not_lem_24, hL2, h_step_hyp_5546⟩ := hG.val_fld_2780 G R X ρ σ _ len ρ' (w 2) hN h_step_hyp_43276 (coeff_ne_zero_of_val_lem 2)
  obtain ⟨convexMeasureDef_106, val_fld_4420, h_step_hyp_31912⟩ := hG.val_fld_2780 G R X ρ σ _ len ρ' (w 3) hN h_step_hyp_43276 (coeff_ne_zero_of_val_lem 3)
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
  · obtain ⟨D, Φ, h_step_hyp_43102, h_exists_hyp_264, h_step_hyp_42678, h_step_hyp_61488, h_step_hyp_28888⟩ := h_eq_hyp_9294 g n S₀ Q co cell hg hD G.K r (M.map ρ') _
      h_eq_hyp_1120 h_step_hyp_17622 h_step_hyp_18126 G.O G.ev (G.s ^ e) h_step_hyp_53692 hS1 hS2
    obtain ⟨M', hMod, h0⟩ := h_finrank_le_hyp_18 G g n _ e R M (ρ ∘ σ) ρ' D Φ hg hN hM.2 h_step_hyp_43276 h_step_hyp_43102 h_exists_hyp_264 h_step_hyp_42678
    refine ⟨_, e, M', hMod, by rw [h0]; exact h_step_hyp_61488, ?_, ?_⟩
    · convert hψ using 1
      have hd' : ((m : ℤ) * a0 : ℝ) - (m : ℤ) * a1 = -e * m := by exact_mod_cast hdiff
      rw [← sub_div]
      push_cast at hd' ⊢
      rw [hd']
      field_simp
    · intro he h_le_hyp_2146
      subst he
      have h_eq_hyp_7670 := h_step_hyp_28888 (zpow_zero _) (h0 ▸ h_le_hyp_2146)
      rw [hx] at h_eq_hyp_7670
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
    have h_eq_hyp_7670 : Q.CoreArithmeticNs3170 ((M.map ρ').wittSubspaceDef_20 ∘ co) G.O := by
      rw [hx]
      apply ((h_step_hyp_18912 G.O).2 h_step_hyp_49206).2.2
      obtain ⟨l', hl'⟩ := val_fld_4420.2
      exact ⟨l', fun l => (hL2.1 l).trans (le_of_eq (by rw [h23]; exact hl'.symm))⟩
    obtain ⟨D, Φ, h_step_hyp_43102, h_exists_hyp_264, h_step_hyp_42678, h_le_hyp_2146⟩ := h_mem_hyp_2498 g n S₀ Q co cell hg hD G.K r (M.map ρ') _
      h_eq_hyp_1120 h_step_hyp_17622 h_step_hyp_18126 G.O G.ev h_step_hyp_53692 h_eq_hyp_7670
    have h_eq_hyp_3492 : (M.map ρ').MatrixLinearNs62 (D.map G.O.subtype) (G.s ^ (0 : ℤ)) Φ := by
      rw [zpow_zero]; exact h_step_hyp_42678
    obtain ⟨M', hMod, h0⟩ := h_finrank_le_hyp_18 G g n _ 0 R M (ρ ∘ σ) ρ' D Φ hg hN hM.2 h_step_hyp_43276 h_step_hyp_43102 h_exists_hyp_264 h_eq_hyp_3492
    exact ⟨_, M', hMod, by rw [h0]; exact h_le_hyp_2146⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs1042
