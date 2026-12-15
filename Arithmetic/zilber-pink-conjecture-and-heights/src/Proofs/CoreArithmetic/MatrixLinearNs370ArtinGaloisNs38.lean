module

public import Proofs.CoreArithmetic.MatrixLinearNs370FieldMatrix138
public import Proofs.CoreArithmetic.CoreArithmeticNs24CardLtInjPart2
public import Proofs.CoreArithmetic.MatrixLinearNs370ConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (IsRat ConvexMeasureNs2124 convex_measure_lt_lem_288 convex_measure_le_lem_2518 convex_measure_eventually_lem_10 inj_lt_lem_38)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_2252 convex_measure_le_lem_2242 convex_measure_le_of_log_sum_lem convex_measure_le_lem_2554)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.IsRat
export _root_.PlacedTensorLiouville.MatrixLinearNs370.IsRat (convex_measure_prop_lem)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.IsRat
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24 (core_arithmetic_ne_lem_18)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
open CoreArithmeticNs3666 ConvexMeasureNs2096

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {C₀ : ℕ}

structure ArtinGaloisNs38 (d : ConvexMeasureNs62 A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ)
    (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * s.t ≤ r * s.mvpolyPolyDef_720 16
  high : (r : ℝ) * s.mvpolyPolyDef_720 16 ≤ R + 3 * s.lam * s.t + s.convexMeasureDef_126 16
  fin : A.ConvexMeasureReductionNs2 z₀
  IsConvexMeasureLePred64 : IsConvexMeasureEqPred84 z₀ (s.mvpolyPolyDef_720 16) (r * s.mvpolyPolyDef_720 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.integrable_integral_eq_of_tendsto_lem| ≤ 2 * s.convexMeasureDef_126 16
  sum_ne_zero_of_abs_lem : dist z₀ (y ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • G) ≤ 3 * s.convexMeasureDef_126 16
  red : ConvexMeasureNs2124 (s.convexMeasureDef_126 16) fun p : PolynomialRingsNs922 C₀ s.J =>
    dist (A.primeDef_126 p.1 z₀) (A.primeDef_126 p.1 y ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • A.primeDef_126 p.1 G) ≤ 3 * s.convexMeasureDef_126 16

theorem IsRat.core_arithmetic_eventually_lem_16 {y : A.M.F} {R D : ℝ} (h : IsRat d y R D) : 0 ≤ R := by
  by_contra hR
  have h₁ : ConvexMeasureNs2062.val (⊤ : A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 A
  rw [h.range.1.symm.trans (h.range.2 _ (by linarith)), CoreArithmeticExtendNs4.val_bot] at h₁
  exact zero_ne_one h₁

theorem ideal_mem_lem_230 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) (c : ℕ) :
    ∃ C₁ : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G (s.t + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, ArtinGaloisNs38 d C₀ s y G R (D + s.lam ^ C₁) r z₀ := by
  obtain ⟨C', hC'⟩ := convex_measure_le_lem_2242 hA h₀ (c + 16)
  refine ⟨c + C' + 3, ?_⟩
  filter_upwards [hC', convex_measure_le_lem_2518, convex_measure_eventually_lem_10 4, convex_measure_eventually_lem_46 4, convex_measure_lt_lem_288, convex_measure_le_lem_3066 1 (c + 2)]
    with s prod_prop_lem hp ht hl hti matrix_eq_zero_lem_168
  intro y G R D hy hG hR hD
  have hN := convex_measure_le_lem_2288 (s := s) (by linarith) (by linarith)
  have hT := hti.2.2.1 16
  have val_fld_5822 : s.convexMeasureDef_126 16 ≤ 1 := by simpa [Sc.convexMeasureDef_126] using hti.2.2.2 (Nat.zero_le 16)
  have h_step_hyp_14068 := IsRat.core_arithmetic_eventually_lem_16 hy
  have h0 : (0 : ℝ) ≤ s.lam := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ (by linarith)
  have hc := pow_nonneg h0 c
  have e₁ : convexMeasureDef_912 s.IsConvexMeasureLePred s.lam * (s.t + 1) ≤ s.lam ^ 3 := by
    nlinarith [mul_le_mul hN (show s.t + 1 ≤ 2 * s.lam by linarith) (by linarith) (by linarith)]
  have e₂ : convexMeasureDef_912 s.IsConvexMeasureLePred s.lam * s.lam ^ c ≤ s.lam ^ (c + 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hN hc, mul_le_mul_of_nonneg_right hl hc,
      pow_add s.lam c 2]
  have val_fld_5744 := le_self_pow₀ (by linarith : 1 ≤ s.J) (show 3 ≠ 0 by norm_num)
  obtain ⟨u, hu, hdu, h_step_hyp_56812⟩ := prod_prop_lem y _ R _ D _ hy (hG.smul hA _) (hR.trans (deriv_coeff_nat_deg_le_lem_6 (by omega)))
    (e₁.trans (deriv_coeff_nat_deg_le_lem_6 (by omega))) (hD.trans val_fld_5744) ((e₂.trans (by simpa using matrix_eq_zero_lem_168)).trans val_fld_5744)
  have hx : 0 ≤ (R + 3 * s.lam * s.t) / s.convexMeasureDef_126 16 := div_nonneg (by nlinarith) hT.le
  have mvpoly_poly_ideal_exists_lem_42 := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hx) hT
  rw [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at mvpoly_poly_ideal_exists_lem_42
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := (div_le_iff₀ hT).1 (Nat.le_ceil ((R + 3 * s.lam * s.t) / s.convexMeasureDef_126 16))
  generalize ⌈(R + 3 * s.lam * s.t) / s.convexMeasureDef_126 16⌉₊ = r at mvpoly_poly_ideal_exists_lem_42 polynomial_rings_le_of_mvpoly_poly_lem_152
  obtain ⟨z₀, hfin, h_log_eq_hyp_4, hDz, h_norm_lt_hyp_44, h_eq_hyp_8354⟩ := IsRat.convex_measure_prop_lem hA hu hT (R' := r * s.convexMeasureDef_126 16) (by
    nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : 0 ≤ s.t + 1),
      mul_le_mul_of_nonneg_left ht h0])
  have h_step_hyp_7972 := convex_measure_eq_lem_2516 (s := s) (by linarith) 16
  have h_norm_lt_hyp_22 := hti.2.2.2 (show 16 ≤ c + 16 by omega)
  refine ⟨r, z₀, by rwa [h_step_hyp_7972], by rw [h_step_hyp_7972]; exact mvpoly_poly_ideal_exists_lem_42.le, hfin, by rwa [h_step_hyp_7972], ?_, h_eq_hyp_8354,
    (dist_triangle _ u _).trans (by linarith), h_step_hyp_56812.mono h_norm_lt_hyp_22 fun p hq => ?_⟩
  · nlinarith [deriv_coeff_nat_deg_le_lem_6 (show c + 2 ≤ c + C' + 2 by omega), deriv_coeff_nat_deg_le_lem_6 (show C' ≤ c + C' + 2 by omega),
      pow_succ s.lam (c + C' + 2), mul_le_mul_of_nonneg_right hl (pow_nonneg h0 (c + C' + 2))]
  · rw [show A.primeDef_126 p.1 (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • G) = convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • A.primeDef_126 p.1 G from
      FilteredRingGrading.convex_measure_eq_zero_lem_1044 ..] at hq
    linarith [convex_measure_le_lem_2554 p.1 z₀ u, dist_triangle (A.primeDef_126 p.1 z₀) (A.primeDef_126 p.1 u)
      (A.primeDef_126 p.1 y ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • A.primeDef_126 p.1 G)]

theorem inj_le_lem_44 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.convexMeasureDef_254 C₀ + 1) → convexMeasureDef_312) (σ : Fin (2 * r) → Fin (s.convexMeasureDef_254 C₀ + 1)), A.ConvexMeasureReductionNs2 z₀ →
    IsConvexMeasureEqPred84 z₀ (s.mvpolyPolyDef_720 16) (r * s.mvpolyPolyDef_720 16) → (r : ℝ) * s.mvpolyPolyDef_720 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (zmodDef_310 ℚ ∘ σ) →
    A.ConvexMeasureReductionNs2 (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    ConvexMeasureNs2124 (s.convexMeasureDef_126 21) fun p : PolynomialRingsNs922 C₀ s.J => Function.Injective (zmodDef_310 (PrimeZmodPrimeStruct p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : PrimeZmodPrimeStruct p.1) ≠ zmodDef_310 _ (σ v)) →
      dist (A.primeDef_126 p.1 (injDef_116 A.mass (zmodDef_310 ℚ) (s.mvpolyPolyDef_720 16) r (fun i => g i • z₀) σ x))
        (injDef_116 (A.res p.1).mass (zmodDef_310 _) (s.mvpolyPolyDef_720 16) r (fun i => g i • A.primeDef_126 p.1 z₀) σ x) ≤
          s.convexMeasureDef_126 21 := by
  filter_upwards [convex_measure_le_lem_858 h₀, convex_measure_le_of_log_sum_lem hA h₀ 21, convex_measure_le_lem_2518, convex_measure_eventually_lem_46 (4 * C), convex_measure_lt_lem_288,
    convex_measure_le_lem_3066 1 16] with s hs h_step_hyp_26934 hp h_eq_hyp_8728 hti matrix_eq_zero_lem_168
  intro r z₀ g σ fin IsConvexMeasureLePred64 hr hD hinj
  obtain ⟨h_le_hyp_11752, diff_on_diff_exists_lem_8, -, -⟩ := hs r hr
  have hl : 0 < s.lam := by linarith
  have h_step_hyp_7972 := convex_measure_eq_lem_2516 hl.le 16
  have hT : s.convexMeasureDef_126 16 * s.lam ^ 16 = 1 := by simpa [Sc.convexMeasureDef_126] using core_arithmetic_le_lem_4428 hl 0 16
  have val_fld_2864 := (hti.2.2.1 16).le
  have val_fld_5822 : s.convexMeasureDef_126 16 ≤ 1 := by simpa [Sc.convexMeasureDef_126] using hti.2.2.2 (Nat.zero_le 16)
  have val_fld_2606 : 0 < s.mvpolyPolyDef_720 16 := by rw [← NNReal.coe_pos, h_step_hyp_7972]; exact hti.2.2.1 16
  obtain ⟨hfin, h_discr_eq_hyp_4⟩ := log_le_of_inj_lem g hA val_fld_2606 fin IsConvexMeasureLePred64 hinj
  refine ⟨hfin, h_discr_eq_hyp_4.trans ?_, ?_⟩
  · have h₁ : C * (2 * r) ^ 2 * Real.log (2 * (s.convexMeasureDef_254 C₀ + 1) * (2 * r)) ≤
        C * (2 * s.lam ^ 20) ^ 2 * s.lam :=
      (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (mul_nonneg hA.nonneg (sq_nonneg _))).trans
        (by have := hA.nonneg; gcongr)
    rw [h_step_hyp_7972]
    nlinarith [mul_le_mul_of_nonneg_left h₁ val_fld_2864, congrArg (4 * C * s.lam ^ 25 * ·) hT,
      mul_le_mul_of_nonneg_right (h_eq_hyp_8728.trans (le_self_pow₀ (by linarith) (by norm_num : 17 ≠ 0)))
        (pow_pos hl 25).le]
  obtain ⟨hU, hsum⟩ := sum_eq_lem_848 g (σ := σ) hA val_fld_2606 fin IsConvexMeasureLePred64
  obtain ⟨E, hE, hH, h_ne_zero_hyp_186⟩ := core_arithmetic_eq_of_inj_lem_8 hinj hU
  have h_eq_hyp_1778 : E.PolynomialRingsNs1248 = 2 * r := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, hE, injDef_84]
  refine (h_step_hyp_26934 E ?_ ?_ ?_).mono le_rfl fun p hq h' x hx => ?_
  · rw [h_eq_hyp_1778]; push_cast
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2 ≤ s.lam) (pow_pos hl 20).le,
      pow_succ s.lam 20]
  · rw [h_eq_hyp_1778, hH]; push_cast; exact diff_on_diff_exists_lem_8.trans (le_self_pow₀ (by linarith) (by norm_num))
  · have e : ∑ v, d.D (E.z v) = s.lam ^ 16 * d.D z₀ := by
      rw [← hsum, ← mul_assoc, show s.lam ^ 16 * (s.mvpolyPolyDef_720 16 : ℝ) = 1 by rw [h_step_hyp_7972, mul_comm, hT],
        one_mul]; simp only [hE, injDef_84]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hD (pow_pos hl 16).le, pow_le_pow_right₀
      (by linarith : 1 ≤ s.J) (show 3 ≤ 4 by norm_num), mul_le_mul_of_nonneg_right (one_mul
        (s.lam ^ 16) ▸ matrix_eq_zero_lem_168) (sq_nonneg s.J)]
  · exact (core_arithmetic_prop_of_prime_inj_lem_2 g p.1 hinj h' hE h_ne_zero_hyp_186 hq x hx).trans
      (by rw [h_step_hyp_7972]; exact mul_le_of_le_one_left (hti.2.2.1 21).le val_fld_5822)

theorem core_arithmetic_prop_lem_2522 {K ι : Type} [Field K] [Infinite K] [Fintype ι] [Nonempty ι]
    {W : ConvexMeasureNs210 K} (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (g : ι → convexMeasureDef_312) (z₀ : W.M.F)
    (σ : Fin (2 * r) → ι) :
    let ξ := injDef_116 W.mass ν ϑ r (fun i => g i • z₀) σ
    (𝔼 i, dist (g i • z₀) (ξ (ν i)) ^ 2) =
      norm_integral_eq_of_measurable_lem z₀ ^ 2 - norm_integral_eq_of_measurable_lem (ξ 0) ^ 2 + 2 * (norm_integral_eq_of_measurable_lem (ξ 0) ^ 2 - 𝔼 i, tensorLiouvilleDef_126 (g i • z₀) (ξ (ν i))) := by
  intro ξ
  have hd : ∀ i, dist (g i • z₀) (ξ (ν i)) ^ 2 =
      norm_integral_eq_of_measurable_lem z₀ ^ 2 + norm_integral_eq_of_measurable_lem (ξ 0) ^ 2 - 2 * tensorLiouvilleDef_126 (g i • z₀) (ξ (ν i)) := fun i => by
    rw [tensorLiouvilleDef_126, inj_lt_lem_38 W.mass σ (ν i) 0, show norm_integral_eq_of_measurable_lem (g i • z₀) = norm_integral_eq_of_measurable_lem z₀ by
      rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← (isometry_smul W.M.F (g i)).dist_eq z₀ 0, convex_measure_eq_zero_lem_972]]; ring
  simp_rw [hd]
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
  ring

theorem core_arithmetic_le_of_prime_lem_26 (P : Nat.Primes) {m k : ℕ} (hk : 8 * k ≤ (P : ℕ)) (hm : 4 * (P : ℕ) ≤ m + 1)
    {g : ℕ → convexMeasureDef_312} (hg : ∀ v v', g (v + v') = g v * g v') (z₀ : A.M.F) (ξ : ℚ → A.M.F)
    (val_fld_48 : PrimeZmodPrimeStruct P → (A.res P).M.F) (c : Fin k → PrimeZmodPrimeStruct P) {δ : ℝ}
    (h : ∀ x : ℕ, (∀ v, (x : PrimeZmodPrimeStruct P) ≠ c v) → dist (A.primeDef_126 P (ξ x)) (val_fld_48 x) ≤ δ) :
    dist (g P • A.primeDef_126 P z₀) (A.primeDef_126 P z₀) ≤
      3 * √(𝔼 i : Fin (m + 1), dist (g (i + 1) • z₀) (ξ (zmodDef_310 ℚ i)) ^ 2) + 2 * δ := by
  obtain ⟨i, i', hi, hi', hf⟩ := core_arithmetic_ne_lem_18 (K := PrimeZmodPrimeStruct P) (P : ℕ) P.2.pos hk hm c
    fun j : Fin (m + 1) => dist (g (j + 1) • z₀) (ξ (zmodDef_310 ℚ j))
  have hx : zmodDef_310 (PrimeZmodPrimeStruct P) i' = zmodDef_310 (PrimeZmodPrimeStruct P) i := by
    simp only [zmodDef_310]; push_cast [hi']; rw [CharP.cast_eq_zero (PrimeZmodPrimeStruct P) (P : ℕ)]; ring
  have e₁ : dist (A.primeDef_126 P (ξ (zmodDef_310 ℚ i))) (val_fld_48 (zmodDef_310 _ i)) ≤ δ := h _ hi
  have e₂ : dist (val_fld_48 (zmodDef_310 _ i)) (A.primeDef_126 P (ξ (zmodDef_310 ℚ i'))) ≤ δ := by
    rw [dist_comm, ← hx]; exact h _ (show ∀ v, zmodDef_310 (PrimeZmodPrimeStruct P) i' ≠ c v from hx ▸ hi)
  rw [dist_comm, ← (isometry_smul _ (g (i + 1))).dist_eq, ← mul_smul, ← hg, ← add_right_comm, ← hi',
    ← convex_measure_eq_lem_3732, ← convex_measure_eq_lem_3732]
  linarith [dist_triangle4 (A.primeDef_126 P (g (i + 1) • z₀)) (A.primeDef_126 P (ξ (zmodDef_310 ℚ i)))
    (A.primeDef_126 P (ξ (zmodDef_310 ℚ i'))) (A.primeDef_126 P (g (i' + 1) • z₀)),
    dist_triangle (A.primeDef_126 P (ξ (zmodDef_310 ℚ i))) (val_fld_48 (zmodDef_310 _ i)) (A.primeDef_126 P (ξ (zmodDef_310 ℚ i'))),
    convex_measure_le_lem_2554 P (g (i + 1) • z₀) (ξ (zmodDef_310 ℚ i)),
    convex_measure_le_lem_2554 P (ξ (zmodDef_310 ℚ i')) (g (i' + 1) • z₀), dist_comm (ξ (zmodDef_310 ℚ i')) (g (i' + 1) • z₀)]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
