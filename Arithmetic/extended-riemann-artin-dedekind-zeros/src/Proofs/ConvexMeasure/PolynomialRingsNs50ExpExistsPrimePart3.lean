module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.AnalyticZeroFreeAbsLeZmodPart2
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureExp
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrimePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs2120ZmodZmod188
public import Proofs.ConvexMeasure.ConvexMeasureNs1888ConvexMeasure262
public import Proofs.CoreArithmetic.ConvexMeasureNs1888CoreArithmeticLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

set_option maxHeartbeats 800000 in
theorem exp_exists_of_prime_lem_4 (hS : IsExpGaloisExistsPred) :
    ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → ConvexMeasureNs1910 m a → (∀ j μ, a j μ ≤ 1) → g.CoreArithmeticNs2604 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.absDef_114 i) →
    ∀ (q' : ℕ) [NeZero q'], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q' → ∀ ζ' : ArtinDedekindLSeries.ZmodLogZmodStruct w sc q' a,
    ∀ (CoreArithmeticNs3504 : ℕ) [NeZero CoreArithmeticNs3504], (∀ P ∈ sc.ω.S, Nat.Coprime CoreArithmeticNs3504 P) →
    ∀ (q : ℕ) [NeZero q], (CoreArithmeticNs3504 : ℝ) * q' * (g.β * sc.T) ^ c ≤ q → Real.log q ≤ sc.T / 4 →
    ∀ (M : ℕ) [NeZero M], (q : ℝ) * (g.β * sc.T) ^ c ≤ M → Real.log ((CoreArithmeticNs3504 * M : ℕ) : ℝ) ≤ sc.T / 2 →
    ∀ (h_step_hyp_48058 : w.ConvexMeasureNs1206 sc M a) (h_step_hyp_49730 : w.ConvexMeasureNs1206 sc (CoreArithmeticNs3504 * M) a),
    ∀ (J : w.ConvexMeasureNs1206 sc q a) (X₁ : towerBound → ZMod q) (E : towerBound → ZMod CoreArithmeticNs3504) (X' : towerBound → ZMod q'),
      MatrixLinearNs1134 (fun o => (X₁ o, E o, X' o)) →
      dist (J.Y (fun o => X₁ o + ((E o).val : ZMod q) + ((CoreArithmeticNs3504 * (X' o).val : ℕ) : ZMod q)) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 X₁ E))
        (ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 X₁ E)) ≤ 10 / sc.T := by
  obtain ⟨cF, hF⟩ := exp_exists_of_prime_lem_8 hS 10
  refine ⟨cF + 30, ?_⟩
  intro w sc g hR hG q₀ hq₀ h_le_hyp_7478 l L h_step_hyp_45838 hL a m hm hst hle hon h_le_hyp_860 q' _ hq' ζ' CoreArithmeticNs3504 _ hcop q _ hq h_log_hyp_70 M _ hM
    h_le_hyp_3986 val_fld_1388 h_step_hyp_27050 J X₁ E X' hU
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have artin_galois_eq_lem_7246 : sc.e ≤ (sc.T ^ (cF + 30))⁻¹ := hR.1.1
  have h_mem_hyp_2884 : g.β⁻¹ ≤ sc.τ := hR.1.2
  have h_step_hyp_55652 : sc.T ^ (cF + 30) ≤ g.β := hR.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_55652
  have h_ne_zero_hyp_1696 : 0 < g.β := by linarith
  have h_mem_hyp_3552 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
  have h_le_hyp_5322 : 1 ≤ g.β * sc.T := le_trans val_fld_5822 h_mem_hyp_3552
  have hD1 : 1 ≤ (g.β * sc.T) ^ (cF + 30) := one_le_pow₀ h_le_hyp_5322
  have hD0 : 0 < (g.β * sc.T) ^ (cF + 30) := by linarith
  have h_le_hyp_13722 : sc.T ^ 10 ≤ (g.β * sc.T) ^ (cF + 30) :=
    (pow_le_pow_left₀ (by linarith) h_mem_hyp_3552 10).trans (pow_le_pow_right₀ h_le_hyp_5322 (by omega))
  have h_le_hyp_6240 : 1 ≤ CoreArithmeticNs3504 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne CoreArithmeticNs3504)
  have h_le_hyp_15162 : (1 : ℝ) ≤ CoreArithmeticNs3504 := by exact_mod_cast h_le_hyp_6240
  have h_mem_hyp_888 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_step_hyp_16228 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_lt_hyp_276 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h_step_hyp_25678 : (q' : ℝ) * (g.β * sc.T) ^ (cF + 30) ≤ q := by
    refine le_trans ?_ hq
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) h_le_hyp_15162
  have h_dvd_hyp_212 : (q : ℝ) ≤ M := le_trans (le_mul_of_one_le_right h_step_hyp_16228.le hD1) hM
  have h_le_hyp_2012 : (q' : ℝ) * sc.T ^ 10 ≤ M :=
    le_trans (mul_le_mul_of_nonneg_left h_le_hyp_13722 (by positivity)) (h_step_hyp_25678.trans h_dvd_hyp_212)
  have hNM : ((CoreArithmeticNs3504 * M : ℕ) : ℝ) = CoreArithmeticNs3504 * M := by push_cast; ring
  have h_le_hyp_5572 : (M : ℝ) ≤ ((CoreArithmeticNs3504 * M : ℕ) : ℝ) := by rw [hNM]; exact le_mul_of_one_le_left h_lt_hyp_276.le h_le_hyp_15162
  have h_le_hyp_11590 : (CoreArithmeticNs3504 : ℝ) ≤ ((CoreArithmeticNs3504 * M : ℕ) : ℝ) := by
    rw [hNM]; exact le_mul_of_one_le_right (by linarith) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))
  have h_log_le_hyp_84 : Real.log M ≤ sc.T / 2 := le_trans (Real.log_le_log h_lt_hyp_276 h_le_hyp_5572) h_le_hyp_3986
  have h_log_le_hyp_1128 : Real.log CoreArithmeticNs3504 ≤ sc.T / 2 := le_trans (Real.log_le_log (by linarith) h_le_hyp_11590) h_le_hyp_3986
  have h_log_hyp_546 : Real.log CoreArithmeticNs3504 + Real.log M ≤ sc.T / 2 := by
    rw [← Real.log_mul (by positivity) h_lt_hyp_276.ne', ← hNM]; exact h_le_hyp_3986
  have h_exp_le_hyp_50 : ((CoreArithmeticNs3504 * M : ℕ) : ℝ) ≤ Real.exp (sc.T / 2) :=
    (Real.log_le_iff_le_exp (by rw [hNM]; positivity)).1 h_le_hyp_3986
  have matrix_linear_eq_lem_5150 : Real.exp (sc.T / 2) ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
  have h_step_hyp_23164 : (q₀ : ℝ) ^ m * sc.T ^ cF ≤ q' :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by omega)) (by positivity)) hq'
  have h_step_hyp_53930 : ConvexMeasureNs326 cF sc g := ConvexMeasureNs326.mono (by omega) hR
  have h_le_hyp_14450 : (g.β * sc.T) ^ cF ≤ sc.G := le_trans (pow_le_pow_right₀ h_le_hyp_5322 (by omega)) hG
  have h_ideal_eq_hyp_18 : sc.e * sc.T ^ 20 ≤ 1 := by
    have h_le_hyp_11598 : (sc.T ^ (cF + 30))⁻¹ ≤ (sc.T ^ 20)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega))
    have := mul_le_mul_of_nonneg_right (artin_galois_eq_lem_7246.trans h_le_hyp_11598) (by positivity : (0 : ℝ) ≤ sc.T ^ 20)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  obtain ⟨r, B'', h_step_hyp_4640⟩ := ConvexMeasureNs2120.disjoint_exists_lem_62 (M := M) X₁ E X' hU
  obtain ⟨h_le_hyp_8378, h_le_hyp_6386, hVr, h_le_hyp_8298, h_cont_hyp_88, h_det_hyp_82, hXB, h_step_hyp_57400, h_step_hyp_18696⟩ := ConvexMeasureNs2120.witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_4640
  let matrix_linear_eq_lem_662 : ZMod CoreArithmeticNs3504 × ZMod M × ZMod q' × (ZMod q × ZMod CoreArithmeticNs3504) ≃
      (ZMod M × ZMod q') × (ZMod CoreArithmeticNs3504 × (ZMod q × ZMod CoreArithmeticNs3504)) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, t.2.2.2))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hBX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B'' X') := (convex_measure_iff_lem_102.1 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_8378 matrix_linear_eq_lem_662)).1
  have h_eq_hyp_1434 := convex_measure_iff_lem_102.1 hBX
  have h_step_hyp_15522 : MatrixLinearNs1134 X' := h_eq_hyp_1434.2.1
  have hLr : Loc r := hVr.2.1
  have h_step_hyp_49070 : Loc (ConvexMeasureNs2120.zmodZmodDef_146 r B'' X₁ E) := h_step_hyp_57400.1
  have hLc : Loc (mvpoly_poly_eq_lem_28 X₁ E) := h_cont_hyp_88.2.1
  have h_step_hyp_59080 : Loc B'' := h_eq_hyp_1434.1.1
  have h_step_hyp_51222 : Loc (mvpoly_poly_eq_lem_28 B'' (mvpoly_poly_eq_lem_28 X₁ E)) := ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_59080 hLc Prod.mk
  have h_le_hyp_1048 : Loc (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' (mvpoly_poly_eq_lem_28 X₁ E))) := ConvexMeasureNs72.convex_measure_eq_lem_6678 hLr h_step_hyp_51222 Prod.mk
  have hlq : Real.log q ≤ sc.T / 4 := h_log_hyp_70
  have h_ne_zero_hyp_124 : H (mvpoly_poly_eq_lem_28 X₁ E) ≤ sc.T := by
    refine (log_card_sum_le_lem_20 hLc).trans ?_
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul h_step_hyp_16228.ne' (by positivity)]
    linarith
  have h_le_hyp_854 : H (ConvexMeasureNs2120.zmodZmodDef_146 r B'' X₁ E) ≤ sc.T := by
    refine (log_card_sum_le_lem_20 h_step_hyp_49070).trans ?_
    rw [ZMod.card]; linarith
  have h_eq_hyp_7700 : H (mvpoly_poly_eq_lem_28 B'' (mvpoly_poly_eq_lem_28 X₁ E)) ≤ sc.T := by
    refine (log_card_sum_le_lem_20 h_step_hyp_51222).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul h_lt_hyp_276.ne' (by positivity), Real.log_mul h_step_hyp_16228.ne' (by positivity)]
    linarith
  have hHs : H (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' (mvpoly_poly_eq_lem_28 X₁ E))) ≤ 2 * sc.T := by
    refine (log_card_sum_le_lem_20 h_le_hyp_1048).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul h_lt_hyp_276.ne' (by positivity), Real.log_mul h_step_hyp_16228.ne' (by positivity)]
    linarith
  have h_step_hyp_15180 : IsConvexMeasureEqPred184 (ConvexMeasureNs2120.zmodZmodDef_146 r B'' X₁ E) (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' (mvpoly_poly_eq_lem_28 X₁ E))) := by
    intro ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [ConvexMeasureNs2120.zmodZmodDef_146, h1, h2, h3, h4]
  have h_fin_place_prod_eq_hyp_2 : IsConvexMeasureEqPred184 (ConvexMeasureNs2120.zmodZmodDef_188 X₁ E X') (mvpoly_poly_eq_lem_28 X' (mvpoly_poly_eq_lem_28 X₁ E)) := by
    intro ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [ConvexMeasureNs2120.zmodZmodDef_188, h1, h2, h3]
  have h_step_hyp_4658 : IsConvexMeasureEqPred184 (mvpolyPolyDef_12 B'' (core_arithmetic_iff_lem_206 X')) (mvpoly_poly_eq_lem_28 B'' X') := by
    intro ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h1, h2]
  have h_exp_card_le_hyp : (Fintype.card (ZMod CoreArithmeticNs3504) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]; exact h_le_hyp_11590.trans (h_exp_le_hyp_50.trans matrix_linear_eq_lem_5150)
  have h2 := convex_measure_prop_of_exp_coprime_lem w h_step_hyp_27050 val_fld_1388 h_le_hyp_6240 hcop hLr h_exp_card_le_hyp h_le_hyp_6386 hVr
    (fun d : ZMod CoreArithmeticNs3504 => ((d.val : ℕ) : ℤ)) h_le_hyp_8298
    (by rw [ConvexMeasureNs72.abs_eq_zero_lem_78 (fun o ho => ho (ConvexMeasureNs2120.convex_measure_ne_lem_40 o))]; linarith [sc.core_arithmetic_lt_lem_244])
  have h_step_hyp_24332 : (Fintype.card (ZMod (CoreArithmeticNs3504 * M)) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]; exact h_exp_le_hyp_50.trans matrix_linear_eq_lem_5150
  have h_step_hyp_49338 : 2 * CoreArithmeticNs3504 * q' / q + q' / M + q / (CoreArithmeticNs3504 * M) ≤ sc.τ / 4 := by
    have a1 : (CoreArithmeticNs3504 : ℝ) * q' / q ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ h_step_hyp_16228 hD0]; linarith
    have a2 : (q' : ℝ) / M ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ h_lt_hyp_276 hD0]
      have : (q' : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (by linarith) hD1) h_step_hyp_25678
      nlinarith [le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ q) hD1]
    have a3 : (q : ℝ) / (CoreArithmeticNs3504 * M) ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      nlinarith
    have val_fld_5152 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (cF + 30) := pow_le_pow_right₀ h_le_hyp_5322 (by omega)
    have polynomial_rings_le_lem_1128 : 16 / (g.β * sc.T) ^ (cF + 30) ≤ sc.τ := by
      refine le_trans ?_ h_mem_hyp_2884
      rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ h_ne_zero_hyp_1696]
      nlinarith
    have e2 : 2 * (CoreArithmeticNs3504 : ℝ) * q' / q = 2 * ((CoreArithmeticNs3504 : ℝ) * q' / q) := by ring
    rw [e2]
    have : 1 / (g.β * sc.T) ^ (cF + 30) = (16 / (g.β * sc.T) ^ (cF + 30)) / 16 := by ring
    linarith
  have h1 := convex_measure_prop_of_exp_coprime_lem w h_step_hyp_27050 J (CoreArithmeticNs3504 := 1) le_rfl (fun P _ => Nat.coprime_one_left _) h_step_hyp_49070 h_step_hyp_24332 h_det_hyp_82 hXB
    (fun b : ZMod (CoreArithmeticNs3504 * M) => ((b.val : ℕ) : ℤ)) h_le_hyp_8298 ((ConvexMeasureNs2120.convex_measure_ne_lem_90 h_step_hyp_4640).trans h_step_hyp_49338)
  have h3 := hF w sc g h_step_hyp_53930 h_le_hyp_14450 q₀ hq₀ h_le_hyp_7478 l L h_step_hyp_45838 hL a m hm hst hle hon h_le_hyp_860 q' h_step_hyp_23164 M h_le_hyp_2012 h_log_le_hyp_84 val_fld_1388 B'' X' hBX
  have hC := ζ'.cell M h_le_hyp_2012 h_log_le_hyp_84 val_fld_1388 B'' X' hBX
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_148 w h_step_hyp_27050 h_le_hyp_8298 h_step_hyp_51222 h_eq_hyp_7700
  have key := ConvexMeasureNs1888.convex_measure_prop_lem_262 w.A h_le_hyp_8378 h_step_hyp_15180 h_step_hyp_18696 h_step_hyp_57400 h_fin_place_prod_eq_hyp_2 h_step_hyp_4658 h_cont_hyp_88 (h_step_hyp_27050.mean _ h_le_hyp_8298) (val_fld_1388.mean _ h_le_hyp_6386)
    (J.mean _ h_det_hyp_82) (ζ'.mean _ h_step_hyp_15522) (h_step_hyp_27050.fix _ h_le_hyp_8298) (val_fld_1388.fix _ h_le_hyp_6386) (J.fix _ h_det_hyp_82) (ζ'.fix _ h_step_hyp_15522)
    (by linarith [sc.polynomial_rings_lt_lem_40] : (0 : ℝ) ≤ 50 * sc.e) (by positivity : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹)
    (one_le_pow₀ val_fld_5822 : (1 : ℝ) ≤ sc.T ^ 3) h_ne_zero_hyp_124 h_le_hyp_854 h1 h2 h3 hC polynomial_rings_le_of_mvpoly_poly_lem_152
  exact key.trans (ConvexMeasureNs1888.core_arithmetic_le_lem_1114 hT sc.polynomial_rings_lt_lem_40.le h_ideal_eq_hyp_18 hHs (by linarith) (by linarith))

end ArtinDedekindLSeries.PolynomialRingsNs50
