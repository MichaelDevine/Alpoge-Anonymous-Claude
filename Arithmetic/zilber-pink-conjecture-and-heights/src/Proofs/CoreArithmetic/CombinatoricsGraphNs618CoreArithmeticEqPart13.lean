module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsLe1342
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618LogLe956
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGalois2674
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumExists180
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGaloisLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart5
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic1672
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogAbsLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem core_arithmetic_eq_zero_lem_848 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} (s : Finset σ) :
    core_arithmetic_prop_lem_1546 s (fun _ => (0 : X)) = 0 := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, CoreArithmeticNs3666.convex_measure_eq_lem_2852]

namespace CoreArithmeticNs884

theorem log_card_le_lem_184 (hR : IsPrimeCardExistsPred2) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc sc' : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (Lp : ℕ)
    (t : TowerConstants g Lp) (L : CoreArithmeticNs884) (G₀ e₀ ε₀ : ℝ), L.MatrixLinearNs364 c sc' g t G₀ e₀ ε₀ →
    sc'.T = sc.T ^ 20 → sc.T ^ 8 ≤ (L.N : ℝ) → (L.N : ℝ) ≤ 2 * sc.T ^ 8 → sc.T ^ 20 ≤ g.β → sc'.e ≤ (sc'.T ^ 2)⁻¹ → 0 < L.n →
    Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T →
    ∀ (MatrixLinearNs1768 : ∀ r k, w.ArtinGaloisNs814 sc'.ω (L.CoreArithmeticNs3984 k) sc'.n (t.trunc r).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc'.τ ε₀)
      (MatrixLinearNs1444 : ∀ r k, w.ArtinGaloisNs814 sc'.ω (L.M k) sc'.n (t.trunc r).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc'.τ ε₀),
    (∀ r k (X : towerBound → ZMod (L.CoreArithmeticNs3984 k)), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem ((MatrixLinearNs1768 r k).Y X) ≤ 2 * √sc.T) →
    ∀ (n' : ℕ), L.n ≤ n' → n' ≤ 2 * L.b * L.n + L.b₀ → ∀ κ : ℝ, 0 ≤ κ → 16 * (L.n : ℝ) * κ * sc.T ≤ 1 →
    (∀ k, 0 < k → k < L.n → -κ ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω =>
          (((matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((MatrixLinearNs1444 (L.n - k) k).Y (matrixLinearDef_666 (L.M k) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 k)))) →
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω =>
          (((matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ((MatrixLinearNs1444 L.n 0).Y (matrixLinearDef_666 (L.M 0) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 0))) ≤ 1 / (2 * sc.T) := by
  obtain ⟨c₁, h_eq_hyp_6070⟩ := artin_galois_prop_lem_2674 hR
  obtain ⟨c₂, h_coeff_eq_hyp_48⟩ := artin_galois_lt_lem_260 hR
  refine ⟨max (max c₁ c₂) 3, ?_⟩
  intro w sc sc' g Lp t L G₀ e₀ ε₀ hF hT' hN1 hN2 hβ matrix_linear_eq_zero_lem_1192 core_arithmetic_le_lem_1142 hT MatrixLinearNs1768 MatrixLinearNs1444 matrix_eq_zero_lem_168 n' hn hk κ hκ h_le_hyp_8556 hpos
  have hF₁ : L.MatrixLinearNs364 c₁ sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have hF₂ : L.MatrixLinearNs364 c₂ sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have h_step_hyp_11274 : L.MatrixLinearNs364 3 sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_14216 : (100 : ℝ) ≤ sc'.T := sc'.artin_galois_le_lem_1846
  have hTT' : sc.T ≤ sc'.T := by rw [hT']; exact le_self_pow₀ val_fld_5822 (by norm_num)
  have h_ne_zero_hyp_1696 : 0 ≤ g.β := le_trans (by positivity) hβ
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  obtain ⟨gc, coreArithmeticDef_1412, matrix_linear_mem_lem_2216, h_mem_hyp_1758, h_exists_hyp_348⟩ := L.disjoint_exists_lem_14
  have hB := h_eq_hyp_6070 w sc' g Lp t L G₀ e₀ ε₀ hF₁ MatrixLinearNs1768 MatrixLinearNs1444
  have hS : ∀ j < L.N, dist ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • (gc j • L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768)))
      ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768)) ≤
      2 * L.n * g.β / sc'.T + 20 * L.n * sc'.e * g.β := fun j hj =>
    h_coeff_eq_hyp_48 w sc' g Lp t (L.coreArithmeticDef_1430 j hj) G₀ e₀ ε₀ (hF₂.coreArithmeticDef_1430 j hj) MatrixLinearNs1768 (gc j) (fun k hk => (matrix_linear_mem_lem_2216 j hj).1 k hk)
  have hu3 : sc'.T ^ 3 ≤ (L.u : ℝ) := h_step_hyp_11274.card_le_fld_26
  have h_lt_hyp_156 : (0 : ℝ) < L.u := lt_of_lt_of_le (by positivity) hu3
  have hx0 : 0 ≤ ((L.n : ℝ) + 2) / L.u := by positivity
  have h_step_hyp_16180 : ((L.n : ℝ) + 2) / L.u ≤ (sc'.T ^ 2)⁻¹ := by
    rw [div_le_iff₀ h_lt_hyp_156]
    have h3 : (sc'.T ^ 2)⁻¹ * sc'.T ^ 3 = sc'.T := by field_simp
    calc ((L.n : ℝ) + 2) ≤ sc'.T := hF.card_le
      _ = (sc'.T ^ 2)⁻¹ * sc'.T ^ 3 := h3.symm
      _ ≤ (sc'.T ^ 2)⁻¹ * L.u := mul_le_mul_of_nonneg_left hu3 (by positivity)
  have hu : ((L.n : ℝ) + 2) / L.u ≤ 1 / 2 := by
    refine le_trans h_step_hyp_16180 ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have h_le_hyp_8126 : 24 * (L.n : ℝ) ≤ sc.T := by
    have h_log_le_hyp_924 : (4 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h := Real.exp_one_lt_d9
      have h0 := (Real.exp_pos 1).le
      calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 2.7182818286 ^ 4 := by gcongr
        _ ≤ 100 := by norm_num
    have h_log_hyp_118 : (4 : ℝ) ≤ L.b * Real.log ((L.q₀ : ℕ) : ℝ) := by
      have h1 : (100 : ℝ) ≤ (L.u : ℝ) := le_trans (by nlinarith) hu3
      have h2 : Real.log (L.u : ℝ) = L.b * Real.log ((L.q₀ : ℕ) : ℝ) := by
        simp [CoreArithmeticNs884.u, Real.log_pow]
      rw [← h2]
      exact le_trans h_log_le_hyp_924 (Real.log_le_log (by norm_num) h1)
    have polynomial_rings_eq_lem_496 : 6 * L.b * L.n ≤ 2 * L.b * L.n + L.b₀ := by nlinarith [L.prop_fld_2184, L.prop_fld_338]
    have hlq : 0 ≤ Real.log ((L.q₀ : ℕ) : ℝ) := Real.log_nonneg polynomial_rings_eq_lem_774
    have h1 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) =
        ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) := Real.log_pow _ _
    have h2 : ((6 * L.b * L.n : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) ≤
        ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast polynomial_rings_eq_lem_496) hlq
    have h3 : 24 * (L.n : ℝ) ≤ ((6 * L.b * L.n : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left h_log_hyp_118 (by positivity : (0 : ℝ) ≤ 6 * L.n)
      nlinarith
    linarith
  have h_mem_hyp_2734 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc'.T := le_trans hT hTT'
  have hcop := artin_galois_prop_lem_96 w sc' g t L MatrixLinearNs1768 MatrixLinearNs1444 hn hk core_arithmetic_le_lem_1142 gc coreArithmeticDef_1412 h_exists_hyp_348
    (fun j hj => h_mem_hyp_1758.1.comp fun x => x ⟨j, hj⟩) hκ hB hS hpos h_mem_hyp_2734 hu
  have hq : (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n) =
      (L.q₀ : ℕ) ^ (n' - L.n) * (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n') := by
    rw [← pow_add]; congr 1; omega
  have hY' : MatrixLinearNs1134 fun ω (j : Fin L.N) => ((((coreArithmeticDef_1412 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ)) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))) :=
    h_mem_hyp_1758.comp (convex_measure_eq_lem_1394 fun _ => zmod_eq_lem_70 hq)
  have h_card_hyp_92 : Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤ sc.T := by
    rw [ZMod.card]
    refine le_trans ?_ hT
    push_cast
    exact Real.log_le_log (pow_pos (by linarith) _) (pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by omega))
  have hvol : (w.A.pl L.q₀).convex_measure_eq_lem_7024 ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768)) = 0 :=
    ((w.A.pl L.q₀).abs_eq_zero_lem_218 _ 0).2.1
  have hε : (0 : ℝ) < (sc.T ^ 3)⁻¹ := by positivity
  have prop_fld_734 : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have hsum := log_le_of_card_lem w _ hvol (fun (j : Fin L.N) ω => ((((coreArithmeticDef_1412 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ)) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) hY' (by positivity) h_card_hyp_92 hε prop_fld_734
    (fun j => hcop j j.2)
  have hX : norm_integral_eq_of_measurable_lem (L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768) ≤ L.n * (2 * √sc.T) := by
    unfold CoreArithmeticNs884.matrixLinearDef_1008
    have h0 := core_arithmetic_eq_zero_lem_848 (X := w.A.M.F) (Finset.range L.n)
    calc norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 (Finset.range L.n) fun k => (MatrixLinearNs1768 (L.n - k) k).Y (L.X k))
        = dist (core_arithmetic_prop_lem_1546 (Finset.range L.n) fun k => (MatrixLinearNs1768 (L.n - k) k).Y (L.X k))
            (core_arithmetic_prop_lem_1546 (Finset.range L.n) fun _ => (0 : w.A.M.F)) := by rw [h0]; rfl
      _ ≤ ∑ k ∈ Finset.range L.n, dist ((MatrixLinearNs1768 (L.n - k) k).Y (L.X k)) 0 := sum_le_lem_206 _ _ _
      _ ≤ ∑ _k ∈ Finset.range L.n, 2 * √sc.T :=
          Finset.sum_le_sum fun k hk => matrix_eq_zero_lem_168 _ _ _ (L.core_arithmetic_eq_lem_1118 (Finset.mem_range.1 hk))
      _ = L.n * (2 * √sc.T) := by simp
  have hD : dist ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768)) Chain2.o ≤
      g.β * norm_integral_eq_of_measurable_lem (L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768) := by
    rw [(w.A.pl L.q₀).abs_eq_zero_lem_38]
    calc norm_integral_eq_of_measurable_lem (g.β.toNNReal • L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768).matrix_linear_eq_lem_3254
        ≤ norm_integral_eq_of_measurable_lem (g.β.toNNReal • L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768) := FilteredRingGrading.matrix_linear_le_lem_668 (w.A.pl L.q₀).convex_measure_eq_lem_1214 _
      _ = g.β * norm_integral_eq_of_measurable_lem (L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768) := by
          rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, Real.coe_toNNReal _ h_ne_zero_hyp_1696]
  have h_le_hyp_14896 : coreArithmeticDef_620 (((L.n : ℝ) + 2) / L.u) sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    have h_step_hyp_14216 : sc.T ^ 12 ≤ sc'.T ^ 2 := by
      rw [hT', ← pow_mul]; exact pow_le_pow_right₀ val_fld_5822 (by norm_num)
    apply core_arithmetic_le_lem_862 hx0 (by positivity) hu
    · calc ((L.n : ℝ) + 2) / L.u ≤ (sc'.T ^ 2)⁻¹ := h_step_hyp_16180
        _ ≤ (sc.T ^ 12)⁻¹ := inv_anti₀ (by positivity) h_step_hyp_14216
        _ ≤ 2 * ((sc.T ^ 3)⁻¹) ^ 4 := by
            rw [inv_pow, ← pow_mul]
            have : (0 : ℝ) ≤ (sc.T ^ 12)⁻¹ := by positivity
            linarith
    · apply core_arithmetic_le_lem_614 hx0 (by positivity)
      have := mul_le_mul_of_nonneg_right h_step_hyp_16180 (sq_nonneg sc'.T)
      rwa [inv_mul_cancel₀ (by positivity)] at this
  have hF0 : 0 ≤ coreArithmeticDef_620 (((L.n : ℝ) + 2) / L.u) sc'.T := Real.sqrt_nonneg _
  exact core_arithmetic_prop_lem_1672 h_le_hyp_13692 hT' hN1 hN2 hβ matrix_linear_eq_zero_lem_1192 (Nat.cast_nonneg _) h_le_hyp_8126 h_le_hyp_8556 hF0 h_le_hyp_14896 dist_nonneg hX dist_nonneg hD
    le_rfl le_rfl hsum

end CoreArithmeticNs884
end AnalyticZeroFree
