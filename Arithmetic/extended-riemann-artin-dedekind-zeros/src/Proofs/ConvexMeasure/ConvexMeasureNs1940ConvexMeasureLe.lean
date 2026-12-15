module

public import Proofs.ConvexMeasure.ConvexMeasureNs1846ZmodEqPred18
public import Proofs.ConvexMeasure.ConvexMeasureGenNs2GenConvexMeasureMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1940

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846
open PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureGenNs2

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem convex_measure_le_lem_852 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x y : X) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have h := convex_measure_le_lem_3988 x y
  have hi := (abs_le.1 (abs_le_lem_606 x y)).2
  have h2 : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 ≤ (norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y) ^ 2 := by
    rw [h]; nlinarith [convex_measure_eq_zero_lem_728 x, convex_measure_eq_zero_lem_728 y]
  exact (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (by positivity [convex_measure_eq_zero_lem_728 x, convex_measure_eq_zero_lem_728 y]) two_ne_zero).1 h2

private theorem sum_le_lem_596 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} (s : Finset σ)
    (u : σ → X) : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s u) ≤ ∑ i ∈ s, norm_integral_eq_of_measurable_lem (u i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_le_lem_852 _ _).trans (add_le_add le_rfl ih)

private theorem card_le_of_log_zmod_lem_2 {A : towerBound → ∀ α, ZMod (Q α)} (hA : MatrixLinearNs1134 A) {z : ℝ} (hz : ∀ α, Real.log (Q α) ≤ z) :
    H A ≤ Fintype.card (Φ × Fin (r + 1)) * z := by
  rw [MatrixLinearNs1134.H hA, Fintype.card_pi]
  simp only [ZMod.card]
  push_cast
  rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
  calc ∑ α, Real.log (Q α) ≤ ∑ _α : Φ × Fin (r + 1), z := Finset.sum_le_sum fun α _ => hz α
    _ = Fintype.card (Φ × Fin (r + 1)) * z := by simp

theorem convex_measure_prop_of_log_card_lem_32 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) (core_arithmetic_eq_lem_15176 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, ConvexMeasureNs1910 sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (diff_on_diff_exists_lem_8 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : towerBound → ∀ α, ZMod (Q' α)) (A : towerBound → ∀ α, ZMod (Q α)) (h_step_hyp_31534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A))
    (P : Nat.Primes) (h_step_hyp_36616 : P ∈ sc.ω.S)
    (E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : MatrixLinearNs1134 E)
    (h_step_hyp_42726 : ∀ α, card_abs_prod_le_lem (fun o => E o α ≠ matrixLinearDef_666 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) :
    norm_integral_eq_of_measurable_lem (primeZmodDef_22 (w := w) P sc.n (IsZmodEqPred18 ρ₀ g) E v) ≤ sc.T ^ (1 / 200 : ℝ) ∧
      norm_integral_eq_of_measurable_lem (primeZmodDef_56 (w := w) P ρ₀ A) ≤ sc.T ^ (1 / 200 : ℝ) ∧
      -(ConvexMeasureNs1482.tendstoDef sc 3 * norm_integral_eq_of_measurable_lem (primeZmodDef_56 (w := w) P ρ₀ A)) ≤
        tensorLiouvilleDef_126 (primeZmodDef_22 (w := w) P sc.n (IsZmodEqPred18 ρ₀ g) E v) (primeZmodDef_56 (w := w) P ρ₀ A) := by
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P h_step_hyp_36616
  set t := primeZmodDef_22 (w := w) P sc.n (IsZmodEqPred18 ρ₀ g) E v with ht
  set p := primeZmodDef_56 (w := w) P ρ₀ A with hp
  set ϱ : ℝ≥0 := (r : ℝ≥0) + ρ₀ with h_step_hyp_40430
  set u := sc.T ^ (1 / 1000 : ℝ) with h_step_hyp_27284
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := zero_le_one.trans val_fld_5822
  have hu1 : 1 ≤ u := Real.one_le_rpow val_fld_5822 (by norm_num)
  have hu0 : 0 ≤ u := by linarith
  have hu3 : u ^ 3 ≤ sc.T ^ (1 / 200 : ℝ) := by
    rw [h_step_hyp_27284, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hu2 : u ^ 2 ≤ sc.T ^ (1 / 200 : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by norm_num)) hu3
  have h_step_hyp_24928 : u * u ≤ sc.T := by
    rw [h_step_hyp_27284, ← Real.rpow_add (zero_lt_one.trans_le val_fld_5822)]
    calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_hyp_10740 : (ϱ : ℝ) ≤ u := by rw [h_step_hyp_40430]; push_cast; exact hρ
  have hcard : (Fintype.card (Φ × Fin (r + 1)) : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hΦ : (Fintype.card Φ : ℝ) ≤ u := by
    refine le_trans ?_ hnm
    rw [hcard]
    have h0 : (0 : ℝ) ≤ Fintype.card Φ := by positivity
    nlinarith
  have hA : MatrixLinearNs1134 A := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_31534
  have hX : Loc X := h_step_hyp_31534.1.comp Prod.fst
  have h_log_hyp_334 : Indep A X := (MatrixLinearNs1134.mvpoly_poly_val_le_lem h_step_hyp_31534).symm
  have ha : ∀ φ, IsConvexMeasureEqPred56 sc.n (IsZmodEqPred18 ρ₀ g φ) := fun φ i => (hst (φ, i)).smul _
  have h_lt_hyp_82 : ∀ φ i, ∀ μ ∈ matrix_linear_eq_lem_80 (P : ℕ), IsZmodEqPred18 ρ₀ g φ i 0 μ ≤ ϱ := by
    intro φ i μ _
    show (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ϱ
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ (r : ℝ≥0) := by exact_mod_cast Nat.sub_le r i
    calc (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ((r : ℝ≥0) + ρ₀) * 1 :=
          mul_le_mul (add_le_add h1 le_rfl) (hg _ _ _) (by positivity) (by positivity)
      _ = ϱ := mul_one _
  have h_log_height_hyp_28 : H A ≤ u * u :=
    (card_le_of_log_zmod_lem_2 hA diff_on_diff_exists_lem_8).trans (mul_le_mul_of_nonneg_right hnm hu0)
  have h_step_hyp_45158 : ∀ {Γ : Type} (Z : towerBound → Γ), Loc Z → IsConvexMeasureEqPred184 Z A → norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Z) ≤ u := by
    intro Γ Z IsConvexMeasureExistsPred82 h_mem_hyp_714
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82]
    calc √(H Z) ≤ √(u * u) := Real.sqrt_le_sqrt ((log_card_sum_le_lem_82 hA.1 h_mem_hyp_714).trans h_log_height_hyp_28)
      _ = u := Real.sqrt_mul_self hu0
  have hpn : norm_integral_eq_of_measurable_lem p ≤ u ^ 2 := by
    rw [hp]
    unfold primeZmodDef_56
    refine (convex_measure_le_lem_852 _ _).trans ?_
    rw [convex_measure_eq_lem_6884]
    have h1 : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 (Finset.range r) fun i => IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => IsZmodZmodLePred6 i (A o)) ≤ r * u := by
      refine (sum_le_lem_596 _ _).trans ?_
      calc ∑ i ∈ Finset.range r, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => IsZmodZmodLePred6 i (A o))
          ≤ ∑ _i ∈ Finset.range r, u :=
            Finset.sum_le_sum fun i _ => h_step_hyp_45158 _ (hA.1.comp (IsZmodZmodLePred6 i)) (fun o o' h => congrArg (IsZmodZmodLePred6 i) h)
        _ = r * u := by simp
    have h2 := h_step_hyp_45158 A hA.1 (fun o o' h => h)
    calc norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 (Finset.range r) fun i => IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => IsZmodZmodLePred6 i (A o)) +
          ρ₀ * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' A) ≤ r * u + ρ₀ * u := by gcongr
      _ = ((r : ℝ) + ρ₀) * u := by ring
      _ ≤ u * u := by gcongr
      _ = u ^ 2 := by ring
  have h_log_le_hyp_12 : (sc.n : ℝ) * Real.log P ≤ u := by
    have h_step_hyp_49020 := (sc.computable_exists_lem_38 P h_step_hyp_36616).2
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.prop.pos
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := by gcongr
      _ ≤ u := mvpoly_poly_supp_mem_lem_114.2.1
  have hsq : √((Fintype.card (Fin (r + 1)) : ℝ) * sc.n * Real.log P) ≤ ((r : ℝ) + 1) * u := by
    have hx1 : 1 ≤ ((r : ℝ) + 1) * u := by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    calc √((Fintype.card (Fin (r + 1)) : ℝ) * sc.n * Real.log P)
        ≤ √((((r : ℝ) + 1) * u) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [Fintype.card_fin, mul_assoc]
          push_cast
          calc ((r : ℝ) + 1) * (sc.n * Real.log P) ≤ ((r : ℝ) + 1) * u := by gcongr
            _ ≤ (((r : ℝ) + 1) * u) ^ 2 := by nlinarith
      _ = ((r : ℝ) + 1) * u := Real.sqrt_sq (by positivity)
  have matrix_linear_le_lem_796 : ∀ φ, norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 (w.sys P h7) sc.n (IsZmodEqPred18 ρ₀ g φ) (fun o l => E o (φ, l)) v) ≤
      ϱ * (((r : ℝ) + 1) * u) := by
    intro φ
    have IsConvexMeasureExistsPred82 := convex_measure_eq_of_zmod_lem_72 P sc.n hE φ
    cases v with
    | none =>
      refine (AnalyticZeroFree.Cone.log_card_le_lem_150 (w.sys P h7) (fun i => ha φ (Fin.rev i))
        (fun i μ hμ => h_lt_hyp_82 φ (Fin.rev i) μ hμ) IsConvexMeasureExistsPred82).trans ?_
      gcongr
    | some z =>
      refine (AnalyticZeroFree.Cone.log_card_le_lem_150 (w.sys P h7) (ha φ) (h_lt_hyp_82 φ) (zmod_eq_lem_1144 P sc.n IsConvexMeasureExistsPred82 z)).trans ?_
      gcongr
  have core_arithmetic_eq_lem_4152 : norm_integral_eq_of_measurable_lem t ≤ u ^ 3 := by
    rw [ht]
    unfold primeZmodDef_22
    simp only [h7, ↓reduceDIte]
    refine (sum_le_lem_596 _ _).trans ?_
    refine (Finset.sum_le_sum fun φ _ => matrix_linear_le_lem_796 φ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card Φ : ℝ) * (ϱ * (((r : ℝ) + 1) * u)) = (Fintype.card Φ * ((r : ℝ) + 1)) * ϱ * u := by ring
      _ ≤ u * u * u := by
          gcongr
          rw [← hcard]; exact hnm
      _ = u ^ 3 := by ring
  set η : ℝ := Fintype.card Φ * (4 * ϱ * (2 * sc.e)) with hη
  have matrix_linear_mem_of_ideal_lem_42 : ∀ g' : convexMeasureDef_312, convex_measure_eq_lem_1760 g' X = X → dist (g' • t) t ≤ η := by
    intro g' hg'
    rw [ht, convex_measure_prop_of_zmod_lem_288 P sc.n h7 _ ha v hE g', dist_comm]
    refine (convex_measure_prop_of_zmod_lem_158 P sc.n h7 _ ha h_lt_hyp_82 v hE (hE.convex_measure_eq_lem_1760 g')).trans ?_
    have hs := convex_measure_le_of_prime_card_lem mvpoly_poly_supp_mem_lem_114 P h_step_hyp_36616 hnm X hX E hE h_step_hyp_42726 g' hg'
    rw [hη]
    gcongr
  obtain ⟨q, hqX, hqt⟩ := convex_measure_le_lem_3832 X matrix_linear_mem_of_ideal_lem_42
  have hqp : 0 ≤ tensorLiouvilleDef_126 q p := by
    rw [hp]
    unfold primeZmodDef_56
    refine le_trans ?_ (convex_measure_le_lem_3684 q _ _)
    have h1 : ∀ i, tensorLiouvilleDef_126 q (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => IsZmodZmodLePred6 i (A o)) = 0 := fun i =>
      (convex_measure_eq_zero_lem_106 (h_log_hyp_334.symm.mono (fun o o' h => h) (fun o o' h => congrArg (IsZmodZmodLePred6 i) h)) hqX).2
    have h2 : tensorLiouvilleDef_126 q (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' A) = 0 := (convex_measure_eq_zero_lem_106 h_log_hyp_334.symm hqX).2
    have h3 := abs_sum_le_lem_160 q (Finset.range r) fun i => IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => IsZmodZmodLePred6 i (A o)
    simp only [h1, Finset.sum_const_zero] at h3
    rw [convex_measure_eq_lem_5064, h2, mul_zero]
    linarith
  have h_step_hyp_21680 : η ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
    have he := sc.polynomial_rings_lt_lem_40
    have mvpoly_poly_tot_deg_le_lem_206 : (Fintype.card Φ : ℝ) * ϱ ≤ sc.T :=
      (mul_le_mul hΦ h_le_hyp_10740 (by positivity) hu0).trans h_step_hyp_24928
    have h1 := ArtinDedekindLSeries.ConvexMeasureNs1482.CoreArithmeticNs1232.core_arithmetic_le_lem_5854 mvpoly_poly_supp_mem_lem_114
    have h13 : ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
      unfold ConvexMeasureNs1482.tendstoDef
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have h_dvd_hyp_98 : η = 8 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e := by rw [hη]; ring
    rw [h_dvd_hyp_98]
    have h_eq_hyp_8048 : 8 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e ≤ 8 * (sc.T * sc.e) := by
      rw [mul_assoc]; gcongr
    have h_step_hyp_45116 : 0 ≤ sc.T * sc.e := by positivity
    have h_eq_hyp_8490 : 1000 * (sc.T * sc.e) ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by rw [← mul_assoc]; exact h1
    linarith
  have hdist : dist t q ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by rw [dist_comm]; exact hqt.trans h_step_hyp_21680
  refine ⟨core_arithmetic_eq_lem_4152.trans hu3, hpn.trans hu2, ?_⟩
  have hd := (abs_le.1 (abs_le_lem_896 p t q)).1
  rw [convex_measure_eq_lem_500 p q] at hd
  rw [convex_measure_eq_lem_500 t p]
  have hpn0 := convex_measure_eq_zero_lem_728 p
  nlinarith

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1940
