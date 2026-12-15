module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs150CombinatoricsGraphLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs150ConvexMeasure730
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CombinatoricsGraphNs150

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries

section ConvexMeasureNs170

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_prop_of_bij_lem_6 {κ m N : ℕ} {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    (b : ℤ) (x : MatrixLinearNs2330 𝓔 N) : Function.Bijective fun A : MatrixLinearNs796 (κ := κ) Q => convexMeasureDef_326 b A x := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun A A' h => ?_, rfl⟩
  funext α
  have := congrFun h α
  simpa [convexMeasureDef_326] using this

theorem convex_measure_eq_lem_708 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (f : Γ' → Γ) (hf : CoreArithmeticNs118 f)
    (t : ℕ → ConvexMeasureNs1988 w Γ) (n : ℕ) (X : towerBound → Γ') :
    (ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs.log_card_sum_le_lem (fun i => PolynomialRingsNs52.tensorLiouvilleDef_10 f hf (t i)) n).Y X =
      (ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs.log_card_sum_le_lem t n).Y (fun o => f (X o)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs.log_card_sum_le_lem (fun i => PolynomialRingsNs52.tensorLiouvilleDef_10 f hf (t i)) n).Y X ⊞₂ (t n).Y (fun o => f (X o)) =
      (ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs.log_card_sum_le_lem t n).Y (fun o => f (X o)) ⊞₂ (t n).Y (fun o => f (X o))
    rw [ih]

def convexMeasureDef_378 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (v : Node2) (i' : ℕ) (x : MatrixLinearNs2330 𝓔 N) :
    ↥(Finset.univ.image fun x : MatrixLinearNs2330 𝓔 N => IsConvexMeasureLePred98 v i' (convexMeasureDef_790 𝓔 N x)) :=
  ⟨IsConvexMeasureLePred98 v i' (convexMeasureDef_790 𝓔 N x), Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

def matrixZmodMatrixDef_6 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (v : Node2) (i' : ℕ) (b : ℤ) (α : MatrixLinearNs1586 κ m)
    (θ : ↥(Finset.univ.image fun x : MatrixLinearNs2330 𝓔 N => IsConvexMeasureLePred98 v i' (convexMeasureDef_790 𝓔 N x))) : ℤ :=
  if h : (α.2 : ℕ) ≤ i' then b * θ.1 (α.1, ⟨α.2, h⟩) else 0

theorem convex_measure_prop_lem_114 {sc : CoreArithmeticNs3364} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] {q' : MatrixLinearNs1586 κ m → ℕ} [∀ α, NeZero (q' α)]
    (f : MatrixLinearNs796 (κ := κ) Q → ∀ α, ZMod (q' α)) (h_step_hyp_48842 : CoreArithmeticNs118 f)
    (h_card_hyp_60 : Fintype.card (MatrixLinearNs796 (κ := κ) Q) = Fintype.card (∀ α, ZMod (q' α)))
    (b : ℤ) (v : Node2) (st : MatrixLinearNs1586 κ m → ℕ → ℝ → ℝ≥0) (IsAbsExistsPred380 : ∀ α, w.ConvexMeasureNs1206 sc (q' α) (st α))
    (hinj : ∀ (S : Finset (MatrixLinearNs1586 κ m)) x, Function.Injective fun A => IsZmodZmodPropPred8 f (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) b) S A x)
    {p : ℝ} (hp : p ≤ 1 / 4)
    (h_eq_hyp_1168 : ∀ (A : towerBound → MatrixLinearNs796 (κ := κ) Q) (X : towerBound → MatrixLinearNs2330 𝓔 N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X) → ∀ α,
      card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => f (convexMeasureDef_326 b (A o) (X o)) α) o ≠
        core_arithmetic_iff_lem_206 (fun o => f (A o) α + ((b * IsAbsLePred v (fun l => convexMeasureDef_790 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (q' α))) o) ≤ p)
    (h_eq_hyp_636 : ∀ (A : towerBound → MatrixLinearNs796 (κ := κ) Q) (X : towerBound → MatrixLinearNs2330 𝓔 N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X) → ∀ α,
      card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => f (A o) α + ((b * IsAbsLePred v (fun l => convexMeasureDef_790 𝓔 N (X o) (α.1, l)) α.2 : ℤ) :
        ZMod (q' α))) o ≠ b * IsAbsLePred v (fun l => convexMeasureDef_790 𝓔 N (X o) (α.1, l)) α.2 + core_arithmetic_iff_lem_206 (fun o => f (A o) α) o) ≤
        sc.τ / 4)
    (hrows : ∀ i', ((Finset.univ.image fun x : MatrixLinearNs2330 𝓔 N => IsConvexMeasureLePred98 v i' (convexMeasureDef_790 𝓔 N x)).card : ℝ) ≤
      Real.exp sc.T) :
    Le (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) b)
      (PolynomialRingsNs52.tensorLiouvilleDef_10 f h_step_hyp_48842 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul ((m : ℝ≥0) - (α.2 : ℕ)) (IsAbsExistsPred380 α).toArtinGaloisNs814.toConvexMeasureNs1988))
      (convexMeasureDef_10 m v (convexMeasureDef_790 𝓔 N))
      (m * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * coreArithmeticDef_620 (2 * p + 2 * sc.τ) sc.T)))) := by
  classical
  set MvpolyPolyStruct378 : ∀ α : MatrixLinearNs1586 κ m, ConvexMeasureNs1988 w (ZMod (q' α)) := fun α => (IsAbsExistsPred380 α).toArtinGaloisNs814.toConvexMeasureNs1988 with hKf
  set δ₁ : ℝ := 50 * sc.e + (20 * sc.e + 20 * coreArithmeticDef_620 (2 * p + 2 * sc.τ) sc.T) with hδ₁
  have h_le_hyp_2888 : 0 ≤ δ₁ := by
    have := sc.polynomial_rings_lt_lem_40
    have : 0 ≤ coreArithmeticDef_620 (2 * p + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
    positivity
  have core_arithmetic_le_lem_6836 : ∀ i' < m, Le (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) b) (PolynomialRingsNs52.tensorLiouvilleDef_10 f h_step_hyp_48842 (IsZmodZmodLePred16 MvpolyPolyStruct378 i'))
      (ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs.IsAbsIffPred10 1 fun x => IsConvexMeasureLePred98 v i' (convexMeasureDef_790 𝓔 N x)) (((κ * (m + 1) : ℕ) : ℝ) * δ₁) := by
    intro i' _
    have h := convex_measure_prop_of_exp_bij_lem (sc := sc) f h_step_hyp_48842 h_card_hyp_60 (convexMeasureDef_326 b) (convex_measure_prop_of_bij_lem_6 b)
      (Finset.univ.filter fun α : MatrixLinearNs1586 κ m => (α.2 : ℕ) ≤ i')
      (fun α => if (α.2 : ℕ) ≤ i' then MvpolyPolyStruct378 α else PolynomialRingsNs52.mvpoly_poly_eq_lem_20)
      (fun α hα => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα; simp [hα])
      st IsAbsExistsPred380 (fun α hα => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα; simp [hα, hKf]; rfl)
      (fun x => IsConvexMeasureLePred98 v i' (convexMeasureDef_790 𝓔 N x)) (convexMeasureDef_378 𝓔 v i')
      (fun x x' => by simp [convexMeasureDef_378])
      (by simpa using hrows i') (matrixZmodMatrixDef_6 𝓔 v i' b) hp (hinj)
      (fun A X h_log_hyp_334 α hα => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        have := h_eq_hyp_1168 A X h_log_hyp_334 α
        simpa [matrixZmodMatrixDef_6, convexMeasureDef_378, hα, IsConvexMeasureLePred98] using this)
      (fun A X h_log_hyp_334 α hα => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        have := h_eq_hyp_636 A X h_log_hyp_334 α
        simpa [matrixZmodMatrixDef_6, convexMeasureDef_378, hα, IsConvexMeasureLePred98] using this)
    refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h ?_
    have hc : ((Finset.univ.filter fun α : MatrixLinearNs1586 κ m => (α.2 : ℕ) ≤ i').card : ℝ) ≤ ((κ * (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [Fintype.card_prod])
    exact mul_le_mul_of_nonneg_right hc h_le_hyp_2888
  have hch := ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs.convex_measure_prop_of_bij_card_lem_2 (convex_measure_prop_of_bij_lem_6 b) m core_arithmetic_le_lem_6836
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hch
  have hN1 : PolynomialRingsNs52.MatrixLinearExpansionNs (ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs.log_card_sum_le_lem (fun i' => PolynomialRingsNs52.tensorLiouvilleDef_10 f h_step_hyp_48842 (IsZmodZmodLePred16 MvpolyPolyStruct378 i')) m)
      (PolynomialRingsNs52.tensorLiouvilleDef_10 f h_step_hyp_48842 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul ((m : ℝ≥0) - (α.2 : ℕ)) (MvpolyPolyStruct378 α))) 0 := by
    intro X hX
    rw [convex_measure_eq_lem_708, dist_comm]
    exact convex_measure_eq_of_zmod_lem_244 MvpolyPolyStruct378 _ (PolynomialRingsNs52.convex_measure_eq_lem_5558 h_step_hyp_48842 X hX)
  have hN2 : PolynomialRingsNs52.MatrixLinearExpansionNs (ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs.log_card_sum_le_lem (fun i' => ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs.IsAbsIffPred10 (w := w) 1
      fun x => IsConvexMeasureLePred98 v i' (convexMeasureDef_790 𝓔 N x)) m) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)) 0 := by
    intro X hX
    rw [dist_comm]
    exact ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs.convex_measure_prop_lem_1174 (w := w) m v (convexMeasureDef_790 𝓔 N) X hX
  have h3 := PolynomialRingsNs52.convex_measure_prop_lem_1752 (PolynomialRingsNs52.convex_measure_prop_lem_472 hch hN1) hN2
  simpa using h3

end ConvexMeasureNs170

section Main

theorem abs_le_of_log_lem : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (IsMatrixLinearNePred4 : ℝ),
      (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) →
      (κ : ℝ) * (m + 1) * (1 + Real.log IsMatrixLinearNePred4) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * IsMatrixLinearNePred4 * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) (Cone.IsPrimeZmodLtPred4 n' (𝒥.indicator 1))) (v : Node2),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) b) (convexMeasureDef_134 (κ := κ) J v) (convexMeasureDef_10 m v (convexMeasureDef_790 𝓔 N)) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  refine ⟨10, ?_⟩
  intro w sc g hE κ m N _ 𝓔 IsMatrixLinearNePred4 h_abs_hyp_42 h_card_le_hyp_188 Q _ hF _ b hb n' 𝒥 J v core_arithmetic_eq_lem_15176
  classical
  have h_step_hyp_51018 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := Real.rpow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) _
  by_cases matrixLinearDef_1304 : ∀ x α, b * convexMeasureDef_790 𝓔 N x α = 0
  · refine ⟨convex_measure_prop_of_bij_lem_6 b, fun A X _ => ?_⟩
    have coreArithmeticDef_2274 : (fun o => convexMeasureDef_326 (𝓔 := 𝓔) (N := N) b (A o) (X o)) = A := by
      funext o α
      simp [convexMeasureDef_326, matrixLinearDef_1304]
    rw [coreArithmeticDef_2274, dist_self]
    exact h_step_hyp_51018
  push_neg at matrixLinearDef_1304
  obtain ⟨x0, α0, coeff_ne_zero_of_val_lem⟩ := matrixLinearDef_1304
  have hR1 : 1 ≤ IsMatrixLinearNePred4 := by
    have h1 : convexMeasureDef_790 𝓔 N x0 α0 ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by rw [h, mul_zero])
    have h2 : (1 : ℝ) ≤ |(convexMeasureDef_790 𝓔 N x0 α0 : ℝ)| := by
      have : (1 : ℤ) ≤ |convexMeasureDef_790 𝓔 N x0 α0| := Int.one_le_abs h1
      exact_mod_cast this
    exact h2.trans (h_abs_hyp_42 x0 α0)
  have h_le_hyp_2576 : 1 ≤ κ := Nat.pos_of_ne_zero fun h => by subst h; exact α0.1.elim0
  have h_step_hyp_37910 : 0 ≤ Real.log IsMatrixLinearNePred4 := Real.log_nonneg hR1
  have h_le_hyp_8486 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : 0 ≤ (κ : ℝ) * (m + 1) := by positivity
    nlinarith
  obtain ⟨hp, h_le_hyp_10326, h_sum_hyp_8⟩ := convex_measure_prop_lem_730 (c := 10) le_rfl hE h_le_hyp_2576 h_le_hyp_8486
  have h_step_hyp_35584 : 2 / (g.β * sc.T) ^ 10 ≤ sc.τ / 4 := by
    obtain ⟨⟨_, h_mem_hyp_2884⟩, _, _, h_step_hyp_55652, _⟩ := hE.exp_eventually_lem_18
    have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
    have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ (by linarith)) h_step_hyp_55652
    have h_mem_hyp_3552 : 100 * g.β ≤ (g.β * sc.T) ^ 10 := by
      have h1 : 1 ≤ g.β * sc.T := by nlinarith
      calc 100 * g.β ≤ g.β * sc.T := by nlinarith
        _ = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ (g.β * sc.T) ^ 10 := pow_le_pow_right₀ h1 (by norm_num)
    have h_lt_hyp_2036 : 0 < g.β := by linarith
    have h_lt_hyp_184 : 0 < (g.β * sc.T) ^ 10 := by positivity
    rw [div_le_iff₀ h_lt_hyp_184]
    have h_le_hyp_8702 : 0 ≤ sc.τ := sc.core_arithmetic_lt_lem_244.le
    have h1 : g.β⁻¹ / 4 * (100 * g.β) ≤ sc.τ / 4 * (g.β * sc.T) ^ 10 :=
      mul_le_mul (by linarith) h_mem_hyp_3552 (by positivity) (by positivity)
    have h2 : g.β⁻¹ / 4 * (100 * g.β) = 25 := by field_simp; norm_num
    linarith
  have hrows := fun v core_arithmetic_eq_lem_15176 i' => exp_card_le_of_log_abs_lem hE.polynomial_rings_exists_lem_300 𝓔 hR1 h_abs_hyp_42 h_card_le_hyp_188 v core_arithmetic_eq_lem_15176 i'
  have h_step_hyp_50124 : 0 ≤ (m : ℝ) / (g.β * sc.T) ^ 10 := by positivity
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 ?_ h_sum_hyp_8
  rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl
  · exact convex_measure_prop_lem_114 (combinatorics_graph_eq_lem_26 (-1)) (matrix_linear_eq_of_bij_lem (bij_prop_lem_62 (-1))) rfl b (some (-1))
      (fun _ => Cone.IsPrimeZmodLtPred4 n' (𝒥.indicator 1)) (fun α => J α.2) (combinatorics_graph_prop_of_inj_lem_6 (-1) b) hp
      (fun A X h_log_hyp_334 α => combinatorics_graph_prop_of_abs_lem_16 h_le_hyp_10326 hF (-1) b (by norm_num) h_abs_hyp_42 hb A X h_log_hyp_334 α)
      (fun A X h_log_hyp_334 α => (combinatorics_graph_prop_of_abs_lem_22 h_le_hyp_10326 hF (-1) b (by norm_num) h_abs_hyp_42 hb A X h_log_hyp_334 α).trans h_step_hyp_35584)
      (hrows _ (Or.inl rfl))
  · exact convex_measure_prop_lem_114 (combinatorics_graph_eq_lem_26 (-2)) (matrix_linear_eq_of_bij_lem (bij_prop_lem_62 (-2))) rfl b (some (-2))
      (fun _ => Cone.IsPrimeZmodLtPred4 n' (𝒥.indicator 1)) (fun α => J α.2) (combinatorics_graph_prop_of_inj_lem_6 (-2) b) hp
      (fun A X h_log_hyp_334 α => combinatorics_graph_prop_of_abs_lem_16 h_le_hyp_10326 hF (-2) b (by norm_num) h_abs_hyp_42 hb A X h_log_hyp_334 α)
      (fun A X h_log_hyp_334 α => (combinatorics_graph_prop_of_abs_lem_22 h_le_hyp_10326 hF (-2) b (by norm_num) h_abs_hyp_42 hb A X h_log_hyp_334 α).trans h_step_hyp_35584)
      (hrows _ (Or.inr (Or.inl rfl)))
  · refine convex_measure_prop_lem_114 bijZmodDef (matrix_linear_eq_of_bij_lem bij_zmod_eq_lem_4) (Fintype.card_of_bijective bij_zmod_eq_lem_4) b none
      (fun _ => Cone.IsPrimeZmodLtPred4 n' (𝒥.indicator 1)) (fun α => J (Fin.rev α.2)) (combinatorics_graph_prop_of_inj_lem_20 b) hp
      (fun A X h_log_hyp_334 α => ?_)
      (fun A X h_log_hyp_334 α => (combinatorics_graph_prop_of_abs_lem_14 h_le_hyp_10326 hF b h_abs_hyp_42 hb A X h_log_hyp_334 α).trans (le_trans (by
        rw [div_le_div_iff_of_pos_right (by positivity)] <;> norm_num) h_step_hyp_35584))
      (hrows _ (Or.inr (Or.inr rfl)))
    refine le_trans (le_of_eq ?_) h_step_hyp_50124
    unfold card_abs_prod_le_lem
    rw [show {o | core_arithmetic_iff_lem_206 (fun o => bijZmodDef (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) b (A o) (X o)) α) o ≠
        core_arithmetic_iff_lem_206 (fun o => bijZmodDef (A o) α + ((b * IsAbsLePred none (fun l => convexMeasureDef_790 𝓔 N (X o) (α.1, l)) α.2 : ℤ) :
          ZMod (Q (Fin.rev α.2)))) o} = ∅ from
      Set.eq_empty_of_forall_notMem fun o ho => ho (by simp [core_arithmetic_iff_lem_206, bijZmodDef, convexMeasureDef_326, IsAbsLePred])]
    simp

end Main

end ArtinDedekindLSeries.CombinatoricsGraphNs150

namespace ArtinDedekindLSeries.Filter.ConvexMeasureMainNs

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem abs_le_of_log_lem_4 : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (IsMatrixLinearNePred4 : ℝ),
      (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) →
      (κ : ℝ) * (m + 1) * (1 + Real.log IsMatrixLinearNePred4) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * IsMatrixLinearNePred4 * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) (Cone.IsPrimeZmodLtPred4 n' (𝒥.indicator 1))) (v : Node2),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) b) (convexMeasureDef_134 (κ := κ) J v) (convexMeasureDef_10 m v (convexMeasureDef_790 𝓔 N)) (ConvexMeasureNs1482.tendstoDef sc 5) :=
  ArtinDedekindLSeries.CombinatoricsGraphNs150.abs_le_of_log_lem

end ArtinDedekindLSeries.Filter.ConvexMeasureMainNs
