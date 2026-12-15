module
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.ConvexMeasureNs692ZmodNePrime
public import Proofs.ConvexMeasure.ConvexMeasureNs498ZmodZmodLt
public import Proofs.ConvexMeasure.ConvexMeasureNs1502ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs406ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs406ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs406ZmodEq572

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ArtinGaloisNs2530
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full
open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

private theorem matrix_linear_le_lem_536 {T o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    116 * o + 124 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_eq_hyp_7790 : (1000 : ℝ) ^ 6 ≤ T :=
    ((by norm_num : (1000 : ℝ) ^ 6 ≤ 10 ^ 18).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  set a := T ^ (-(1 / 6 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos val_fld_2864 _
  have h2 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a ^ 2 := by
    rw [ha, ← Real.rpow_mul_natCast val_fld_2864.le]; congr 1; norm_num
  have h3 : T ^ (-(1 / 2 : ℝ)) = a ^ 3 := by
    rw [ha, ← Real.rpow_mul_natCast val_fld_2864.le]; congr 1; norm_num
  have core_arithmetic_eq_lem_23628 : 1 / T = a ^ 6 := by
    rw [ha, ← Real.rpow_mul_natCast val_fld_2864.le, show (-(1 / 6 : ℝ)) * ((6 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have h_le_hyp_2886 : a ≤ 1 / 1000 := by
    by_contra hc
    push Not at hc
    have h1 : (1 / 1000 : ℝ) ^ 6 < a ^ 6 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have h_eq_hyp_8490 : 1 / T ≤ (1 / 1000 : ℝ) ^ 6 := by
      rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) h_eq_hyp_7790
    linarith
  rw [h2]
  rw [h3] at ho
  have e1 : 124 / T = 124 * a ^ 6 := by rw [← core_arithmetic_eq_lem_23628]; ring
  rw [e1]
  have hsq : 0 ≤ a ^ 2 := by positivity
  have linear_recurrence_eq_lem_486 : a ^ 3 ≤ a ^ 2 * (1 / 1000) := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_2886 hsq; nlinarith
  have linear_recurrence_eq_lem_500 : a ^ 6 ≤ a ^ 2 * (1 / 1000) := by
    have h4 : a ^ 4 ≤ 1 / 1000 := by
      have : a ^ 4 ≤ a := by
        have h1 : a ≤ 1 := by linarith
        calc a ^ 4 = a * a ^ 3 := by ring
          _ ≤ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha0.le h1) ha0.le
          _ = a := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h4 hsq
    nlinarith
  nlinarith

theorem convex_measure_prop_of_log_card_lem_64 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {τ' : ℝ} (hτ : 0 < τ') (h_mem_hyp_4058 : τ' ≤ sc.τ)
    (h_cont_hyp_160 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_le_hyp_7830 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : ConvexMeasureNs1988 w (∀ α, ZMod (Q α))} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {δ ε : ℝ} (hle : Le IsZmodZmodEqPred20 ξ (ConvexMeasureNs1988.convexMeasureDef_800 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : σ => ConvexMeasureNs1988.coreArithmeticDef_2316 θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_step_hyp_28618 : PolynomialRingsNs52.WittSubspaceNs42 ξ sc.G sc.G o) (hyR : PolynomialRingsNs52.WittSubspaceNs42 y sc.G sc.G o)
    {h_eq_hyp_5468 yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_mem_hyp_3544 : ∀ P, Eqv (h_eq_hyp_5468 P)) (h_submodule_mem_hyp_62 : ∀ P, Eqv (yp P)) (hξ : IsLinearRecurrenceExistsPred2 sc τ' ξ h_eq_hyp_5468 ε) (hy : IsLinearRecurrenceExistsPred2 sc τ' y yp ε) :
    sc.ω.ConvexMeasureNs2124 (2 * ε + ConvexMeasureNs1482.tendstoDef sc 1) fun P => IsConvexMeasureLePred118 (δ + 4 * ε + 4 * o + ConvexMeasureNs1482.tendstoDef sc 1) (h_eq_hyp_5468 P)
      (fun E => core_arithmetic_prop_lem_1546 Finset.univ (fun α => θ • IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => E o α) ⊞₂ yp P E) := by
  classical
  have he : ConvexMeasureNs1482.tendstoDef sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  obtain ⟨Z₀, h_le_hyp_14048, -⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (Q α)) (Z := fun _ : towerBound => (0 : ℕ)) ⟨∅, by intro x y _; rfl⟩
  have h_le_hyp_1724 : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := h_step_hyp_28618 Z₀ h_le_hyp_14048
    exact dist_nonneg.trans hz
  have h_finrank_eq_hyp_24 := matrix_linear_le_lem_536 hT.1 ho
  have val_fld_5822 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hM := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω
    (ConvexMeasureNs692.zmod_ne_of_prime_lem_8 h_mem_hyp_3544 hξ) (ConvexMeasureNs692.zmod_ne_of_prime_lem_8 h_submodule_mem_hyp_62 hy))
    (ConvexMeasureNs406.combinatorics_graph_prop_of_log_exp_lem hT h_cont_hyp_160 hlq θ hθ ho h_step_hyp_28618 hyR)
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω hM ?_ ?_
  · rw [he]
    have : (0 : ℝ) ≤ 124 / sc.T := by positivity
    have h2 : (2 : ℝ) / sc.T ≤ 124 / sc.T := by gcongr; norm_num
    linarith
  rintro P h_step_hyp_36616 ⟨⟨g1, g2⟩, rr⟩
  set m : ℕ := (P : ℕ) ^ sc.n with h_step_hyp_22828
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P h_step_hyp_36616).2
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hm : (m : ℝ) ≤ sc.Y ^ sc.n := by
    rw [h_step_hyp_22828]; push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_49020 _
  have h_ideal_eq_hyp_18 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.tot_deg_le_lem_36]
  have hτ1 : τ' ≤ 1 := h_mem_hyp_4058.trans (sc.prop_fld_2020.trans (pow_le_one₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le (by linarith)) h_ideal_eq_hyp_18))
  have h_step_hyp_23164 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h_ne_zero_hyp_604 : ∀ α, (0 : ℝ) < Q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h_le_hyp_12102 : ∀ α, (q α : ℝ) ≤ Q α := fun α => (hQ α).trans (by nlinarith [h_ne_zero_hyp_604 α])
  have matrix_linear_iff_lem_194 : ∀ α, (m : ℝ) / q α ≤ τ' / 10 := fun α => by
    rw [div_le_iff₀ (h_step_hyp_23164 α)]; nlinarith [hq α]
  have h_le_hyp_11174 : ∀ α, (m : ℝ) / Q α ≤ τ' / 10 := fun α =>
    (div_le_div_of_nonneg_left hm0 (h_step_hyp_23164 α) (h_le_hyp_12102 α)).trans (matrix_linear_iff_lem_194 α)
  have hwr : ∀ α, (q α : ℝ) / (2 * Q α) ≤ τ' / 2 := fun α => by
    rw [div_le_iff₀ (by linarith [h_ne_zero_hyp_604 α])]; nlinarith [hQ α]
  have h_le_hyp_4954 : ∀ α, m ≤ q α := fun α => by
    have h1 : (m : ℝ) ≤ q α := by
      have := matrix_linear_iff_lem_194 α
      rw [div_le_iff₀ (h_step_hyp_23164 α)] at this
      nlinarith [h_step_hyp_23164 α]
    exact_mod_cast h1
  have h_le_hyp_3890 : ∀ α, q α ≤ Q α := fun α => by exact_mod_cast h_le_hyp_12102 α
  have : NeZero m := ⟨by rw [h_step_hyp_22828]; exact pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨A, X, IsPolynomialRingsLePred180, IsArtinGaloisExistsPred496, T, h_log_hyp_334, hE, h_step_hyp_8266, h_step_hyp_42726, h_log_sum_mem_hyp_16, h_le_hyp_7238, h_step_hyp_25448, h_finite_hyp_74, h_step_hyp_31708⟩ :=
    ConvexMeasureNs406.zmod_exists_lem_56 (Q := Q) m h_le_hyp_4954 h_le_hyp_3890
  have hA : MatrixLinearNs1134 A := convex_measure_eq_lem_6298 h_log_hyp_334
  have hX : MatrixLinearNs1134 X := convex_measure_eq_lem_7358 h_log_hyp_334
  have hA' : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (A o) (X o) := (ConvexMeasureNs498.zmod_ne_lem_54 1 h_log_hyp_334).1
  have hKP : ∃ a : PrimeZmodPrimeStruct P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeZmodPrimeStruct P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  refine ConvexMeasureNs1502.convex_measure_prop_lem_944 (h_mem_hyp_3544 P) (ConvexMeasureNs406.zmod_eq_lem_572 θ (h_submodule_mem_hyp_62 P)) hE ?_
  rw [ConvexMeasureNs406.convex_measure_eq_of_zmod_lem_96 hKP (w.core P) hE h_le_hyp_7238 h_step_hyp_25448 (h_mem_hyp_3544 P) (h_submodule_mem_hyp_62 P) θ]
  have d1 := g1 _ hA' _ (ConvexMeasureNs1502.convex_measure_eq_lem_792 hE) fun α => (h_log_sum_mem_hyp_16 α).trans (by linarith [h_le_hyp_11174 α, matrix_linear_iff_lem_194 α, hwr α])
  have d2 := g1 A hA IsPolynomialRingsLePred180 (convex_measure_eq_lem_6298 hE) fun α => (h_step_hyp_8266 α).trans (by linarith [h_le_hyp_11174 α, matrix_linear_iff_lem_194 α])
  have d3 := g2 X hX IsArtinGaloisExistsPred496 (convex_measure_eq_lem_7358 hE) fun α => (h_step_hyp_42726 α).trans (by linarith [matrix_linear_iff_lem_194 α])
  have supp_coeff_eq_lem_16 := (ConvexMeasureNs406.convex_measure_prop_of_zmod_lem_212 (w.A.res P) hKP hX h_step_hyp_25448 h_finite_hyp_74 h_step_hyp_31708 h_le_hyp_4954 θ).trans
    (ConvexMeasureNs406.log_sum_le_of_card_lem_2 hT h_cont_hyp_160 hlq (fun α => (matrix_linear_iff_lem_194 α).trans (by linarith)) θ hθ)
  obtain ⟨r1, r2⟩ := rr A X h_log_hyp_334
  have polynomial_rings_eq_lem_1442 := hle.2 A X h_log_hyp_334
  have matrix_linear_le_lem_2088 : dist (w.A.primeDef_126 P (ξ.Y (fun o => IsZmodZmodEqPred20 (A o) (X o)) ⊞₂
      (ConvexMeasureNs1988.convexMeasureDef_800 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : σ => ConvexMeasureNs1988.coreArithmeticDef_2316 θ) y).Y X))
      (w.A.primeDef_126 P (ξ.Y A ⊞₂ (ConvexMeasureNs1988.convexMeasureDef_800 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : σ => ConvexMeasureNs1988.coreArithmeticDef_2316 θ) y).Y X)) ≤ δ :=
    (w.core_arithmetic_le_of_prime_lem_46 P _ _).trans (by rw [dist_comm]; exact polynomial_rings_eq_lem_1442)
  set MatrixLinearNs898 := coreArithmeticDef_1216 (w.A.res P) (fun α => mvpoly_poly_eq_lem_28 (fun o => IsArtinGaloisExistsPred496 o α) (fun o => T o α)) (fun _ => θ)
  set matrixDef_346 := coreArithmeticDef_1216 (w.A.res P) (fun α o => X o α) (fun _ => θ)
  set a' := w.A.primeDef_126 P (ξ.Y fun o => IsZmodZmodEqPred20 (A o) (X o))
  set a := w.A.primeDef_126 P (ξ.Y A)
  set b := w.A.primeDef_126 P (y.Y X)
  set i' := (w.core P).convexMeasureDef_4 (h_eq_hyp_5468 P fun o => IsPolynomialRingsLePred180 o + IsArtinGaloisExistsPred496 o)
  set i := (w.core P).convexMeasureDef_4 (h_eq_hyp_5468 P IsPolynomialRingsLePred180)
  set j := (w.core P).convexMeasureDef_4 (yp P IsArtinGaloisExistsPred496)
  have u1 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 i' (MatrixLinearNs898 ⊞₂ j) a' (matrixDef_346 ⊞₂ b)
  have core_arithmetic_eq_lem_20322 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 a (matrixDef_346 ⊞₂ b) i (MatrixLinearNs898 ⊞₂ j)
  have wittMvpolyPolyDef_84 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 MatrixLinearNs898 j matrixDef_346 b
  have u4 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 matrixDef_346 b MatrixLinearNs898 j
  have c1 : dist i' a' = dist a' i' := dist_comm _ _
  have matrix_linear_eq_lem_12938 : dist j b = dist b j := dist_comm _ _
  have combinatoricsGraphDef_290 : dist matrixDef_346 MatrixLinearNs898 = dist MatrixLinearNs898 matrixDef_346 := dist_comm _ _
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (2 : ℝ) / sc.T ≤ 124 / sc.T := by gcongr; norm_num
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := by linarith
  set R' := w.A.primeDef_126 P (ξ.Y (fun o => IsZmodZmodEqPred20 (A o) (X o)) ⊞₂
      (ConvexMeasureNs1988.convexMeasureDef_800 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : σ => ConvexMeasureNs1988.coreArithmeticDef_2316 θ) y).Y X) with hR'
  set R := w.A.primeDef_126 P (ξ.Y A ⊞₂ (ConvexMeasureNs1988.convexMeasureDef_800 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : σ => ConvexMeasureNs1988.coreArithmeticDef_2316 θ) y).Y X) with hR
  have s1 : dist (i' ⊞₂ (MatrixLinearNs898 ⊞₂ j)) (a' ⊞₂ (matrixDef_346 ⊞₂ b)) ≤ ε + (1 / sc.T + ε) := by
    linarith [dist_comm MatrixLinearNs898 matrixDef_346]
  have s2 : dist (a' ⊞₂ (matrixDef_346 ⊞₂ b)) R' ≤ 60 * o + 61 / sc.T := by rw [dist_comm]; exact r2
  have witt_subspace_eq_lem_2272 : dist R R' ≤ δ := by rw [dist_comm]; exact matrix_linear_le_lem_2088
  have witt_subspace_eq_lem_3180 : dist R (a ⊞₂ (matrixDef_346 ⊞₂ b)) ≤ 60 * o + 61 / sc.T := r1
  have witt_subspace_le_lem_560 : dist (a ⊞₂ (matrixDef_346 ⊞₂ b)) (i ⊞₂ (MatrixLinearNs898 ⊞₂ j)) ≤ ε + (1 / sc.T + ε) := by
    linarith [dist_comm a i, dist_comm b j]
  rw [he]
  show dist (i' ⊞₂ (MatrixLinearNs898 ⊞₂ j)) (i ⊞₂ (MatrixLinearNs898 ⊞₂ j)) ≤ _
  have linear_recurrence_eq_lem_486 := dist_triangle (i' ⊞₂ (MatrixLinearNs898 ⊞₂ j)) (a' ⊞₂ (matrixDef_346 ⊞₂ b)) (i ⊞₂ (MatrixLinearNs898 ⊞₂ j))
  have linear_recurrence_eq_lem_500 := dist_triangle (a' ⊞₂ (matrixDef_346 ⊞₂ b)) R' (i ⊞₂ (MatrixLinearNs898 ⊞₂ j))
  have linear_recurrence_eq_lem_320 := dist_triangle R' R (i ⊞₂ (MatrixLinearNs898 ⊞₂ j))
  have linear_recurrence_eq_lem_844 := dist_triangle R (a ⊞₂ (matrixDef_346 ⊞₂ b)) (i ⊞₂ (MatrixLinearNs898 ⊞₂ j))
  have linear_recurrence_eq_lem_372 : dist R' R ≤ δ := by rw [dist_comm]; exact witt_subspace_eq_lem_2272
  have core_arithmetic_le_of_matrix_zmod_lem : dist (i' ⊞₂ (MatrixLinearNs898 ⊞₂ j)) (i ⊞₂ (MatrixLinearNs898 ⊞₂ j)) ≤
      δ + 4 * ε + (120 * o + 124 / sc.T) := by
    have : (120 : ℝ) * o + 124 / sc.T = (60 * o + 61 / sc.T) + (60 * o + 61 / sc.T) + 2 / sc.T := by ring
    have h_ideal_le_hyp_20 : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith
  linarith

end ArtinDedekindLSeries.Full.ArtinGaloisNs2530
