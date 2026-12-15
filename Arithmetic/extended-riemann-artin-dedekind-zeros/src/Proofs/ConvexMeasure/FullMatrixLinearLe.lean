module
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.ConvexMeasureNs692ZmodNePrime
public import Proofs.ConvexMeasure.ConvexMeasureNs498ZmodZmodLt
public import Proofs.ConvexMeasure.ConvexMeasureNs686ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1502ConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinGaloisNs2530MatrixLinearLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

namespace ConvexMeasureNs1056

theorem matrix_linear_le_lem_536 {T o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    4 * o + 2 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_eq_hyp_7790 : (8 : ℝ) ^ 6 ≤ T :=
    ((by norm_num : (8 : ℝ) ^ 6 ≤ 10 ^ 6).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  set a := T ^ (-(1 / 6 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos val_fld_2864 _
  have h2 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a ^ 2 := by
    rw [ha, ← Real.rpow_mul_natCast val_fld_2864.le]; congr 1; norm_num
  have h3 : T ^ (-(1 / 2 : ℝ)) = a ^ 3 := by
    rw [ha, ← Real.rpow_mul_natCast val_fld_2864.le]; congr 1; norm_num
  have core_arithmetic_eq_lem_23628 : 1 / T = a ^ 6 := by
    rw [ha, ← Real.rpow_mul_natCast val_fld_2864.le, show (-(1 / 6 : ℝ)) * ((6 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have h_le_hyp_2886 : a ≤ 1 / 8 := by
    by_contra hc
    push_neg at hc
    have h1 : (1 / 8 : ℝ) ^ 6 < a ^ 6 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have h_eq_hyp_8490 : 1 / T ≤ (1 / 8 : ℝ) ^ 6 := by
      rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) h_eq_hyp_7790
    linarith
  rw [h2]
  rw [h3] at ho
  have hsq : 0 ≤ a ^ 2 := by positivity
  have hb : a ^ 3 ≤ 1 := pow_le_one₀ ha0.le (by linarith)
  have linear_recurrence_eq_lem_486 : a ^ 2 * a ≤ a ^ 2 * (1 / 8) := mul_le_mul_of_nonneg_left h_le_hyp_2886 hsq
  have linear_recurrence_eq_lem_500 : a ^ 2 * (a * a ^ 3) ≤ a ^ 2 * (1 / 8 * 1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul h_le_hyp_2886 hb (by positivity) (by norm_num)) hsq
  have matrix_linear_eq_lem_9940 : a ^ 3 = a ^ 2 * a := by ring
  have core_arithmetic_eq_lem_18972 : a ^ 6 = a ^ 2 * (a * a ^ 3) := by ring
  have : 2 / T = 2 * a ^ 6 := by rw [← core_arithmetic_eq_lem_23628]; ring
  nlinarith

end ConvexMeasureNs1056

theorem convex_measure_eq_lem_6786 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {τ' : ℝ} (hτ : 0 < τ') (h_mem_hyp_4058 : τ' ≤ sc.τ)
    (h_cont_hyp_160 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_le_hyp_7830 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : ConvexMeasureNs1988 w (∀ α, ZMod (Q α))} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {δ ε : ℝ} (hle : Le IsZmodZmodEqPred20 ξ y δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_step_hyp_28618 : PolynomialRingsNs52.WittSubspaceNs42 ξ sc.G sc.G o) (hyR : PolynomialRingsNs52.WittSubspaceNs42 y sc.G sc.G o)
    {h_eq_hyp_5468 yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_mem_hyp_3544 : ∀ P, Eqv (h_eq_hyp_5468 P)) (h_submodule_mem_hyp_62 : ∀ P, Eqv (yp P)) (hξ : IsLinearRecurrenceExistsPred2 sc τ' ξ h_eq_hyp_5468 ε) (hy : IsLinearRecurrenceExistsPred2 sc τ' y yp ε) :
    sc.ω.ConvexMeasureNs2124 (2 * ε + ConvexMeasureNs1482.tendstoDef sc 1) fun P => IsConvexMeasureLePred118 (δ + 4 * ε + 4 * o + ConvexMeasureNs1482.tendstoDef sc 1) (h_eq_hyp_5468 P) (yp P) := by
  classical
  have he : ConvexMeasureNs1482.tendstoDef sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  obtain ⟨Z, IsConvexMeasureExistsPred82, -⟩ := sum_eq_zero_of_submodule_card_lem ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) (Z := fun _ : towerBound => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A : towerBound → ∀ α, ZMod (Q α) := fun o => (Z o).1 with combinatoricsGraphDef_90
  set X : towerBound → ∀ α, ZMod (q α) := fun o => (Z o).2 with h_mem_hyp_2866
  have h_log_hyp_334 : MatrixLinearNs1134 fun o => (A o, X o) := IsConvexMeasureExistsPred82
  have hA : MatrixLinearNs1134 A := convex_measure_eq_lem_6298 h_log_hyp_334
  have hX : MatrixLinearNs1134 X := convex_measure_eq_lem_7358 h_log_hyp_334
  have hA' : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (A o) (X o) := (ConvexMeasureNs498.zmod_ne_lem_54 1 h_log_hyp_334).1
  have polynomial_rings_eq_lem_1442 := hle.2 A X h_log_hyp_334
  have h_le_hyp_1724 : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := h_step_hyp_28618 A hA
    exact dist_nonneg.trans hz
  have h_finrank_eq_hyp_24 := ConvexMeasureNs1056.matrix_linear_le_lem_536 hT.1 ho
  have hM := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω
    (ConvexMeasureNs692.zmod_ne_of_prime_lem_8 h_mem_hyp_3544 hξ) (ConvexMeasureNs692.zmod_ne_of_prime_lem_8 h_submodule_mem_hyp_62 hy)) (ConvexMeasureNs686.convex_measure_le_lem_2908 (h_step_hyp_28618 A hA) (hyR X hX)))
    (ConvexMeasureNs686.convex_measure_le_lem_2908 (h_step_hyp_28618 _ hA') (hyR X hX))
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω hM ?_ ?_
  · rw [he]
    have h2 : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith
  rintro P h_step_hyp_36616 ⟨⟨⟨g1, g2⟩, r1⟩, r2⟩
  obtain ⟨-, IsPolynomialRingsLePred180, IsArtinGaloisExistsPred496, h_step_hyp_336, h_step_hyp_8266, h_step_hyp_42726, h_log_sum_mem_hyp_16⟩ := ConvexMeasureNs498.zmod_ne_lem_54 ((P : ℕ) ^ sc.n) h_log_hyp_334
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P h_step_hyp_36616).2
  have hm0 : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_49020 _
  have val_fld_5822 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_ideal_eq_hyp_18 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.tot_deg_le_lem_36]
  have hτ1 : τ' ≤ 1 := h_mem_hyp_4058.trans (sc.prop_fld_2020.trans (pow_le_one₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le (by linarith)) h_ideal_eq_hyp_18))
  have h_step_hyp_23164 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h_ne_zero_hyp_604 : ∀ α, (0 : ℝ) < Q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have h_le_hyp_12102 : ∀ α, (q α : ℝ) ≤ Q α := fun α => (hQ α).trans (by nlinarith [h_ne_zero_hyp_604 α])
  have matrix_linear_iff_lem_194 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ τ' / 10 := fun α => by
    rw [div_le_iff₀ (h_step_hyp_23164 α)]; nlinarith [hq α]
  have h_le_hyp_11174 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q α ≤ τ' / 10 := fun α =>
    (div_le_div_of_nonneg_left hm0 (h_step_hyp_23164 α) (h_le_hyp_12102 α)).trans (matrix_linear_iff_lem_194 α)
  have hwr : ∀ α, (q α : ℝ) / (2 * Q α) ≤ τ' / 2 := fun α => by
    rw [div_le_iff₀ (by linarith [h_ne_zero_hyp_604 α])]; nlinarith [hQ α]
  refine ConvexMeasureNs1502.convex_measure_prop_lem_944 (h_mem_hyp_3544 P) (h_submodule_mem_hyp_62 P) h_step_hyp_336 ?_
  have d1 := g1 _ hA' _ (ConvexMeasureNs1502.convex_measure_eq_lem_792 h_step_hyp_336) fun α => (h_log_sum_mem_hyp_16 α).trans (by linarith [h_le_hyp_11174 α, matrix_linear_iff_lem_194 α, hwr α])
  have d2 := g1 A hA IsPolynomialRingsLePred180 (convex_measure_eq_lem_6298 h_step_hyp_336) fun α => (h_step_hyp_8266 α).trans (by linarith [h_le_hyp_11174 α, matrix_linear_iff_lem_194 α])
  have d3 := g2 X hX IsArtinGaloisExistsPred496 (convex_measure_eq_lem_7358 h_step_hyp_336) fun α => (h_step_hyp_42726 α).trans (by linarith [matrix_linear_iff_lem_194 α])
  have matrix_linear_le_lem_2088 : dist (w.A.primeDef_126 P (ξ.Y (fun o => IsZmodZmodEqPred20 (A o) (X o)) ⊞₂ y.Y X)) (w.A.primeDef_126 P (ξ.Y A ⊞₂ y.Y X)) ≤ δ :=
    (w.core_arithmetic_le_of_prime_lem_46 P _ _).trans (by rw [dist_comm]; exact polynomial_rings_eq_lem_1442)
  rw [← (w.core P).convex_measure_eq_lem_1636.dist_eq, Core.convex_measure_eq_lem_510, Core.convex_measure_eq_lem_510]
  set a' := w.A.primeDef_126 P (ξ.Y fun o => IsZmodZmodEqPred20 (A o) (X o))
  set a := w.A.primeDef_126 P (ξ.Y A)
  set b := w.A.primeDef_126 P (y.Y X)
  set i' := (w.core P).convexMeasureDef_4 (h_eq_hyp_5468 P fun o => IsPolynomialRingsLePred180 o + IsArtinGaloisExistsPred496 o)
  set i := (w.core P).convexMeasureDef_4 (h_eq_hyp_5468 P IsPolynomialRingsLePred180)
  set j := (w.core P).convexMeasureDef_4 (yp P IsArtinGaloisExistsPred496)
  have u1 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 i' j a' b
  have core_arithmetic_eq_lem_20322 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 a b i j
  have c1 : dist i' a' = dist a' i' := dist_comm _ _
  have matrix_linear_eq_lem_12938 : dist j b = dist b j := dist_comm _ _
  have combinatoricsGraphDef_634 : dist (a' ⊞₂ b) (w.A.primeDef_126 P (ξ.Y (fun o => IsZmodZmodEqPred20 (A o) (X o)) ⊞₂ y.Y X)) =
      dist (w.A.primeDef_126 P (ξ.Y (fun o => IsZmodZmodEqPred20 (A o) (X o)) ⊞₂ y.Y X)) (a' ⊞₂ b) := dist_comm _ _
  have h_step_hyp_50432 : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
  linarith [dist_triangle (i' ⊞₂ j) (a' ⊞₂ b) (i ⊞₂ j),
    dist_triangle (a' ⊞₂ b) (w.A.primeDef_126 P (ξ.Y (fun o => IsZmodZmodEqPred20 (A o) (X o)) ⊞₂ y.Y X)) (i ⊞₂ j),
    dist_triangle (w.A.primeDef_126 P (ξ.Y (fun o => IsZmodZmodEqPred20 (A o) (X o)) ⊞₂ y.Y X))
      (w.A.primeDef_126 P (ξ.Y A ⊞₂ y.Y X)) (i ⊞₂ j),
    dist_triangle (w.A.primeDef_126 P (ξ.Y A ⊞₂ y.Y X)) (a ⊞₂ b) (i ⊞₂ j)]

theorem convex_measure_prop_of_log_card_lem_74 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {τ' : ℝ} (hτ : 0 < τ') (h_mem_hyp_4058 : τ' ≤ sc.τ)
    (h_cont_hyp_160 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_le_hyp_7830 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : ConvexMeasureNs1988 w (∀ α, ZMod (Q α))} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {δ ε : ℝ} (hle : Le IsZmodZmodEqPred20 ξ (ConvexMeasureNs1988.convexMeasureDef_800 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : σ => ConvexMeasureNs1988.coreArithmeticDef_2316 θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_step_hyp_28618 : PolynomialRingsNs52.WittSubspaceNs42 ξ sc.G sc.G o) (hyR : PolynomialRingsNs52.WittSubspaceNs42 y sc.G sc.G o)
    {h_eq_hyp_5468 yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_mem_hyp_3544 : ∀ P, Eqv (h_eq_hyp_5468 P)) (h_submodule_mem_hyp_62 : ∀ P, Eqv (yp P)) (hξ : IsLinearRecurrenceExistsPred2 sc τ' ξ h_eq_hyp_5468 ε) (hy : IsLinearRecurrenceExistsPred2 sc τ' y yp ε) :
    sc.ω.ConvexMeasureNs2124 (2 * ε + ConvexMeasureNs1482.tendstoDef sc 1) fun P => IsConvexMeasureLePred118 (δ + 4 * ε + 4 * o + ConvexMeasureNs1482.tendstoDef sc 1) (h_eq_hyp_5468 P)
      (fun E => core_arithmetic_prop_lem_1546 Finset.univ (fun α => θ • IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => E o α) ⊞₂ yp P E) :=
  ArtinGaloisNs2530.convex_measure_prop_of_log_card_lem_64 hT hτ h_mem_hyp_4058 h_cont_hyp_160 hq hlq hQ h_le_hyp_7830 θ hθ hle ho h_step_hyp_28618 hyR h_mem_hyp_3544 h_submodule_mem_hyp_62 hξ hy

end ArtinDedekindLSeries.Full
