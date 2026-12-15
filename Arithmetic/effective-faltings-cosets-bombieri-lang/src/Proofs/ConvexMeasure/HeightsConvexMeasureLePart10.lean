module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart5

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

theorem convex_measure_le_lem_1764 {D δ c l L : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hL : L ≤ c * l)
    (h : D ^ 2 ≤ 12 * δ * √(9 / 2 * (l ^ 2 * L)) + 9 * δ ^ 2) :
    D ≤ √(12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l := by
  have s : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [← Real.sqrt_sq (sq_nonneg l), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg l)]
    refine Real.sqrt_le_sqrt ?_
    calc 9 / 2 * (l ^ 2 * L) ≤ 9 / 2 * (l ^ 2 * (c * l)) := by gcongr
      _ = _ := by field_simp
  calc D ≤ √((12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2) := by
        refine Real.le_sqrt_of_sq_le (h.trans ?_)
        have : 9 * (δ / l) ^ 2 * l ^ 2 = 9 * δ ^ 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left s hδ]
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R) (q l₁ l₂ : ℕ → ℕ)
def TensorLiouvilleNs16 (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
abbrev IsLogEventuallyPred2 (v : Fin 3) (i : ℕ) : S.A.M.F := scheme_eq_lem_284 S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.rho i) v
variable {S q l₁ l₂} {c : ℝ}

theorem TensorLiouvilleNs16.convexMeasureDef_696 (h : S.TensorLiouvilleNs16 q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.coeff_abs_eq_zero_lem i ^ 3 := by
  filter_upwards [h.2, S.tendsto_log_eventually_lem_10] with i ⟨_, _, _, hq⟩ ⟨_, hl⟩
  have := h.1
  rw [NNReal.coe_natCast]
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ S.lam i ^ 2 * (c * S.lam i) := by gcongr
    _ = c * S.lam i ^ 3 := by ring
    _ ≤ _ := by gcongr

theorem TensorLiouvilleNs16.delta (h : S.TensorLiouvilleNs16 q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.rho i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.rho i ≤ 2 + 2 * c := by
  filter_upwards [h.convexMeasureDef_696, R.convex_measure_eventually_lem_126] with i hc ⟨r₁, r₂, _⟩
  have := mul_le_mul_of_nonneg_left r₂ h.1
  refine ⟨r₁, add_le_add le_rfl ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast r₁)]
  linarith

theorem TensorLiouvilleNs16.convex_measure_eventually_lem_14 (h : S.TensorLiouvilleNs16 q l₁ l₂ c) (v : Fin 3) : S.ConvexMeasureNs408 1 (S.IsLogEventuallyPred2 q l₁ l₂ v) ∧ ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 S.A.F (convexMeasureDef_668 (q i) (l₁ i) (l₂ i))) Unit ((S.IsLogEventuallyPred2 q l₁ l₂ v i).step a) := by
  refine (eventually_and.1 ?_ :)
  filter_upwards [h.2, h.convexMeasureDef_696, S.tendsto_eq_lem_42.eventually_gt_atTop 0, R.convex_measure_eventually_lem_104 c, R.convex_measure_eventually_lem_104 (2 * S.c₀), R.convex_measure_eventually_lem_104 1] with
    i ⟨matrix_linear_ne_zero_lem_334, _, hl, _⟩ hc convexMeasureDef_642 prod_eq_of_matrix_sum_lem h_step_hyp_60830 t1
  obtain ⟨f, hD, w⟩ := core_arithmetic_le_lem_4636 (ρ := R.rho i) (l := S.lam i) S.hA (by exact_mod_cast convexMeasureDef_642.ne')
    (convex_measure_eq_lem_594 (q := q i) (l₁ := l₁ i) (l₂ := l₂ i) v)
  rw [← convex_measure_lt_lem_390] at f hD w
  refine ⟨⟨f, by rw [one_mul]; exact convex_measure_iff_lem_66 _ _, hD.trans ?_⟩, w⟩
  have norm_sum_eq_lem_28 : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (IsMatrixLinearLePred S.A.toConvexMeasureNs210 (S.lam i) (q i) (l₁ i) (l₂ i) v) ≤ R.coeff_abs_eq_zero_lem i ^ 2 := by
    refine (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).1 ?_
    rw [((log_eq_lem_192 _ _ (by omega) hl).2 v).1, ← pow_mul]
    exact hc.trans (convex_measure_le_lem_2408 prod_eq_of_matrix_sum_lem t1 (by norm_num))
  have c0 := S.hA.nonneg
  calc _ ≤ S.c₀ * (R.coeff_abs_eq_zero_lem i ^ 2 + R.coeff_abs_eq_zero_lem i ^ 2) := by gcongr; exact one_le_pow₀ t1
    _ = 2 * S.c₀ * R.coeff_abs_eq_zero_lem i ^ 2 := by ring
    _ ≤ _ := convex_measure_le_lem_2408 h_step_hyp_60830 t1 (by norm_num)

theorem TensorLiouvilleNs16.convex_measure_eq_lem_3846 (h : S.TensorLiouvilleNs16 q l₁ l₂ c) : (fun i => dist (primeDef_176 S.A (S.IsLogEventuallyPred2 q l₁ l₂ · i))
    (convexMeasureDef_374 S.A.toConvexMeasureNs210 (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have lim : Tendsto (fun i => √(12 * (2 + 2 * c) * √(9 / 2 * (c / S.lam i)) + 9 * ((2 + 2 * c) / S.lam i) ^ 2))
      (R.U : Filter ℕ) (𝓝 0) := by
    have h₁ := S.tendsto_eq_lem_42.const_div_atTop c
    have h₂ := S.tendsto_eq_lem_42.const_div_atTop (2 + 2 * c)
    simpa using ((((h₁.const_mul (9 / 2)).sqrt.const_mul (12 * (2 + 2 * c))).add ((h₂.pow 2).const_mul 9)).sqrt)
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [h.2, h.delta, S.tendsto_eq_lem_42.eventually_gt_atTop 0, lim.eventually_le_const hε] with
    i ⟨matrix_linear_ne_zero_lem_334, odd, hl, hq⟩ ⟨r, hδ⟩ convexMeasureDef_642 small
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  exact (convex_measure_le_lem_1764 convexMeasureDef_642 (by linarith [h.1]) hq (log_le_lem_218 S.hA matrix_linear_ne_zero_lem_334 odd hl r hδ)).trans (by gcongr)

theorem TensorLiouvilleNs16.primeCardDef (h : S.TensorLiouvilleNs16 q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.ConvexMeasureNs1540 (y v)) {I : ℕ → Finset CombinatoricsGraphNs16}
    (hI : ∀ i, Disjoint (I i) (convexMeasureDef_668 (q i) (l₁ i) (l₂ i)))
    (wittSubspaceDef_1018 : ∀ i v a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 → S.WittSubspaceNs26}
    (hw : ∀ v, S.MatrixLinearExpansionNs (fun p => S.A.primeDef_126 p.2 (y v p.1)) (w v)) :
    S.MatrixLinearExpansionNs (fun p => primeDef_274 S.A p.2 fun v => w v p ⊞₂ IsMatrixLinearLePred (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
      fun p => primeDef_274 S.A p.2 (w · p) ⊞₂ convexMeasureDef_374 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) := by
  have my := fun v => convex_measure_eq_lem_4348 (hy v)
  have supp_coeff_eq_lem_2 := fun v => (h.convex_measure_eventually_lem_14 v).1
  have add : ∀ᶠ i in (R.U : Filter ℕ), primeDef_176 S.A (fun v => y v i ⊞₂ S.IsLogEventuallyPred2 q l₁ l₂ v i) =
      primeDef_176 S.A (y · i) ⊞₂ primeDef_176 S.A (S.IsLogEventuallyPred2 q l₁ l₂ · i) := by
    filter_upwards [eventually_all.2 my, eventually_all.2 supp_coeff_eq_lem_2, eventually_all.2 fun v => (h.convex_measure_eventually_lem_14 v).2] with i my supp_coeff_eq_lem_2 wf
    exact convex_measure_eq_of_disjoint_lem_12 (fun v => (my v).2.1) (fun v => (supp_coeff_eq_lem_2 v).2.1) (hI i) (wittSubspaceDef_1018 i) wf
  have h₁ := eventually_all.2 fun v => convex_measure_eventually_lem_146 (my v).tendsto_norm_exists_lem (supp_coeff_eq_lem_2 v).tendsto_norm_exists_lem
  have h₂ := (convex_measure_eventually_lem_36 le_rfl fun v => (my v).box (supp_coeff_eq_lem_2 v)).2
  obtain ⟨ty, h₄⟩ := convex_measure_eventually_lem_36 one_le_two my
  have matrix_linear_eq_zero_of_norm_lem_2 := (convex_measure_eventually_lem_36 one_le_two supp_coeff_eq_lem_2).1
  simp only [one_mul] at ty matrix_linear_eq_zero_of_norm_lem_2
  have h₃ := convex_measure_eventually_lem_146 ty matrix_linear_eq_zero_of_norm_lem_2
  have small : (fun p : ℕ × Nat.Primes => 2 * ∑ v, dist (S.A.primeDef_126 p.2 (y v p.1)) (w v p) + (6 + 3 * (2 + 2 * c) +
      dist (primeDef_176 S.A (S.IsLogEventuallyPred2 q l₁ l₂ · p.1)) (convexMeasureDef_374 S.A.toConvexMeasureNs210 (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))))
      =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ) :=
    ((IsLittleO.fun_sum fun v _ => hw v).const_mul_left 2).add
      ((S.convex_measure_eventually_lem_24 _).add (h.convex_measure_eq_lem_3846.comp_tendsto R.tendsto_eventually_lem_6))
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) small
  filter_upwards [h₁, h₂, h₃, h₄, R.tendsto_eventually_lem_6.eventually (add.and (h.2.and h.delta))] with
    p h₁ h₂ h₃ h₄ ⟨add, ⟨matrix_linear_ne_zero_lem_334, _, hl, _⟩, r, hδ⟩
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, ← convex_measure_eq_of_prime_lem_56]
  simp only [← convex_measure_eq_of_prime_lem_48]
  exact (convex_measure_prop_of_prime_lem_30 p.2 add (fun v => (log_le_lem_204 (by omega) hl r v).trans hδ) h₁ h₂ h₃ h₄).trans (le_abs_self _)
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
