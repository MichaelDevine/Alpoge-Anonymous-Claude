module
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1540
import Proofs.ConvexMeasure.HeightsCoreArithmeticNePart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs638InjZmodEqPart2
import Proofs.ConvexMeasure.TensorLiouvilleNs26ConvexMeasurePrime

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticWindowsNs
open Heights CoreArithmeticNs3666

theorem sum_mem_lem_2074 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : Heights.mass_2 n κ a = Heights.mass_2 n 1 a * κ := by
  simp [Heights.mass_2, Finset.sum_mul]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem core_arithmetic_eq_lem_22922 {ζ : SchemesCurvesNs758 W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : ZmodZmodStruct ζ κ κ₁ l) {E : σ → towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    norm_integral_eq_of_measurable_lem (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 σ n 1 x y * a y) * κ := by
  rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, h.gram E a a hE, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [matrixMatrixDef_4]
  split_ifs <;> ring

theorem combinatorics_graph_eq_of_zmod_lem_62 {ζ ζ' : SchemesCurvesNs758 W n} {κ κ' e δ r : ℝ} {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (sum_ne_zero_of_abs_lem : ∀ E : σ → towerBound → ZMod (p ^ n), (MatrixLinearNs1134 fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → towerBound → ZMod (p ^ n), (MatrixLinearNs1134 fun ω α => E α ω) → norm_integral_eq_of_measurable_lem (ζ E a) ≤ r)
    (h : IsPolynomialRingsEqPred228 ζ κ α γ a k e) :
    IsPolynomialRingsEqPred228 ζ' κ' α γ a k (e + (Heights.mass_2 n 1 (fun j => a (α, j)) - Heights.mass_2 n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have key := h E N β χ s hE hN hβ hs
  beta_reduce at key ⊢
  have h_step_hyp_61088 : ∀ v, MatrixLinearNs1134 fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using CombinatoricsGraphNs638.core_arithmetic_eq_lem_11714 hE coeff_ne_zero_of_val_lem isUnit_one (N v)
  have h_step_hyp_53932 := CombinatoricsGraphNs638.core_arithmetic_eq_lem_11714 hE coeff_ne_zero_of_val_lem hβ χ
  have hinj : Function.Injective fun v => zmodZmodDef_250 (zmodZmodDef_120 (N v)) := fun v w hvw => hN (by
    simpa [zmodZmodDef_250, (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective.eq_iff] using hvw)
  set z := fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a
  set z' := fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a
  set y := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set y' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have hδ : 0 ≤ δ := dist_nonneg.trans (sum_ne_zero_of_abs_lem E hE)
  have abs_le_lem_2132 : ∀ {x x' : W.M.F}, dist x' x ≤ δ → CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x ≤ r → CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x' ≤ r + δ := fun {x x'} hd hx =>
    show dist x' 0 ≤ r + δ from ((dist_triangle x' x 0).trans (add_le_add hd hx)).trans_eq (add_comm _ _)
  obtain ⟨hd, -⟩ := sum_le_of_inj_lem_14 W.mass p hinj z z' (zmodZmodDef_250 s)
  obtain ⟨-, hn⟩ := sum_le_of_inj_lem_14 W.mass p hinj z' z (zmodZmodDef_250 s)
  have hd' : dist (primeDef_4 p (fun v => zmodZmodDef_250 (zmodZmodDef_120 (N v))) z (zmodZmodDef_250 s)) (primeDef_4 p (fun v => zmodZmodDef_250 (zmodZmodDef_120 (N v))) z' (zmodZmodDef_250 s)) ≤ k * δ :=
    hd.trans ((Finset.sum_le_sum fun v _ => (dist_comm (z v) (z' v)).le.trans (sum_ne_zero_of_abs_lem _ (h_step_hyp_61088 v))).trans_eq (by simp))
  have hn' : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (primeDef_4 p (fun v => zmodZmodDef_250 (zmodZmodDef_120 (N v))) z' (zmodZmodDef_250 s)) ≤ k * (r + δ) :=
    hn.trans ((Finset.sum_le_sum fun v _ => abs_le_lem_2132 (sum_ne_zero_of_abs_lem _ (h_step_hyp_61088 v)) (size _ (h_step_hyp_61088 v))).trans_eq (by simp [mul_add]))
  have q₁ := CoreArithmeticNs3666.convex_measure_le_lem_486 (primeDef_4 p (fun v => zmodZmodDef_250 (zmodZmodDef_120 (N v))) z (zmodZmodDef_250 s)) (primeDef_4 p (fun v => zmodZmodDef_250 (zmodZmodDef_120 (N v))) z' (zmodZmodDef_250 s)) y 0
  have q₂ := CoreArithmeticNs3666.convex_measure_le_lem_486 (primeDef_4 p (fun v => zmodZmodDef_250 (zmodZmodDef_120 (N v))) z' (zmodZmodDef_250 s)) 0 y y'
  simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_128, CoreArithmeticNs3666.convex_measure_eq_zero_lem_578, sub_zero, add_zero] at q₁ q₂
  change _ ≤ _ * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y at q₁
  change _ ≤ CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem _ * _ at q₂
  have hy : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y ≤ r := size _ h_step_hyp_53932
  have h_step_hyp_19990 : dist y y' ≤ δ := (dist_comm y y').le.trans (sum_ne_zero_of_abs_lem _ h_step_hyp_53932)
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hr : 0 ≤ r := (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _).trans hy
  have m₁ := mul_le_mul hd' hy (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (mul_nonneg hk hδ)
  have m₂ := mul_le_mul hn' h_step_hyp_19990 dist_nonneg (mul_nonneg hk (by linarith))
  have u := size E hE
  have u' := abs_le_lem_2132 (sum_ne_zero_of_abs_lem E hE) u
  have sumDef_606 : |CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ' E a) - CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a)| ≤ δ := (abs_dist_sub_le _ _ 0).trans (sum_ne_zero_of_abs_lem E hE)
  rw [abs_le] at sumDef_606
  have sq : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ' E a) ^ 2 - CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a) ^ 2 ≤ δ * (2 * r + δ) := by
    nlinarith [CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (ζ E a), CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (ζ' E a)]
  have h_eq_hyp_6666 := mul_le_mul_of_nonneg_left sq hk
  rw [sum_mem_lem_2074 n κ, sum_mem_lem_2074 n κ] at key
  rw [sum_mem_lem_2074 n κ', sum_mem_lem_2074 n κ']
  linarith

private theorem core_arithmetic_prop_lem_1158 {ζ : SchemesCurvesNs758 W n} {κ : ℝ} {α γ : σ} {a : σ × Fin n → ℝ≥0} {k : ℕ} {e e' : ℝ}
    (h : IsPolynomialRingsEqPred228 ζ κ α γ a k e) (he : e ≤ e') : IsPolynomialRingsEqPred228 ζ κ α γ a k e' :=
  fun E N β χ s h₁ h₂ h₃ h₄ => le_trans (by linarith) (h E N β χ s h₁ h₂ h₃ h₄)
end Prime

variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R) {ζ : ∀ p : ℕ × Nat.Primes, SchemesCurvesNs758 (p := p.2) (S.A.res p.2) R.n}

abbrev IsSumZmodPrimeEventuallyPred (ζ : ∀ p : ℕ × Nat.Primes, SchemesCurvesNs758 (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.primeDef_32, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → towerBound → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), MatrixLinearNs1134 (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem zmod_le_lem_10 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.primeDef_32,
    ∀ E : σ → towerBound → ZMod ((p.2 : ℕ) ^ R.n), (MatrixLinearNs1134 fun ω α => E α ω) → norm_integral_eq_of_measurable_lem (S.ζ p E a) ≤ c * S.lam p.1 := by
  have hk : ∀ᶠ p in R.primeDef_32, 0 < S.abs_ne_zero_lem_140 p.1 ∧ S.abs_ne_zero_lem_140 p.1 ≤ (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2 := by
    filter_upwards [(S.tendsto_eq_fld_2.comp R.tendsto_eventually_lem_6).eventually (Ioo_mem_nhds S.val_fld_4552 (lt_add_one S.κ)),
      TensorLiouvilleNs26.tendsto_eventually_lem_46 (S := S)] with p hp hl
    have e : S.abs_ne_zero_lem_140 p.1 = S.abs_ne_zero_lem_140 p.1 / (S.lam p.1 : ℝ) ^ 2 * (S.lam p.1 : ℝ) ^ 2 := (div_mul_cancel₀ _ (by positivity)).symm
    rw [e]
    exact ⟨mul_pos hp.1 (by positivity), mul_le_mul_of_nonneg_right hp.2.le (by positivity)⟩
  obtain ⟨G, hG⟩ : ∃ G, ∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 σ R.n 1 x y * a y = G := ⟨_, rfl⟩
  refine ⟨√(max G 0 * (S.κ + 1)), ?_⟩
  filter_upwards [S.convex_measure_prop_lem_1608, hk, TensorLiouvilleNs26.tendsto_eventually_lem_46 (S := S)] with p hz hkp hl E hE
  have hsq : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.ζ p E a) ^ 2 ≤ max G 0 * (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2 := by
    rw [core_arithmetic_eq_lem_22922 hz hE a, hG, mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_left G 0) hkp.1.le).trans
      (mul_le_mul_of_nonneg_left hkp.2 (le_max_right G 0))
  calc CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.ζ p E a) = √(CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.ζ p E a) ^ 2) := (Real.sqrt_sq (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _)).symm
    _ ≤ √(max G 0 * (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hl.le]

variable {S}

theorem combinatorics_graph_eventually_of_tendsto_lem {abs_ne_zero_lem_140 : ℕ → ℝ} (lim : Tendsto (fun i => abs_ne_zero_lem_140 i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (sum_ne_zero_of_abs_lem : IsSumZmodPrimeEventuallyPred S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (coeff_ne_zero_of_val_lem : α ≠ γ) (ha : IsConvexMeasureLePred8 (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.primeDef_32, IsPolynomialRingsEqPred228 (ζ p) (abs_ne_zero_lem_140 p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := zmod_le_lem_10 S a
  obtain ⟨polynomialRingsDef_692, hsa⟩ : ∃ polynomialRingsDef_692, ∑ q, (a q : ℝ) = polynomialRingsDef_692 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, (Heights.mass_2 R.n 1 fun j => a (α, j)) - Heights.mass_2 R.n 1 (fun j => a (γ, j)) = D :=
    ⟨_, rfl⟩
  have h_le_hyp_786 : 0 ≤ polynomialRingsDef_692 := hsa ▸ Finset.sum_nonneg fun q _ => (a q).2
  obtain ⟨M, hM⟩ : ∃ M, 2 * k * polynomialRingsDef_692 * (2 * |c| + polynomialRingsDef_692) + 1 = M := ⟨_, rfl⟩
  have M0 : 0 < M := hM ▸ by positivity
  obtain ⟨η, hη⟩ : ∃ η, min 1 (ε / (4 * M)) = η := ⟨_, rfl⟩
  have val_fld_3528 : 0 < η := hη ▸ lt_min one_pos (by positivity)
  have h_norm_le_hyp_56 : η ≤ 1 := hη ▸ min_le_left _ _
  have h_le_hyp_13634 : η * M ≤ ε / 4 := by
    have h := hη ▸ min_le_right 1 (ε / (4 * M))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hdiff := (((S.tendsto_eq_fld_2.sub lim).const_mul D).comp R.tendsto_eventually_lem_6).eventually
    (gt_mem_nhds (show D * (S.κ - S.κ) < ε / 4 by rw [sub_self, mul_zero]; positivity))
  filter_upwards [S.polynomialRingsDef_430 α γ a k (ε / 2) coeff_ne_zero_of_val_lem ha (by positivity), sum_ne_zero_of_abs_lem η val_fld_3528, hc, TensorLiouvilleNs26.tendsto_eventually_lem_46 (S := S),
    hdiff] with p hcb h_step_hyp_47996 hcp hl hs
  have size : ∀ E : σ → towerBound → ZMod ((p.2 : ℕ) ^ R.n), (MatrixLinearNs1134 fun ω α => E α ω) →
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.ζ p E a) ≤ |c| * S.lam p.1 :=
    fun E hE => (hcp E hE).trans (mul_le_mul_of_nonneg_right (le_abs_self c) hl.le)
  refine core_arithmetic_prop_lem_1158 (combinatorics_graph_eq_of_zmod_lem_62 coeff_ne_zero_of_val_lem (fun E hE => h_step_hyp_47996 E a hE) size hcb) ?_
  rw [hsa, hD]
  set l : ℝ := (S.lam p.1 : ℝ)
  have e₁ : D * (S.abs_ne_zero_lem_140 p.1 - abs_ne_zero_lem_140 p.1) = D * (S.abs_ne_zero_lem_140 p.1 / l ^ 2 - abs_ne_zero_lem_140 p.1 / l ^ 2) * l ^ 2 := by
    field_simp
  have m₁ : D * (S.abs_ne_zero_lem_140 p.1 - abs_ne_zero_lem_140 p.1) ≤ ε / 4 * l ^ 2 := e₁ ▸ mul_le_mul_of_nonneg_right hs.le (by positivity)
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ k := k.cast_nonneg
  have m₂ : 2 * k * polynomialRingsDef_692 * (2 * |c| + η * polynomialRingsDef_692) ≤ M := by
    have : η * polynomialRingsDef_692 ≤ polynomialRingsDef_692 := mul_le_of_le_one_left h_le_hyp_786 h_norm_le_hyp_56
    have : 0 ≤ 2 * k * polynomialRingsDef_692 := by positivity
    nlinarith
  have m₃ : 2 * k * (η * polynomialRingsDef_692 * l * (2 * (|c| * l) + η * polynomialRingsDef_692 * l)) ≤ ε / 4 * l ^ 2 :=
    calc _ = η * (2 * k * polynomialRingsDef_692 * (2 * |c| + η * polynomialRingsDef_692)) * l ^ 2 := by ring
      _ ≤ η * M * l ^ 2 := by gcongr
      _ ≤ ε / 4 * l ^ 2 := by gcongr
  linarith

theorem combinatorics_graph_eq_of_prime_zmod_lem_14 (sum_ne_zero_of_abs_lem : IsSumZmodPrimeEventuallyPred S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → towerBound → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.primeDef_32, MatrixLinearNs1134 fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.primeDef_32]
      fun p => (S.lam p.1 : ℝ) := by
  refine IsLittleO.of_bound fun ⦃c⦄ hc => ?_
  filter_upwards [sum_ne_zero_of_abs_lem c hc, hE] with p hp h_eq_hyp_6414
  have h := hp (E p) (Pi.single ((), j) 1) h_eq_hyp_6414
  have one : ∑ q, ((Pi.single (M := fun _ => ℝ≥0) ((), j) 1 q : ℝ≥0) : ℝ) = 1 := by
    simp [Pi.single_apply, apply_ite (fun x : ℝ≥0 => (x : ℝ))]
  rw [one, mul_one] at h
  rwa [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem combinatorics_graph_eq_of_prime_zmod_lem (sum_ne_zero_of_abs_lem : IsSumZmodPrimeEventuallyPred S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → towerBound → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.primeDef_32, MatrixLinearNs1134 fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ) := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)).trans_isLittleO (red.add (combinatorics_graph_eq_of_prime_zmod_lem_14 sum_ne_zero_of_abs_lem hE j))
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  exact dist_triangle_right _ _ _

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticWindowsNs
