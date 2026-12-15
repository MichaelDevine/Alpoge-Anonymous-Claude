import Proofs.CoreArithmetic.MatrixLinearNs310PolynomialRingsLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs310
open Matrix Complex Metric MeasureTheory PureShimura PureShimura.ConvexMeasureNs670 Filter
open W (CoreArithmeticNs4008 SchemesCurvesNs450 ConvexMeasureGenNs norm_integral_eq_of_measurable_lem)
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 derivDef_10 IsCardProdExistsPred12 ArtinGaloisNs3102 ArtinGaloisStruct496 IsPolynomialRingsIffPred zmodDef_386 SubmoduleStruct32 CoreArithmeticNs2252 IsAbsEqZeroPred)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 IsDiffAbsExistsPred CoreArithmeticNs1730 IsAbsPropPred2)
open CombinatoricsGraphNs1064.P (IsCoreArithmeticEqPred2272 norm_mem_lem)
open MatrixLinearNs1676.Std (norm_exists_lem_238 CoreArithmeticDefsNs complexAnalyticDef_106 matrix_linear_eq_lem_13196)
open Real (exp_pos exp_le_exp)

theorem tensor_liouville_lt_lem (x : ℝ) : x ≤ x.exp := by linarith [Real.add_one_le_exp x]
theorem convex_measure_le_lem_1216 {x : ℝ} (h : 2 ^ 49 ≤ x) : x ^ 16 ≤ x.exp := le_trans (by
  rw [le_div_iff₀ (by positivity), pow_succ x 16]
  exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [Nat.factorial]) h) (by positivity))
    (Real.pow_div_factorial_le_exp x (by linarith) 17)
theorem polynomial_rings_eq_lem_3770 {R : ℕ} (h : 8192 ≤ R) : (2 + 2 * R : ℝ) ^ (R + 5) ≤ X 2 R ∧ 2 ^ 49 ≤ X 2 R ∧ R ≤ X 2 R := by
  have r : (8192 : ℝ) ≤ R := by exact_mod_cast h
  have a := Real.pow_div_factorial_le_exp (R : ℝ) (by linarith) 3
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at a
  have b : (R + 5 : ℝ) * R ≤ Real.exp R := by nlinarith [mul_le_mul_of_nonneg_right r (sq_nonneg (R : ℝ))]
  have c : (2 + 2 * R : ℝ) ^ (R + 5) ≤ X 2 R := (pow_le_pow_left₀ (by positivity) (le_trans (by nlinarith) b) _).trans (by
    rw [← Real.exp_nat_mul]; exact exp_le_exp.2 (by exact_mod_cast b))
  exact ⟨c, le_trans ((pow_le_pow_left₀ two_pos.le (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))) c,
    (tensor_liouville_lt_lem _).trans (tensor_liouville_lt_lem _)⟩
theorem abelian_heights_le_lem_14 {C B : ℝ} {e n k : ℕ} (h : 2 ^ 49 ≤ C) (he : e ≤ C) (hn : n ≤ C) (hk : C.exp.exp.exp ≤ k)
    (hB : B = C * (3 * C * C.exp) * (C ^ 4 * 2)) : ∃ σ δ τ V : ℝ, 0 < σ ∧ δ = C ^ 8 * σ * B ∧ C ^ 9 * δ < 1 ∧ 0 < τ ∧ B * τ ≤ σ ^ 2 ∧
      (C * (C * (B + 2 * C)) ^ 2).exp ≤ V ∧ k * τ ^ 2 = 1 ∧ C.exp * (2 * V * C * δ) + (1 + 3 ^ (e * 2 + 1)) *
        ((8 + 8 * (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1)) * (2 * (C ^ 9 * δ))) * V ≤ 1 / 12 := by
  have C1 : 64 ≤ C := by linarith
  have C0 : 0 < C := by linarith
  have a : ∀ i ≤ 15, 64 * C ^ i ≤ C.exp := fun i l => (mul_le_mul_of_nonneg_right C1 (by positivity)).trans
    (((pow_succ' C i).ge.trans (pow_le_pow_right₀ (by linarith) (by omega))).trans (convex_measure_le_lem_1216 h))
  have a0 := a 0 (by omega)
  have a1 := a 1 (by omega)
  have b := convex_measure_le_lem_1216 (h.trans (tensor_liouville_lt_lem C))
  have h_step_hyp_48714 : C.exp ^ (n ^ 2 + 1) ≤ C.exp.exp := by
    rw [← Real.exp_nat_mul]
    refine exp_le_exp.2 ?_
    push_cast
    linarith [a 3 (by omega), mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n.cast_nonneg hn 2) C0.le]
  have core_arithmetic_le_lem_5916 : 3 ^ (e * 2 + 1) ≤ C.exp.exp := (pow_le_pow_left₀ three_pos.le (show 3 ≤ Real.exp 2 by
    linarith [Real.add_one_le_exp 2]) _).trans (by rw [← Real.exp_nat_mul]; exact exp_le_exp.2 (by push_cast; linarith))
  generalize C.exp = E at *
  have CoreArithmeticNs3744 : 64 ≤ E := by linarith
  have PolynomialRingsNs1206 : 0 < E := by linarith
  have matrix_linear_eq_lem_9940 := exp_le_exp.2 (le_self_pow₀ (show 1 ≤ E by linarith) three_ne_zero)
  have hN := ((pow_le_pow_left₀ (by positivity) (show 4 * (n + 1) * C ^ 9 ≤ E by
    linarith [a 9 (by omega), a 10 (by omega), mul_le_mul_of_nonneg_right hn (pow_pos C0 9).le]) _).trans h_step_hyp_48714).trans matrix_linear_eq_lem_9940
  have MatrixLinearNs996 : 0 ≤ (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1) := by positivity
  have hV : (C * (C * (B + 2 * C)) ^ 2).exp ≤ (E ^ 3).exp := exp_le_exp.2 (le_trans (b := C * (C * (8 * (C ^ 6 * E))) ^ 2) (by
    gcongr
    · rw [hB]; positivity
    · linarith [mul_le_mul (le_self_pow₀ (show 1 ≤ C by linarith) (show 6 ≠ 0 by omega)) (show 1 ≤ E by linarith) zero_le_one (by positivity)])
      (by linarith [mul_le_mul_of_nonneg_right (a 15 le_rfl) (sq_nonneg E)]))
  have matrix_linear_eventually_lem_148 : (E ^ 3).exp ^ 34 ≤ k := le_trans (by
    rw [← Real.exp_nat_mul]
    exact exp_le_exp.2 (le_trans ((mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)).trans ((pow_succ' E 3).ge.trans
      (pow_le_pow_right₀ (by linarith) (by omega)))) b)) hk
  have constantZero : 0 < B := by rw [hB]; positivity
  have h_matrix_hyp_44 : B ≤ (E ^ 3).exp := le_trans (b := E ^ 2) (by linarith [mul_le_mul_of_nonneg_right (a 6 (by omega)) PolynomialRingsNs1206.le])
    (((pow_le_pow_right₀ (by linarith) (by omega)).trans b).trans matrix_linear_eq_lem_9940)
  have MvpolyPolyStruct214 := (tensor_liouville_lt_lem E).trans matrix_linear_eq_lem_9940
  replace core_arithmetic_le_lem_5916 := core_arithmetic_le_lem_5916.trans matrix_linear_eq_lem_9940
  replace a : ∀ i ≤ 15, C ^ i ≤ (E ^ 3).exp := fun i l => by linarith [a i l, pow_pos C0 i]
  clear h_step_hyp_48714 matrix_linear_eq_lem_9940 hk b hB
  generalize (E ^ 3).exp = V, (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1) = N at *
  have CoreArithmeticNs3086 : 4 ≤ V := by linarith
  have matrix_linear_eq_zero_lem_172 : 0 < V := by linarith
  have linear_recurrence_eq_lem_476 : (0 : ℝ) < k := (pow_pos matrix_linear_eq_zero_lem_172 _).trans_le matrix_linear_eventually_lem_148
  obtain ⟨σ, s0, s1⟩ : ∃ σ > 0, V ^ 10 * σ = 1 * V ^ 2 := ⟨(V ^ 8)⁻¹, by positivity, by field_simp⟩
  replace s1 : V ^ 8 * σ = 1 := mul_right_cancel₀ (pow_pos matrix_linear_eq_zero_lem_172 2).ne' (by linarith)
  obtain ⟨τ, t0, t1⟩ : ∃ τ > 0, (k : ℝ) * τ ^ 2 = 1 :=
    ⟨(√k)⁻¹, by positivity, by rw [inv_pow, Real.sq_sqrt linear_recurrence_eq_lem_476.le, mul_inv_cancel₀ linear_recurrence_eq_lem_476.ne']⟩
  have t2 : V ^ 17 * τ ≤ 1 := (abs_le_of_sq_le_sq' (by linarith [mul_le_mul_of_nonneg_right matrix_linear_eventually_lem_148 (sq_nonneg τ)]) zero_le_one).2
  have d1 : C ^ 8 * σ * B ≤ V * σ * V := by gcongr; exact a 8 (by omega)
  have d0 : 0 < C ^ 8 * σ * B := by positivity
  refine ⟨σ, _, τ, V, s0, rfl, ?_, t0, le_of_mul_le_mul_left (a := V ^ 16) ?_ (by positivity), hV, t1, ?_⟩
  · linarith [mul_le_mul (a 9 (by omega)) d1 d0.le matrix_linear_eq_zero_lem_172.le, tensorPower CoreArithmeticNs3086 s0.le (show 3 < 8 by omega)]
  · linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_matrix_hyp_44 t0.le) (pow_pos matrix_linear_eq_zero_lem_172 16).le, congrArg (· ^ 2) s1]
  refine le_trans (b := V * (2 * V * V * (V * σ * V)) + (V + V) * ((8 * V + 8 * V) * (2 * (V * (V * σ * V)))) * V) (by
    have := a 9 (by omega)
    gcongr <;> linarith) ?_
  linarith [tensorPower CoreArithmeticNs3086 s0.le (show 5 < 6 by omega), mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (CoreArithmeticNs3744.trans MvpolyPolyStruct214) 2)
    (show 0 ≤ V ^ 6 * σ by positivity)]

variable {D : PolynomialRingsNs280} {gp : IsPolynomialRingsIffPred} {c k R : ℕ} {η : ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℝ}
theorem convex_measure_eq_lem_7380 (cn : IsDiffAbsExistsPred) (tr : ArtinGaloisNs3102) (gp : IsPolynomialRingsIffPred) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (H : complexAnalyticDef_106 c η (IsCoreArithmeticEqPred2272 hy) y t) : complexAnalyticDef_106 c η D y t :=
    fun k IsNormNormLePred Γ Ω ι _ s l f w => by
  have zmodDef_180 := norm_mem_lem hy
  have h_le_hyp_10430 : CoreArithmeticNs4008 (IsCoreArithmeticEqPred2272 hy) = CoreArithmeticNs4008 D := by unfold CoreArithmeticNs4008 CoreArithmeticNs1730; rw [zmodDef_180]; rfl
  have IsArtinGaloisLtPred82 : SchemesCurvesNs450 (IsCoreArithmeticEqPred2272 hy) = SchemesCurvesNs450 D := by unfold SchemesCurvesNs450; rw [zmodDef_180]
  have polynomialRingsDef_244 : ConvexMeasureGenNs (IsCoreArithmeticEqPred2272 hy) = ConvexMeasureGenNs D := by unfold ConvexMeasureGenNs; rw [zmodDef_180]; rfl
  obtain ⟨-, -, -, PolynomialRingsNs1402, j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, PolynomialRingsNs736⟩ := tr (IsCoreArithmeticEqPred2272 hy) D (1 : CoreArithmeticNs1920 D.n ℝ)
    ⟨rank_one.trans (Fintype.card_fin _), rfl, fun x => by simp, (one_mulVec y).symm ▸ hy⟩
  simp only [one_mulVec, zmodDef_180] at PolynomialRingsNs1402 prop_fld_68 PolynomialRingsNs736
  have ideal_zmod_eventually_lem : ∀ x ∈ D.X, j x ≠ 0 := fun x m z => by
    obtain ⟨_, _, b, -⟩ := (cn (IsCoreArithmeticEqPred2272 hy)).2.2.2.2
    exact (b x (zmodDef_180.ge m)).1.ne (by rw [← (prop_fld_68 x m).1, z]; simp)
  have norm_sum_eq_lem_28 : ∀ (F F₁ : IsPolynomialRingsEqPred490 D.n ℝ → ℂ), ∀ x ∈ D.X, F x = F₁ x * j x ^ k → norm_integral_eq_of_measurable_lem D k F x = norm_integral_eq_of_measurable_lem (IsCoreArithmeticEqPred2272 hy) k F₁ x := fun F F₁ x m e => by
    rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, e, ← (prop_fld_68 x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, mul_assoc]
  have artin_galois_prop_of_ideal_lem_22 : ∀ a, ∀ x ∈ D.X, f a x = f a x * (j x)⁻¹ ^ k * j x ^ k := fun a x m => by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (ideal_zmod_eventually_lem x m), one_pow, mul_one]
  have h_eq_hyp_88 := fun γ m => ((gp D).2.2.1 _ (w.grp γ m).1).1
  have combinatoricsGraphDef_306 : ∀ γ ∈ Γ, ∀ x ∈ D.X, D.detDef_26 (IsAbsPropPred2 D γ) x * j x = j (arithmeticAction γ x) * (IsCoreArithmeticEqPred2272 hy).detDef_26 (IsAbsPropPred2 D γ) x := fun γ m =>
    (PolynomialRingsNs736 (L.artinGaloisDef_1108 ℝ γ) (L.artinGaloisDef_1108 ℝ γ) ((mul_one _).trans (one_mul _).symm)).2.2 (h_eq_hyp_88 γ m)
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := H k IsNormNormLePred Γ Ω ι s l (fun a x => f a x * (j x)⁻¹ ^ k) ⟨by rw [IsArtinGaloisLtPred82, h_le_hyp_10430]; exact w.cls, by rw [h_le_hyp_10430]; exact w.den,
    by rw [IsArtinGaloisLtPred82, h_le_hyp_10430, polynomialRingsDef_244]; exact fun h m o a p x q r => (w.core_arithmetic_eq_lem_11764 h m o a p x q r).imp fun _ b => ⟨b.1, congrArg (· * _) b.2.1, b.2.2⟩,
    by rw [h_le_hyp_10430, zmodDef_180]; exact w.grp, by rw [polynomialRingsDef_244]; exact w.fin, by
      rw [IsArtinGaloisLtPred82]
      refine fun γ a => ⟨(w.eqv γ a).1, (w.eqv γ a).2.1, fun x m => mul_right_cancel₀ (pow_ne_zero k (ideal_zmod_eventually_lem (arithmeticAction γ.1 x)
        ((h_eq_hyp_88 _ γ.2).2 x m.1))) ((artin_galois_prop_of_ideal_lem_22 _ _ ((h_eq_hyp_88 _ γ.2).2 x m.1)).symm.trans (((w.eqv γ a).2.2 x m).trans ?_))⟩
      rw [mul_right_comm, ← mul_pow, mul_comm _ (j _), show IsAbsPropPred2 (IsCoreArithmeticEqPred2272 hy) γ.1 = IsAbsPropPred2 D γ.1 from rfl, ← combinatoricsGraphDef_306 _ γ.2 x m.1, mul_pow, mul_assoc,
        mul_comm (j x ^ k), ← artin_galois_prop_of_ideal_lem_22 a x m.1],
    by rw [IsArtinGaloisLtPred82]; exact fun a => ⟨matrix_linear_eq_lem_13196 ((PolynomialRingsNs1402 _).1 (w.IsMvpolyPolyCardExistsPred10 a).1) core_arithmetic_eq_lem_9840.1 k, fun x m => (norm_sum_eq_lem_28 _ _ x m.1 (artin_galois_prop_of_ideal_lem_22 a x m.1)).ge.trans ((w.IsMvpolyPolyCardExistsPred10 a).2 x m)⟩⟩
  rw [zmodDef_180] at core_arithmetic_eq_lem_20322
  rw [IsArtinGaloisLtPred82, polynomialRingsDef_244] at wittMvpolyPolyDef_84
  refine ⟨fun x => u x * j x ^ k, (PolynomialRingsNs1402 _).2 (matrix_linear_eq_lem_13196 u1 mvpolyPolyDef_950.1 k), fun x m => ⟨(norm_sum_eq_lem_28 _ _ x m rfl).trans_le (core_arithmetic_eq_lem_20322 x m).1, fun γ n => ?_⟩,
    fun a x m o => (norm_sum_eq_lem_28 _ _ x m.1 ?_).trans_le (wittMvpolyPolyDef_84 a x m o)⟩
  · beta_reduce
    rw [(core_arithmetic_eq_lem_20322 x m).2 γ n, mul_right_comm, ← mul_pow, mul_comm _ (j _), show IsAbsPropPred2 (IsCoreArithmeticEqPred2272 hy) γ = IsAbsPropPred2 D γ from rfl, ← combinatoricsGraphDef_306 γ n x m]
    ring
  · simp only [Pi.sub_apply, sub_mul, ← artin_galois_prop_of_ideal_lem_22 a x m.1]

variable {e : ℕ} {d : Fin 2 → ℕ} {S : IsMultiplicativeSpectrumPoint (MatrixLinearNs74 gp D) D.X e d} {μ : IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] (Fin e → ℂ)} {τ : ℝ} (hy : S.y = sumDef_200 D)
  (hq : ∀ x z, S.q x z = √(derivDef_10 D x z)) (t2 : k * τ ^ 2 = 1)
include hy hq t2
theorem bij_dvd_lem {ν : Seminorm ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} (hν : ∀ v, ν v ^ 2 = euclid_norm_eq_lem_8 D D.y₀ v) (h : zmodDef_386 D t)
    (hN : ∀ r u, u ∈ S.N r ↔ ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v) (hΛ : ∀ i x, x ∈ S.Λ i ↔ x.1 ∈ SchemesCurvesNs450 D (t i))
    (hl : ∀ f, D.ComplexAnalyticNs154 f → S.CoreArithmeticNs1670 fun x => f x) {r : ℝ} (abelianHeightsDef_526 : 0 ≤ r) (r1 : 2 * r ≤ 1) (r2 : (4 * r) ^ 2 ≤ η) (c1 : (1 : ℝ) ≤ c)
    {Γ : Subgroup (matrixLinearDef_768 D.n)} {Ω} {ι : Type} [MulAction Γ ι] {s l} {f : ι → _} (w : CoreArithmeticDefsNs c η D D.y₀ t k Γ Ω s l f) :
    S.CoreArithmeticNs632 {x | x.1 ∈ Ω} r (τ ^ 2) s (fun a => {x | x.1 ∈ SchemesCurvesNs450 D (l a)}) (fun a g => l a * g.1 = g.1 * t (s a)) fun a x => f a x := by
  have polynomialRingsDef_766 : ∀ g : MatrixLinearNs74 gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  have n0 := apply_nonneg ν
  refine ⟨fun a g hg x => (abs_exists_lem g hg x).trans (hΛ _ _).symm,
    fun a x hx => let ⟨h, m, e, c⟩ := w.cls a x hx; ⟨⟨h, m⟩, Subtype.ext ((polynomialRingsDef_766 _).trans e), c⟩, fun g hh i => ?_,
    fun g hh a b polynomialRingsDef_692 artin_galois_le_lem_2234 u hu v core_arithmetic_eq_lem_15176 fa fb x hx q => ?_, fun a => hl _ (w.IsMvpolyPolyCardExistsPred10 a).1⟩
  · obtain ⟨a, rfl, α, m, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := w.den g.1 g.2 (polynomialRingsDef_766 g ▸ hh) i
    obtain ⟨u, rfl⟩ : ∃ u : MatrixLinearNs74 gp D, α = g.1 * u.1 := ⟨g⁻¹ * ⟨α, m⟩, congrArg Subtype.val (mul_inv_cancel_left g ⟨α, m⟩).symm⟩
    refine ⟨a, rfl, u, (hN _ _).2 fun v => (abs_le_of_sq_le_sq' ?_ (mul_nonneg (sq_nonneg τ) (n0 v))).2, matrix_linear_eq_lem_12938⟩
    have := mul_le_mul_of_nonneg_left (combinatoricsGraphDef_634 v) (sq_nonneg (τ ^ 2))
    rw [← mul_sub_one, ← mulVec_mulVec, norm_exists_lem_238 (mvpoly_poly_tot_deg_exists_lem_18 g).1, ← hν, ← hν] at this
    linarith [le_mul_of_one_le_left (sq_nonneg (ν ((u.1 - 1) *ᵥ v))) c1, congrArg (· ^ 2 * (c * ν ((u.1 - 1) *ᵥ v) ^ 2)) t2]
  have n : ∀ i a, s a = i → ∀ u ∈ S.N r, l a * (g * u).1 = (g * u).1 * t (s a) → ∀ v,
      euclid_norm_eq_lem_8 D (g.1 *ᵥ D.y₀) ((l a * g.1 - g.1 * t i) *ᵥ v) ≤ η * euclid_norm_eq_lem_8 D D.y₀ v := fun i a e u hu fa v => by
    subst e
    obtain ⟨z, rfl⟩ : ∃ z, v = u.1 *ᵥ z := ⟨u.1⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ (mvpoly_poly_tot_deg_exists_lem_18 u).1.1, one_mulVec]⟩
    have is : ∀ v, ν (t (s a) *ᵥ v) = ν v := fun v => (sq_eq_sq₀ (n0 _) (n0 _)).1 (by
      rw [hν, hν, ← norm_exists_lem_238 (h.1 (s a)).1.1 D.y₀ v, (h.1 _).2.2.1])
    have linear_recurrence_eq_lem_486 := (hN _ _).1 hu z
    have linear_recurrence_eq_lem_500 := (hN _ _).1 hu (t (s a) *ᵥ z)
    have linear_recurrence_eq_lem_320 := map_sub_le_add ν ((u.1 - 1) *ᵥ t (s a) *ᵥ z) (t (s a) *ᵥ (u.1 - 1) *ᵥ z)
    have linear_recurrence_eq_lem_844 := map_sub_le_add ν (u.1 *ᵥ z) ((u.1 - 1) *ᵥ z)
    rw [is] at linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
    rw [← sub_mulVec, sub_sub_cancel, one_mulVec] at linear_recurrence_eq_lem_844
    rw [mulVec_mulVec, show (l a * g.1 - g.1 * t (s a)) * u.1 = g.1 * ((u.1 - 1) * t (s a) - t (s a) * (u.1 - 1)) by
      rw [Submonoid.coe_mul] at fa; rw [sub_mul, mul_assoc, fa]; noncomm_ring, ← mulVec_mulVec, norm_exists_lem_238 (mvpoly_poly_tot_deg_exists_lem_18 g).1, sub_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hν, ← hν]
    have linear_recurrence_eq_lem_372 : ν z ≤ 2 * ν (u.1 *ᵥ z) := by linarith [mul_le_mul_of_nonneg_right r1 (n0 z)]
    exact (pow_le_pow_left₀ (n0 _) (show _ ≤ 4 * r * ν (u.1 *ᵥ z) by linarith [mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_372 abelianHeightsDef_526]) 2).trans
      ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right r2 (sq_nonneg _)))
  rw [hq, polynomialRingsDef_766] at q
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := w.core_arithmetic_eq_lem_11764 g.1 g.2 (polynomialRingsDef_766 g ▸ hh) ![a, b] (Fin.forall_fin_two.2 ⟨⟨polynomialRingsDef_692, n 0 a polynomialRingsDef_692 u hu fa⟩, artin_galois_le_lem_2234, n 1 b artin_galois_le_lem_2234 v core_arithmetic_eq_lem_15176 fb⟩)
    x.1 (Fin.forall_fin_two.2 hx) ⟨x.2, (Real.sqrt_le_iff.1 (q.trans (by linarith))).2⟩
  rw [one_div, inv_eq_of_mul_eq_one_right t2] at polynomialRingsDef_754
  exact ⟨⟨z, matrix_linear_mem_lem_616⟩, ⟨matrix_linear_mem_lem_1776 0, matrix_linear_mem_lem_1776 1⟩, by rw [hq]; exact Real.sqrt_le_iff.2 ⟨sq_nonneg τ, polynomialRingsDef_754⟩, matrix_linear_ne_zero_lem_38⟩
theorem matrix_linear_iff_of_submodule_lem_24 (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (combinatoricsGraphDef_234 : ArtinGaloisStruct496) (ha : SubmoduleStruct32) (ke : IsFinrankLePred12) (core_arithmetic_le_lem_4224 : ArtinGaloisNs452 R D.n) (hk : X 2 R ≤ k)
    (hA : ∀ x, S.A x = μ (D.co D.y₀ x)) (J : S.MatrixLinearNs44 (fun g x => IsCardProdExistsPred12 D g x) fun x => matrixMatrixDef_4 D x) (t0 : 0 < τ) {B : ℝ} (WittSubspaceNs1172 : 1 ≤ B)
    (t1 : S.c * (B * τ) ≤ 1) {Φ : CoreArithmeticNs2252 D.n → ℂ} (m : Measurable Φ) (b : ∀ g, ‖Φ g‖ ≤ 1) : ∃ U, D.ComplexAnalyticNs154 U ∧ ∀ h : MatrixLinearNs74 gp D,
      ‖U (h • S.y).1 / IsCardProdExistsPred12 D h S.y ^ k‖ ≤ X 2 R ∧ ((∀ g, Φ (h * g).1 = Φ g.1) → ∀ x : D.X, U (h • x).1 = IsCardProdExistsPred12 D h x ^ k * U x) ∧
      ∀ ψ δ, DifferentiableOn ℂ ψ (ball 0 (3 * (S.c * (B * τ)))) → (∀ g : MatrixLinearNs74 gp D, S.q S.y (g • S.y) < B * τ →
        ‖Φ (h * g).1 * IsCardProdExistsPred12 D g S.y ^ k - ψ (S.A (g • S.y))‖ ≤ δ) →
        ‖U (h • S.y).1 / IsCardProdExistsPred12 D h S.y ^ k - ψ 0‖ ≤ δ + X 2 R / B ^ 2 * (1 + ‖ψ 0‖) := by
  obtain ⟨ch, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨ν, hν⟩ := ha gp D
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := ke D ν R hν core_arithmetic_le_lem_4224 k hk
  replace linear_recurrence_eq_lem_844 := linear_recurrence_eq_lem_844 _ (one_le_pow₀ WittSubspaceNs1172 (n := 2))
  let _ : MeasurableSpace (MatrixLinearNs74 gp D) := borel _
  have : BorelSpace (MatrixLinearNs74 gp D) := ⟨rfl⟩
  obtain ⟨ν, _, em, rfl⟩ := convex_measure_eq_lem_36 (gp := gp) hν
  have c0 := S.coeff_eq_lem_2
  have constantZero := one_pos.trans_le WittSubspaceNs1172
  have core_arithmetic_le_lem_1694 : S.y.1 = D.y₀ := congrArg _ hy
  clear hν
  rw [em.integrable_map_iff] at linear_recurrence_eq_lem_486
  simp only [em.setIntegral_map, em.integral_map] at linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
  rw [← core_arithmetic_le_lem_1694] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := J.proj (matrix_linear_le_lem_32 cn combinatoricsGraphDef_234 J core_arithmetic_le_lem_1694) (matrix_linear_mem_of_norm_lem_8 em) (coreArithmeticDef_2748 hA) (norm_exists_lem_166 cn hq) (IsAbsExistsPred256 combinatoricsGraphDef_234 hA core_arithmetic_le_lem_1694) (k := k) (μ := ν)
    (Φ := fun g => Φ g.1) (measurableSet_Iio (a := B * τ)) (by positivity) t1
    (fun s h _ => mul_lt_mul_of_pos_left h c0) (mul_pos constantZero t0) linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 (le_trans (setIntegral_mono_set linear_recurrence_eq_lem_486.integrableOn
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (HasSubset.Subset.eventuallyLE fun g hg => le_of_not_gt fun o =>
        hg ((hq _ _).trans_lt ((matrix_linear_eq_lem_6312 t2 t0 constantZero).2 o)))) linear_recurrence_eq_lem_844) (m.comp em.measurable) fun _ => b _
  have ex := Subtype.val_injective.extend_apply u 0
  generalize Function.extend Subtype.val u 0 = U at ex
  refine ⟨U, (CombinatoricsGraphNs1064.P.polynomial_rings_iff_lem_422 ch).2 fun v core_arithmetic_eq_lem_15176 => ?_, by simp only [ex]; exact core_arithmetic_eq_lem_20322⟩
  obtain ⟨r, abelianHeightsDef_526, r1, K, K1, K2, PolynomialRingsNs1298⟩ := CombinatoricsGraphNs1064.P.sum_ne_zero_of_abs_lem ch core_arithmetic_eq_lem_15176
  obtain ⟨T, hT⟩ := K2.bddAbove_image (f := fun x => √(derivDef_10 D S.y x)) ((continuous_sub_right _).dotProduct
    (continuous_const.matrix_mulVec (continuous_sub_right _))).sqrt.continuousOn
  have : ∀ a, ∃ x : D.X, a ∈ ball v r → x.1 = ch.pt a := fun a => by
    by_cases ha : a ∈ ball v r
    exacts [⟨⟨_, K1 (PolynomialRingsNs1298 ha)⟩, fun _ => rfl⟩, ⟨sumDef_200 D, fun n => (ha n).elim⟩]
  choose p hp using this
  exact ((u1 _ p v r T abelianHeightsDef_526 (fun g => (((CombinatoricsGraphNs1064.P.polynomial_rings_iff_lem_422 ch).1 (CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem cn (g.1.map ofReal)).1).mono r1).congr fun a ha =>
    congrArg (IsCardProdExistsPred12 D g) (hp a ha)) fun a ha => by rw [hq, hp a ha]; exact hT ⟨_, PolynomialRingsNs1298 ha, rfl⟩).congr_of_eventuallyEq
    (mem_of_superset (ball_mem_nhds v abelianHeightsDef_526) fun a ha => (congrArg U (hp a ha).symm).trans (ex _))).differentiableWithinAt

omit hy hq t2
theorem matrix_linear_mem_lem_2158 (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (tr : ArtinGaloisNs3102) (combinatoricsGraphDef_234 : ArtinGaloisStruct496) (gp : IsPolynomialRingsIffPred) (ha : SubmoduleStruct32) (ap : CoreArithmeticNs1770) (hn : FinrankSubmoduleStruct2) (ke : IsFinrankLePred12) (h : zmodDef_386 D t)
    (core_arithmetic_le_lem_4224 : ArtinGaloisNs452 R D.n) (am : MatrixLinearNs298 R (1 + t 0 + (1 + t 1))) (hη : 1 ≤ R * η) (hc : X 6 R ≤ c) : complexAnalyticDef_106 c η D D.y₀ t :=
    fun k IsNormNormLePred Γ Ω ι _ s l f w => by
  obtain ⟨ν, hν, -⟩ := CoreArithmeticNs3368.polynomial_rings_exists_lem_118 (CombinatoricsGraphNs1064.P.IsConvexMeasureExistsPred2 (sumDef_200 D).2).2
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := polynomial_rings_eq_lem_3770 core_arithmetic_le_lem_4224.1
  obtain ⟨e, d, S, μ, hy, hC, hq, hN, hΛ, hA, hl, J, Q⟩ := matrix_linear_mem_lem_2392 tr combinatoricsGraphDef_234 gp cn hn h core_arithmetic_le_lem_4224 am n1 hν
  replace hc : (X 2 R).exp.exp.exp ≤ c := (tensor_liouville_lt_lem _).trans hc
  have hk := hc.trans (Nat.cast_le.2 IsNormNormLePred)
  have P := fun τ t2 => matrix_linear_iff_of_submodule_lem_24 (τ := τ) hy hq t2 cn matrix_linear_le_lem_368 combinatoricsGraphDef_234 ha ke core_arithmetic_le_lem_4224 ((((tensor_liouville_lt_lem _).trans (tensor_liouville_lt_lem _)).trans (tensor_liouville_lt_lem _)).trans hk) hA J
  rw [← hC] at polynomial_rings_not_lem_24 convexMeasureDef_106 hc hk Q P
  have c0 := S.coeff_eq_lem_2
  have c1 := S.c1
  have PolynomialRingsNs1206 := exp_pos S.c
  have CoreArithmeticNs3744 : 16 * S.c ≤ S.c.exp := le_trans (by nlinarith) ((pow_le_pow_right₀ c1 (show 2 ≤ 16 by omega)).trans (convex_measure_le_lem_1216 polynomial_rings_not_lem_24))
  have E2 : S.c * (2 * S.c.exp) ≤ c := le_trans (by nlinarith) ((((pow_le_pow_right₀ (by linarith) (show 2 ≤ 16 by omega)).trans
    (convex_measure_le_lem_1216 (polynomial_rings_not_lem_24.trans (tensor_liouville_lt_lem _)))).trans (tensor_liouville_lt_lem _)).trans hc)
  obtain ⟨σ, δ, τ, V, s0, hδ, s1, t0, t1, hV, linear_recurrence_eq_lem_486, hε⟩ := abelian_heights_le_lem_14 polynomial_rings_not_lem_24 Q.mvpoly_poly_eq_lem_1066 ((Nat.cast_le.2 core_arithmetic_le_lem_4224.2.1).trans convexMeasureDef_106) hk rfl
  have ArtinGaloisNs1956 : S.c.exp ≤ 3 * S.c * S.c.exp := le_mul_of_one_le_left PolynomialRingsNs1206.le (by linarith)
  obtain ⟨-, -, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, -⟩ := Q.artin_galois_eq_lem_3910 (le_trans (by linarith) ArtinGaloisNs1956) rfl s0 hδ s1 t0 t1
  have δ0 : 0 < δ := lt_of_lt_of_le (by positivity) a3
  have matrix_linear_le_lem_2088 : 3 * S.c * S.c.exp * τ ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right a2 t0.le, tensorPower Q.combinatoricsGraphDef_634 s0.le (show 0 < 17 by omega)]
  have val_fld_3528 : 0 < η := lt_of_not_ge fun o => by linarith [mul_nonneg (R.cast_nonneg (α := ℝ)) (neg_nonneg.2 o)]
  have H := Q.fin ap (le_trans (by linarith) ArtinGaloisNs1956) rfl s0 hδ s1 t0 t1 (bij_dvd_lem hy hq linear_recurrence_eq_lem_486 hν h hN hΛ hl (inv_pos.2 c0).le
    ((div_le_one c0).2 (by linarith)) (by
      rw [← div_eq_mul_inv, div_pow, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right convexMeasureDef_106 val_fld_3528.le, mul_pos c0 val_fld_3528]) (by nlinarith) w) J hV hε linear_recurrence_eq_lem_486 fun a x hx => by
      have := pow_le_one₀ (n := 2) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ((w.IsMvpolyPolyCardExistsPred10 a).2 x hx)
      rwa [mul_pow, Real.sq_sqrt (pow_nonneg (J.polynomial_rings_lt_lem_158 x).1.le k)] at this
  clear hε hV a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 s1 t1 hδ hk hc n1 Q
  obtain ⟨B, hB⟩ : ∃ B : ℂ, ‖B‖ = 2 * Real.exp S.c := ⟨(2 * Real.exp S.c : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have constantZero : 0 < ‖B‖ := by linarith
  have WittSubspaceNs1172 := norm_pos_iff.1 constantZero
  obtain ⟨Φ, m1, log_sum_prod_exists_lem, core_arithmetic_eq_lem_9548⟩ := val_exists_lem hy hq J l f k (δ * τ) B
  obtain ⟨u, ⟨u0, u1, h_step_hyp_11454⟩, core_arithmetic_eq_lem_20322⟩ := P τ linear_recurrence_eq_lem_486 t0 (B := S.c.exp) (by linarith) (by linarith [mul_pos c0 (mul_pos PolynomialRingsNs1206 t0)]) m1 log_sum_prod_exists_lem
  refine ⟨fun y => u y * B, ⟨_, u1.mul_const B, fun y m => congrArg (· * B) (h_step_hyp_11454 y m)⟩, fun y m => ⟨?_, fun γ n => ?_⟩,
    fun a y m h_step_hyp_61992 => ?_⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m⟩
    obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
    refine (J.norm_integral_eq_of_measurable_lem g _ k).trans_le (le_trans ?_ E2)
    rw [mul_div_right_comm, norm_mul, hB]
    exact mul_le_mul_of_nonneg_right (core_arithmetic_eq_lem_20322 g).1 (by positivity)
  · let γ' : MatrixLinearNs74 gp D := ⟨L.artinGaloisDef_1108 ℝ γ, (w.grp γ n).1⟩
    have key : ∀ a (g : MatrixLinearNs74 gp D) (x : D.X), (((γ' * g) • x).1 ∈ SchemesCurvesNs450 D (l ((⟨γ, n⟩ : Γ) • a)) ↔ (g • x).1 ∈ SchemesCurvesNs450 D (l a)) ∧
        ((g • x).1 ∈ SchemesCurvesNs450 D (l a) → f ((⟨γ, n⟩ : Γ) • a) ((γ' * g) • x).1 / IsCardProdExistsPred12 D (γ' * g).1 x ^ k =
          f a (g • x).1 / IsCardProdExistsPred12 D g x ^ k) := fun a g x => by
      obtain ⟨-, p, q⟩ := w.eqv ⟨γ, n⟩ a
      rw [mul_smul, show IsCardProdExistsPred12 D (γ' * g).1 x = _ from J.mul γ' g x, mul_pow]
      exact ⟨abs_exists_lem γ' p _, fun h => (congrArg (· / _) (q _ h)).trans (mul_div_mul_left _ _ (pow_ne_zero k (J.matrix_linear_ne_zero_of_matrix_lem_2 γ' (g • x))))⟩
    have := (core_arithmetic_eq_lem_20322 γ').2.1 (fun g => (core_arithmetic_eq_lem_9548 (γ' * g)).trans ((core_arithmetic_eq_lem_9548 g).trans (congrArg IsCoreArithmeticExistsPred526 ?_)).symm) ⟨y, m⟩
    · exact (congrArg (· * B) this).trans (mul_assoc _ _ _)
    · refine Set.ext fun b => ⟨fun ⟨a, x, p, q, r⟩ => ⟨_, x, (key a _ x).1.2 p, q, by rw [(key a _ x).2 p, r]⟩,
        fun ⟨a, x, p, q, r⟩ => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a', a = (⟨γ, n⟩ : Γ) • a' := ⟨(⟨γ, n⟩ : Γ)⁻¹ • a, by simp⟩
      have p' := (key a _ x).1.1 p
      exact ⟨a, x, p', q, by rw [← (key a _ x).2 p', r]⟩
  obtain ⟨g, e⟩ := S.tr ⟨y, m.1⟩
  obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
  obtain ⟨φ, p1, p2⟩ := H g fun x hx => h_step_hyp_61992 x ⟨x.2, (Real.sqrt_le_iff.1 (hq _ _ ▸ hx)).2⟩
  have artin_galois_le_lem_2234 : ball 0 (3 * (S.c * (S.c.exp * τ))) ⊆ S.A '' {z | S.q S.y z < 3 * S.c * S.c.exp * τ} := fun a o =>
    have o' : a ∈ ball 0 1 := ball_subset_ball (by linarith) o
    ⟨_, (S.norm_le_lem_1006 o').trans_lt ((mem_ball_zero_iff.1 o).trans_eq (by ring)), (S.norm_le_fld_2 a o').1⟩
  have mvpoly_poly_eq_lem_1986 := (core_arithmetic_eq_lem_20322 g).2.2 (fun a => φ a / B) (2 * (1 / 12 / ‖B‖)) (((p1.mono artin_galois_le_lem_2234).mul_const B⁻¹).congr fun _ _ =>
      div_eq_mul_inv _ _) fun g' h' => by
    obtain ⟨⟨a, x, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩, matrix_linear_ne_zero_lem_334⟩ := p2 g' (h'.trans_le (mul_le_mul_of_nonneg_right ArtinGaloisNs1956 t0.le))
    rw [core_arithmetic_eq_lem_9548 (g * g')]
    refine matrix_eq_lem_760 ⟨_, a, x, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, rfl⟩ (pow_ne_zero k (J.matrix_linear_ne_zero_of_matrix_lem_2 g' S.y)) ?_
    rintro _ ⟨a, x, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, rfl⟩
    obtain ⟨core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634⟩ := matrix_linear_ne_zero_lem_334 a x witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
    refine ⟨by rw [norm_div, div_le_iff₀ constantZero]; linarith, ?_⟩
    rw [div_mul_eq_mul_div, ← sub_div, norm_div]
    exact div_le_div_of_nonneg_right polynomial_rings_eq_lem_2634 constantZero.le
  have polynomial_rings_eq_lem_4406 := ((p2 1 (by rw [one_smul, S.primeDef]; positivity)).2 a S.y (by rwa [mul_one]) (by rw [S.primeDef]; positivity)).2
  have polynomial_rings_eq_lem_3516 := (J.norm_integral_eq_of_measurable_lem g (f a (g • S.y).1) k).symm.trans_le ((w.IsMvpolyPolyCardExistsPred10 a).2 _ m)
  refine (J.norm_integral_eq_of_measurable_lem g _ k).trans_le ?_
  rw [show IsCardProdExistsPred12 D (1 : MatrixLinearNs74 gp D).1 S.y = 1 from J.mvpoly_poly_eq_lem _, one_pow, mul_one, mul_one, one_smul, S.convex_measure_eq_zero_lem_750] at polynomial_rings_eq_lem_4406
  simp only [Pi.sub_apply]
  beta_reduce at mvpoly_poly_eq_lem_1986
  generalize φ 0 = P, IsCardProdExistsPred12 D g.1 S.y.1 ^ k = m, f a _ = F, u _ = U at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 ⊢
  have polynomial_rings_exists_lem_690 : ‖P / B‖ ≤ 1 := by
    rw [norm_div, div_le_one constantZero]
    linarith [norm_sub_norm_le P (F / m), norm_sub_rev P (F / m)]
  have val_fld_2500 : S.c / S.c.exp ^ 2 ≤ 1 / 8 / ‖B‖ := by
    rw [hB, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right CoreArithmeticNs3744 PolynomialRingsNs1206.le]
  have core_arithmetic_le_lem_4402 : ‖U / m - P / B‖ ≤ 5 / 12 / ‖B‖ := mvpoly_poly_eq_lem_1986.trans ((add_le_add le_rfl (mul_le_mul val_fld_2500
    (add_le_add le_rfl polynomial_rings_exists_lem_690) (by positivity) (by positivity))).trans (le_of_eq (by ring)))
  rw [le_div_iff₀ constantZero, ← norm_mul, sub_mul, div_mul_cancel₀ _ WittSubspaceNs1172, div_mul_eq_mul_div] at core_arithmetic_le_lem_4402
  rw [sub_div]
  linarith [norm_sub_le_norm_sub_add_norm_sub (U * B / m) P (F / m), norm_sub_rev P (F / m)]
theorem abs_sum_eq_lem_10 : IsPolynomialRingsEqPred56 := fun cn matrix_linear_le_lem_368 tr combinatoricsGraphDef_234 gp ha ap hn ke D y t η R c core_arithmetic_le_lem_4224 i h am hη hc =>
  have e := norm_mem_lem (i 0).2.2.2
  convex_measure_eq_lem_7380 cn tr gp (i 0).2.2.2 (matrix_linear_mem_lem_2158 (D := IsCoreArithmeticEqPred2272 (i 0).2.2.2) cn matrix_linear_le_lem_368 tr combinatoricsGraphDef_234 gp ha ap hn ke ⟨fun j => ⟨⟨(i j).1.1, fun x m =>
    e.ge ((i j).1.2 x (e.le m))⟩, (i j).2.1, (i j).2.2.1, e.ge (i j).2.2.2⟩, h⟩ core_arithmetic_le_lem_4224 am hη hc)
end PureShimuraBounds.MatrixLinearNs310
