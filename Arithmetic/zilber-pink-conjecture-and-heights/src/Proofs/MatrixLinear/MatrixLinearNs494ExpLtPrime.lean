import Proofs.PolynomialRings.RCoreArithmeticNs226
import Proofs.MatrixLinear.MatrixLinearNs494MatrixLinearStruct64

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.MatrixLinearNs494
open Matrix Complex PureShimura.PolynomialRingsNs280 PureShimura.H Filter Topology Metric PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
open MvPolynomial (eval)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs908 IsMvpolyPolyNormEqZeroPred polynomial_rings_eq_lem_776 matrix_linear_eventually_lem_124 ConvexMeasureNs2124 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 ConvexMeasureNs104 ArtinGaloisClosureNs IsMatrixLinearExistsPred384 CoreArithmeticNs1746 prime_dvd_of_exp_lem)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
open MatrixLinearNs2372.ComplexAnalyticNs108.G (core_arithmetic_prop_lem_3116 exp_exists_lem)
open MixedShimura (IsSumExistsPred54)

theorem exp_lt_of_prime_lem_2 {W W' : ℝ} {p p' : ℕ → Prop} (l : W ≤ W') (h : ∀ l, l.Prime → p l → p' l) : MatrixLinearNs2764 W p → MatrixLinearNs2764 W' p' :=
  fun ⟨N, a, b, c⟩ => ⟨N, a, b.trans (Real.exp_le_exp.2 l), fun l x y => h l x (c l x y)⟩
theorem exp_lt_lem_28 {W : ℝ} {p : ℕ → Prop} (k : ℕ) : MatrixLinearNs2764 W p → MatrixLinearNs2764 (W + k * k) fun l => k < l ∧ p l := fun ⟨N, a, b, c⟩ =>
  ⟨N * k.factorial, Nat.mul_pos a k.factorial_pos, by
    rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul b (le_trans (by exact_mod_cast k.factorial_le_pow) (pow_le_pow_left₀ k.cast_nonneg
      (by linarith [Real.add_one_le_exp (k : ℝ)]) k)) (by positivity) (by positivity),
    fun l x y => ⟨not_le.1 fun z => y ((x.dvd_factorial.2 z).mul_left _), c l x fun z => y (z.mul_right _)⟩⟩
theorem core_arithmetic_prop_lem_1202 {n l m : ℕ} {G : Type} [Group G] {C : Set (CoreArithmeticNs1920 n ℤ)} {w} (c : w ∈ C) (o : G → CoreArithmeticNs1920 n ℤ) {P : CoreArithmeticNs1920 n ℤ → Prop}
    (h : (∀ γ, Commute (matrix_linear_exists_lem_470 l (o γ)) (matrix_linear_exists_lem_470 l w)) → l ∣ m) (k : ∀ u, ((∀ γ, Commute (matrix_linear_exists_lem_470 l (o γ)) (matrix_linear_exists_lem_470 l u)) → l ∣ m) → P u) : MatrixLinearOneNs2 C l P := by
  by_cases d : l ∣ m
  · exact .inl fun u => k u fun _ => d
  · exact .inr ⟨⨅ γ, LinearMap.eqLocus (LinearMap.mulLeft _ (matrix_linear_exists_lem_470 l (o γ))) (LinearMap.mulRight _ (matrix_linear_exists_lem_470 l (o γ))),
      ⟨w, c, fun z => d (h ((Submodule.mem_iInf _).1 z))⟩, fun u z => k u fun a => absurd ((Submodule.mem_iInf _).2 a) z⟩

theorem mvpoly_poly_eq_lem (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (polyIdealPrimeDef : CardStruct106) (matrix_linear_le_lem_506 : IsComplexAnalyticExistsPred14) (lin_indep_exists_lem : IsMvpolyPolyMemPred) (gp : IsPolynomialRingsIffPred) (artin_galois_le_of_submodule_sum_lem : IsLinIndepExistsPred20) (matrix_linear_eq_lem_13658 : IsPrimeExistsPred86) (mvpolyPolySuppDef_90 : MatrixLinearNs1840) (D : PolynomialRingsNs280) (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (g : CoreArithmeticNs1034) (R : CoreArithmeticInjNs2 D g) (d e : Type) [Fintype d] [Fintype e] h (S : Set (WittSubspaceNs134 g d e)) Γ A a Y, CoreArithmeticNs228 c₀ R h S Γ A a Y →
    ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ), IsComplexAnalyticMemPred8 D U (R.pt false s.2.1) → D.MatrixLinearNs80 U N v →
    ¬ ConvexMeasurePermNs D (R.pt false s.2.1) (Y ^ c) →
    (∀ b, (fun _ => b) ∈ complexAnalyticDef_130 R S → (∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) b) → R.pt true s.2.1 ≠ R.pt false s.2.1 →
      MatrixLinearNs2764 ((Y + K) ^ c) fun l => MatrixLinearOneNs2 {w | IsSumExistsPred54 D (R.pt false s.2.1) v w} l fun w => ∀ v', ArtinGaloisClosureNs K c fun γ : Γ =>
        matrix_linear_exists_lem_470 l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1 * matrix_linear_exists_lem_470 l w = v' * matrix_linear_exists_lem_470 l (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) ∧
    ∀ T : Γ, Eqv D (Real.exp Y) (R.pt false (a.β 0)) (arithmeticAction (R.ρ false T).1 (R.pt false (a.β 0))) → R.ρ false T ≠ 1 →
      MatrixLinearNs2764 ((Y + K) ^ c) fun l => MatrixLinearOneNs2 {w | IsSumExistsPred54 D (R.pt false s.2.1) v w} l fun w =>
        ArtinGaloisClosureNs K c fun γ : Γ => Commute (matrix_linear_exists_lem_470 l (R.ρ false (γ * T * γ⁻¹)).1.1) (matrix_linear_exists_lem_470 l w) := by
  obtain ⟨c₁, matrix_linear_le_lem_506⟩ := matrix_linear_le_lem_506 D
  obtain ⟨c₂, matrix_linear_eq_lem_13658⟩ := matrix_linear_eq_lem_13658 D
  obtain ⟨c₃, fin⟩ := fin artin_galois_le_of_submodule_sum_lem gp D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂
  obtain ⟨c₄, en⟩ := matrix_linear_le_lem_1546 val_fld_3436 val_fld_3346 polyIdealPrimeDef D
  obtain ⟨h_step_hyp_20200, mvpolyPolySuppDef_90⟩ := mvpolyPolySuppDef_90 D c₀
  refine ⟨c₃ + (h_step_hyp_20200 + 1) * c₄, fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp matrix_linear_le_lem_2338 => ?_⟩
  have G := P.tac_step_4 lin_indep_exists_lem
  have hY := P.two
  have ms := complex_analytic_mem_lem_110 (R := R) P.polynomial_rings_iff_lem_290.1 hs
  have core_arithmetic_le_lem_4224 : ¬ ArtinGaloisNs842 (complexAnalyticDef_130 R S) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := mvpolyPolySuppDef_90 g R Γ _ A a Y G hb
    refine matrix_linear_le_lem_2338 (core_arithmetic_le_lem_6308 ?_ (en _ _ (hY.trans (matrix_linear_exists_lem_1464 hY h_step_hyp_20200)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) h_step_hyp_20200.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := exp_exists_lem hY
  have l1 := matrix_linear_exists_lem_1464 e0 c₁
  have sqrtNormIntegralDef := l1.trans (matrix_linear_exists_lem_1464 (e0.trans l1) c₁)
  have core_arithmetic_le_lem_1308 := sqrtNormIntegralDef.trans (matrix_linear_exists_lem_1464 (e0.trans sqrtNormIntegralDef) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((matrix_linear_le_lem_506 y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have IsMvpolyPolyCardExistsPred10 := fun j (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) q n => ((sz _ (m0 j) _ (polynomial_rings_mem_lem_578 γ (m0 j)) q _ sqrtNormIntegralDef n).2 _ γ.2 rfl).imp (combinatorics_graph_le_lem_406 · (up sqrtNormIntegralDef))
    (combinatorics_graph_le_lem_406 · (up sqrtNormIntegralDef))
  have s0 : PolynomialRingsNs1658 (core_arithmetic_le_lem_14 R Γ false) A _ := fun γ m => IsMvpolyPolyCardExistsPred10 false _ (P.eq γ m false) (hb.trans sqrtNormIntegralDef)
  obtain ⟨r1, r2⟩ := matrix_linear_eq_lem_13658 Γ _ _ A _ G.lin_indep_exists_lem G.gen (e0.trans core_arithmetic_le_lem_1308) _ ms U N v (L.abelian_heights_eq_lem_404 ha.1) hp s0 core_arithmetic_le_lem_4224
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (h_step_hyp_20200 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b coreArithmeticDef_2492 q ne => ?_, fun T q ne => ?_⟩
  · have s1 : PolynomialRingsNs1658 (core_arithmetic_le_lem_14 R Γ true) A _ := fun γ m => IsMvpolyPolyCardExistsPred10 true _ (P.eq γ m true) ((sz _ (coreArithmeticDef_2492.2 true) _ (m0 true) (matrix_linear_le_lem_556 (q true)) _ l1
      ((sz _ (m0 false) _ (coreArithmeticDef_2492.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨u, m, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := r1 s1 ⟨b, coreArithmeticDef_2492⟩ ne
    refine exp_lt_of_prime_lem_2 w (fun l p k => core_arithmetic_prop_lem_1202 (G := Γ) linear_recurrence_eq_lem_476 _ (linear_recurrence_eq_lem_320 l p) fun u z v' => core_arithmetic_prop_lem_3116 (fun _ x => x) (Nat.le_add_right _ _)
      (k _ v' fun a => z ?_)) (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.lin_indep_exists_lem.four true) (G.lin_indep_exists_lem.four false) hY (e0.trans core_arithmetic_le_lem_1308) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans core_arithmetic_le_lem_1308)) s1 s0 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500)
    obtain rfl : matrix_linear_exists_lem_470 l u = v' := by simpa using a 1
    exact a
  · have matrixLinearDef_164 := (IsMvpolyPolyCardExistsPred10 false _ q (hb.trans sqrtNormIntegralDef)).1
    obtain ⟨u, m, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := r2 T matrixLinearDef_164 ne
    exact exp_lt_of_prime_lem_2 w (fun l p k => core_arithmetic_prop_lem_1202 (G := Γ) linear_recurrence_eq_lem_476 _ (linear_recurrence_eq_lem_320 l p) fun u z => core_arithmetic_prop_lem_3116 (fun _ x => x) (Nat.le_add_right _ _) (k _ _ z))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.lin_indep_exists_lem.four false) (G.lin_indep_exists_lem.four false) hY (e0.trans core_arithmetic_le_lem_1308) matrixLinearDef_164 s0 s0 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500)

theorem _root_.MixedShimura.R.core_arithmetic_prop_lem_1042 (lv : F.CanonicalHeights) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (polyIdealPrimeDef : CardStruct106) (core_arithmetic_eq_lem_7086 : ComplexAnalyticNs6.MatrixZmodStruct) (bp : MatrixLinearNs2372.ComplexAnalyticNs108.MatrixLinearNs1156) (ind : MatrixLinearNs2372.ComplexAnalyticNs108.ComplexAnalyticStruct) (us : complexAnalyticDef_104)
    (complex_analytic_mem_lem_94 : IsMvpolyPolyExpExistsPred14) (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyExistsPred142) (matrix_linear_le_lem_506 : IsComplexAnalyticExistsPred14) (un : MatrixStruct100) (prod_eq_lem_506 : IsAnalyticExistsPred10) (lin_indep_exists_lem : IsMvpolyPolyMemPred) (gp : IsPolynomialRingsIffPred) (artin_galois_le_of_submodule_sum_lem : IsLinIndepExistsPred20) (ch : PolynomialRingsMapsNs) (mvpolyPolySuppDef_90 : MatrixLinearNs1840) : MixedShimura.R.IsPolynomialRingsEqPred1378 := by
  intro cg D c₀ d _
  obtain ⟨c1, h1⟩ := complex_analytic_eq_lem_560 core_arithmetic_eq_lem_7086 bp ind us complex_analytic_mem_lem_94 matrix_linear_le_of_matrix_lem_2 prod_eq_lem_506 ch D c₀
  obtain ⟨c2, h2⟩ := mvpoly_poly_eq_lem val_fld_3436 val_fld_3346 polyIdealPrimeDef matrix_linear_le_lem_506 lin_indep_exists_lem gp artin_galois_le_of_submodule_sum_lem (matrix_linear_eq_lem_13658 lv matrix_linear_le_lem_506 un artin_galois_le_of_submodule_sum_lem cg) mvpolyPolySuppDef_90 D c₀
  refine ⟨(c1 + 2) * c2 + 5, fun g R e _ X h S Γ hX a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 => ?_⟩
  obtain ⟨r, y, n, β, convex_measure_exists_lem_240, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7
  refine ⟨r, y, n, β, convex_measure_exists_lem_240, T, hP, fun s hs U N v K κ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 => or_iff_not_imp_left.2 fun polynomial_rings_eq_of_mvpoly_poly_lem_560 => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have val_fld_3716 : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ val_fld_3716 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ val_fld_3716 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 5 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.matrix_linear_eq_lem_120 fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (matrix_linear_iff_lem_200 α mvpoly_poly_eq_lem_1986)
    (Ab.matrix_linear_eq_lem_64 (polynomial_rings_eq_lem_90 α) polynomial_rings_eq_lem_4406) fun k => polynomial_rings_eq_of_mvpoly_poly_lem_560 (core_arithmetic_le_lem_6308 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (matrix_linear_eq_lem_4446 α.1 (R.pt false s.2.1) ▸ complex_analytic_eq_lem_882 α⁻¹ k))
  have artin_galois_le_lem_2990 : ∀ i z, arithmeticAction (α * (κ i)⁻¹).1 (arithmeticAction (κ i).1 z) = arithmeticAction α.1 z := fun i z => (core_arithmetic_eq_lem_24950 _ _ _).trans (congrArg _ (matrix_linear_eq_lem_4446 _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, MatrixLinearNs2764 ((X ^ c1 + K) ^ c2) fun l => (∃ b, MatrixLinearNs2860 D (fun u => R.pt false (β i u).1) b ∧
      MatrixLinearNs2860 D (fun u => R.pt true (β i u).1) (arithmeticAction (κ i).1 b)) → R.pt true s.2.1 ≠ arithmeticAction (κ i).1 (R.pt false s.2.1) →
      MatrixLinearOneNs2 {w | IsSumExistsPred54 D (R.pt false s.2.1) v w} l fun w =>
        ∀ v', ArtinGaloisClosureNs K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (matrix_linear_exists_lem_470 l w) v' (κ i) (T i) γ true := fun i => by
    refine MatrixLinearNs2764.core_arithmetic_eq_lem_240 p0 fun ⟨b, l1, sqrtNormIntegralDef⟩ => MatrixLinearNs2764.core_arithmetic_eq_lem_240 p0 fun ne => MatrixLinearNs2764.mono le_rfl (fun l => abs_prop_lem_50 α fun w k v' => ?_)
      ((H i).1 (arithmeticAction α.1 b) ?_ ?_ fun z => ne ?_)
    · refine core_arithmetic_prop_lem_3116 (fun γ q => ?_) cc (k (matrix_linear_exists_lem_470 l (α * (κ i)⁻¹).1.1 * v' * matrix_linear_exists_lem_470 l (α * (κ i)⁻¹).1⁻¹.1))
      have := polynomial_rings_eq_of_zmod_lem l α (α * (κ i)⁻¹) (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) q
      rw [show α * (κ i)⁻¹ * (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) * α⁻¹ = α * (κ i)⁻¹ * R.ρ true γ * (α * (κ i)⁻¹)⁻¹ *
        (α * R.ρ false γ * α⁻¹)⁻¹ by group] at this
      exact this
    · have matrix_linear_le_lem_368 : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, Continuous (arithmeticAction γ.1) := fun γ => (L.artinGaloisDef_1108 ℝ γ.1).mulVecLin.continuous_of_finiteDimensional
      refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun (t : ℝ) j => arithmeticAction (cond j (α * (κ i)⁻¹) α).1 (R.pt j (β i (t * I)).1))
        (tendsto_pi_nhds.2 fun j => ?_) ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
        ⟨_, (hP.matrix_linear_le_of_matrix_lem_2 i).2 (t * I) (by simpa [MatrixLinearNs4] using ht), rfl⟩), fun _ => polynomial_rings_mem_lem_578 α l1.1⟩
      cases j
      · exact ((matrix_linear_le_lem_368 α).tendsto _).comp l1.2
      · have := ((matrix_linear_le_lem_368 (α * (κ i)⁻¹)).tendsto _).comp sqrtNormIntegralDef.2
        rw [artin_galois_le_lem_2990] at this
        exact this
    · rintro (_ | _)
      · exact complex_analytic_eq_lem_864 α ((hE i false).2 b l1)
      · have := complex_analytic_eq_lem_864 (α * (κ i)⁻¹) ((hE i true).2 _ sqrtNormIntegralDef)
        rw [artin_galois_le_lem_2990] at this
        exact this
    · exact (matrix_linear_eq_lem_4446 (α * (κ i)⁻¹).1 _).symm.trans ((congrArg _ (Eq.trans z (artin_galois_le_lem_2990 i _).symm)).trans (matrix_linear_eq_lem_4446 _ _))
  have A2 : ∀ i, MatrixLinearNs2764 ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 → MatrixLinearOneNs2 {w | IsSumExistsPred54 D (R.pt false s.2.1) v w} l fun w =>
      ∀ v', ArtinGaloisClosureNs K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (matrix_linear_exists_lem_470 l w) v' (κ i) (T i) γ false := fun i => by
    refine MatrixLinearNs2764.core_arithmetic_eq_lem_240 p0 fun ne => MatrixLinearNs2764.mono le_rfl (fun l => abs_prop_lem_50 α fun w k _ => core_arithmetic_prop_lem_3116 (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (complex_analytic_eq_lem_398 α _ _)).mpr (complex_analytic_eq_lem_864 α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := polynomial_rings_eq_of_zmod_lem l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← matrix_eq_lem_990 l α.1.1, ← matrix_eq_lem_990 l (α.1.1 * w)] at this
    exact this
  refine exp_lt_of_prime_lem_2 ?_ (fun l p k => ?_) (exp_lt_lem_28 (n + n) (prime_dvd_of_exp_lem _ _ A1 A2))
  · have := hP.card
    have e1 : (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) ^ 3 * ((X + K) ^ (c1 + 2)) ^ c2) := by
      have : 2 ≤ (X + K) ^ 3 := le_trans (by linarith) (le_self_pow₀ val_fld_3716 three_ne_zero)
      gcongr; linarith
    have e2 : ((n + n : ℕ) : ℝ) ≤ (X + K) ^ 2 := by push_cast; nlinarith
    have matrix_linear_eq_lem_9940 := le_mul_of_one_le_right (a := (X + K) ^ 2 * (X + K) ^ 2) (by positivity) (one_le_pow₀ (n := c2) (one_le_pow₀ (n := c1 + 2) val_fld_3716))
    calc _ ≤ 2 * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by
          linarith [mul_le_mul e2 e2 (by positivity) (by positivity)]
      _ ≤ (X + K) * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr; linarith
      _ = _ := by rw [← pow_mul]; ring
  · obtain ⟨w, m, z⟩ := artin_galois_exists_lem_6 (ι := Fin n ⊕ Fin n) (P := Sum.elim _ _) p (by simpa using k.1)
      (Sum.forall.2 ⟨fun i => abs_eq_lem_962 fun a => abs_eq_lem_962 ((k.2 i).1 a), fun i => abs_eq_lem_962 (k.2 i).2⟩)
    exact ⟨w, m, fun i v' => ⟨fun a b => z (.inl i) a b v', fun a => z (.inr i) a v'⟩⟩

end PureShimura.MatrixLinearNs1216.MatrixLinearNs494
