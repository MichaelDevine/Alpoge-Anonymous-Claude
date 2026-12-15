import Proofs.MatrixLinear.APolynomialRingsNorm

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.A
open Matrix Filter Topology IsUltrametricDist PureShimura.L PureShimura.E.MatrixLinearNs1720 Module
open NormedSpace (exp)
open E (core_arithmetic_eq_lem_218 CoreArithmeticNs1252 ArtinGaloisNs2082)
open PolynomialRingsNs606 (CoreArithmeticNs2466 IsSubmodulePrimeCoprimeExistsPred)
open E.MatrixLinearNs1604 (mvpolyPolySumDef)
variable {l : ℕ} [Fact l.Prime] {D : PolynomialRingsNs280} {π π' : CoreArithmeticNs1920 D.n ℚ}

theorem matrix_linear_prop_of_coprime_norm_lem (r : MatrixLinearNs100 D.L π π') (mk : PolynomialRingsNs526 D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X)
    (ny : ad D.L ℝ y * coeff_deg_sum_mem_lem ℝ π = coeff_deg_sum_mem_lem ℝ π * ad D.L ℝ y) {s s' : CoreArithmeticNs1920 D.n ℚ_[l]} (i : s * s' = 1)
    (as : OptimalSubvarieties D.L (coeff_deg_sum_mem_lem ℚ_[l] π) (coeff_deg_sum_mem_lem ℚ_[l] π') s) {a : IsPolynomialRingsEqPred490 D.n ℚ_[l]} (matrix_eq_lem_2602 : a ∈ LinearMap.range (coeff_deg_sum_mem_lem ℚ_[l] π).mulVecLin) (sum_le_lem_288 : ‖a‖ ≤ 1)
    (h : ∀ b ∈ LinearMap.range (coeff_deg_sum_mem_lem ℚ_[l] π).mulVecLin, (ad D.L ℚ_[l] a *ᵥ ad D.L ℚ_[l] a *ᵥ b = 0 → ad D.L ℚ_[l] a *ᵥ b = 0) ∧
      (ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧ ∀ b' ∈ LinearMap.range (coeff_deg_sum_mem_lem ℚ_[l] π).mulVecLin, ad D.L ℚ_[l] a *ᵥ b' = 0 →
        ad D.L ℚ_[l] b *ᵥ b' = 0)) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ CoreArithmeticNs1252 D l M, ∃ (j : ℕ) (v v' w : CoreArithmeticNs1920 D.n ℚ_[l]), 0 < j ∧ v * v' = 1 ∧ OptimalSubvarieties D.L (coeff_deg_sum_mem_lem ℚ_[l] π) (coeff_deg_sum_mem_lem ℚ_[l] π') v ∧ ‖v - 1‖ < ε ∧
      OptimalSubvarieties D.L (coeff_deg_sum_mem_lem ℚ_[l] π) (coeff_deg_sum_mem_lem ℚ_[l] π') w ∧ ‖w - 1‖ < ε ∧ coeff_deg_sum_mem_lem ℚ_[l] τ = v * s ^ j * v' * w := by
  have matrix_linear_iff_lem_120 := r.map ℚ_[l]
  obtain ⟨b, mvpoly_poly_eq_lem_1986, dec⟩ := prime_exists_of_computable_lem (matrix_linear_iff_lem_120.sum_eq_lem_6 a matrix_eq_lem_2602) fun x m => (h x m).1
  have mvpolyPolyDef_720 : ∀ (K : Type) [Field K] (P P' : CoreArithmeticNs1920 D.n K), MatrixLinearNs100 D.L P P' → (matrix_linear_mem_lem_2370 D.L K).det ≠ 0 → ∀ x,
      ad D.L K ((P + P' * (1 - P)) *ᵥ x) * P = P * ad D.L K ((P + P' * (1 - P)) *ᵥ x) := fun K _ P P' r u x => by
    rw [add_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_7480, add_mul, mul_add, r.sub, (r.core_arithmetic_le_lem_4224 u _).1, (r.core_arithmetic_le_lem_4224 u _).2]
  let V : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ) := (PolynomialRingsNs1822 (coeff_deg_sum_mem_lem ℝ π) 0).toSubmodule.comap (matrixDef_478 D.L ℝ)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = π + π' * (1 - π) := ⟨_, rfl⟩
  have h_step_hyp_55546 : coeff_deg_sum_mem_lem ℝ Θ = coeff_deg_sum_mem_lem ℝ π + coeff_deg_sum_mem_lem ℝ π' * (1 - coeff_deg_sum_mem_lem ℝ π) := by rw [hΘ, map_add, map_mul, map_sub, map_one]
  have ty : coeff_deg_sum_mem_lem ℝ Θ *ᵥ y = y := by
    rw [h_step_hyp_55546, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, (r.map ℝ).prop_fld_1056 _ ((r.map ℝ).arithmeticAction ny), add_sub_cancel]
  have linear_recurrence_eq_lem_486 : Continuous fun t : IsPolynomialRingsEqPred490 D.n ℝ => coeff_deg_sum_mem_lem ℝ Θ *ᵥ t := continuous_const.matrix_mulVec continuous_id
  have linear_recurrence_eq_lem_476 := (linear_recurrence_eq_lem_486.subtype_mk (p := (· ∈ V)) fun t => ⟨h_step_hyp_55546 ▸ mvpolyPolyDef_720 ℝ _ _ (r.map ℝ) (det_ne_zero_lem_14 D.mem) t, mul_zero _⟩).tendsto' y
    ⟨y, ny, mul_zero _⟩ (Subtype.ext ty)
  have linear_recurrence_eq_lem_500 : Tendsto (fun t => ‖coeff_deg_sum_mem_lem ℚ_[l] π *ᵥ t - a‖) (𝓝 a) (𝓝 0) :=
    ((continuous_const.matrix_mulVec continuous_id).sub continuous_const).norm.tendsto' a 0
      (norm_eq_zero.2 (sub_eq_zero.2 (matrix_linear_iff_lem_120.convex_measure_mem_lem_12.1 matrix_eq_lem_2602)))
  obtain ⟨t, ⟨⟨x, -, hx, IsCombinatoricsGraphLePred60, core_arithmetic_eq_lem_9912⟩, pd⟩, d1, d2⟩ := core_arithmetic_eq_lem_20546 ((linear_recurrence_eq_lem_476.eventually (matrix_linear_exists_of_submodule_lem_38 (V := V) hy (fun x a z b => by
      show ad D.L ℝ (ad D.L ℝ x *ᵥ z) ∈ PolynomialRingsNs1822 _ _
      rw [matrix_linear_eq_lem_4996]; exact sub_mem ((PolynomialRingsNs1822 (coeff_deg_sum_mem_lem ℝ π) 0).mul_mem' a b) ((PolynomialRingsNs1822 (coeff_deg_sum_mem_lem ℝ π) 0).mul_mem' b a)) _ univ_mem)).and
      ((linear_recurrence_eq_lem_486.tendsto' y y ty).eventually (cont_eventually_lem_22 (connectedComponentIn_subset _ _ hy))))
    (((linear_recurrence_eq_lem_500.const_mul (b ^ 4)).eventually (gt_mem_nhds ((mul_zero _).trans_lt (pow_pos (abelianHeightsDef_526 (l := l)) 3)))).and
      ((linear_recurrence_eq_lem_500.const_mul b).eventually (gt_mem_nhds ((mul_zero _).trans_lt e))))
  simp only [matrix_linear_eq_lem_3606] at core_arithmetic_eq_lem_9912 pd
  obtain ⟨v, ⟨core_arithmetic_eq_lem_15176, ev⟩, val_iff_lem_160⟩ := norm_exists_lem_10 matrix_eq_lem_2602 ⟨_, rfl⟩ matrix_linear_iff_lem_120.sum_eq_lem_6 mvpoly_poly_eq_lem_1986 sum_le_lem_288 (fun x m z m' => ((h x m.1).2 m.2).2 z m'.1 m'.2) dec d1.le
  obtain ⟨v', core_arithmetic_iff_lem_206, -⟩ := norm_exists_lem_28 core_arithmetic_eq_lem_15176
  have IsIntegralExistsPred := matrix_linear_eq_lem_7918 core_arithmetic_eq_lem_15176 fun x m => matrix_linear_iff_lem_120.lin_indep_eq_of_matrix_lem (matrix_linear_iff_lem_120.convex_measure_mem_lem_12.1 m)
  have convexMeasureDef_82 := mul_eq_one_comm.1 core_arithmetic_iff_lem_206
  have mvpoly_poly_eq_lem_1152 := hΘ ▸ mvpolyPolyDef_720 ℚ _ _ r (det_ne_zero_lem_14 D.mem) t
  have matrix_le_lem_204 : ∀ z, coeff_deg_sum_mem_lem ℚ_[l] π *ᵥ z = z → (ad D.L ℚ_[l] fun i => ((Θ *ᵥ t) i : ℚ_[l])) *ᵥ z = 0 →
      ∃ u ∈ LinearMap.range (coeff_deg_sum_mem_lem ℚ_[l] π).mulVecLin ⊓ tensorKronecker D.L a, v *ᵥ u = z := fun z m hz => ev.ge ⟨matrix_linear_iff_lem_120.convex_measure_mem_lem_12.2 m, by
    rwa [← matrix_linear_iff_lem_120.act' (by rw [← matrix_linear_eq_lem_528, ← map_mul, mvpoly_poly_eq_lem_1152, map_mul]) m, matrix_linear_eq_lem_3606, mulVec_mulVec, hΘ, mul_add, ← mul_assoc, r.o, zero_mul, add_zero,
      r.id, ← matrix_linear_eq_lem_3606] at hz⟩
  obtain ⟨τ, h_mem_hyp_4218, j, w, ideal_zmod_eventually_lem, matrix_linear_iff_lem_906, abs_lt_lem_58, h_step_hyp_22512⟩ := matrix_linear_prop_of_coprime_lem_8 r mk M0 c hx mvpoly_poly_eq_lem_1152 IsCombinatoricsGraphLePred60.1 core_arithmetic_eq_lem_9912 pd (s := v * s * v') (s' := v * s' * v')
    (by rw [mul_assoc, mul_assoc v s', ← mul_assoc v', convexMeasureDef_82, one_mul, mul_assoc, ← mul_assoc s, i, one_mul, core_arithmetic_iff_lem_206])
    ((IsIntegralExistsPred.mul as).mul (IsIntegralExistsPred.core_arithmetic_eq_lem_90 core_arithmetic_iff_lem_206)) (fun z m hz => by
      obtain ⟨u, mu, rfl⟩ := matrix_le_lem_204 z m hz
      refine ⟨by rw [mulVec_mulVec, mul_assoc, convexMeasureDef_82, mul_one, ← mulVec_mulVec, ((h u mu.1).2 mu.2).1], fun z' m' hz' => ?_⟩
      obtain ⟨u', mu', rfl⟩ := matrix_le_lem_204 z' m' hz'
      rw [← core_arithmetic_eq_lem_15176.1.matrix_linear_le_of_matrix_lem_2, ((h u mu.1).2 mu.2).2 u' mu'.1 mu'.2, mulVec_zero]) e
  exact ⟨τ, h_mem_hyp_4218, j, v, v', w, ideal_zmod_eventually_lem, core_arithmetic_iff_lem_206, IsIntegralExistsPred, val_iff_lem_160.trans_lt d2, matrix_linear_iff_lem_906, abs_lt_lem_58, by rw [h_step_hyp_22512, core_arithmetic_eq_lem_21700 core_arithmetic_iff_lem_206 convexMeasureDef_82]⟩

omit [Fact l.Prime] in
theorem submodule_iff_lem_42 {K : Type} [Field K] [CharZero K] {U : MatrixLinearNs1520 D.n} (h : ∀ x, x ∈ U ↔ π *ᵥ x = x) {z : IsPolynomialRingsEqPred490 D.n K} :
    z ∈ Submodule.span K ((fun (x : IsPolynomialRingsEqPred490 D.n ℚ) i => (x i : K)) '' (U : Set _)) ↔ coeff_deg_sum_mem_lem K π *ᵥ z = z :=
  ⟨fun m => (Submodule.span_le (p := LinearMap.eqLocus (coeff_deg_sum_mem_lem K π).mulVecLin LinearMap.id)).2 (by
    rintro _ ⟨x, m, rfl⟩; exact (matrix_linear_eq_lem_3606 π x).trans (by rw [(h x).1 m]; rfl)) m,
    fun e => matrix_linear_mem_of_submodule_lem_112.2 fun φ => (h _).2 (by rw [← matrix_linear_eq_lem_3664, e])⟩

omit [Fact l.Prime] in
theorem matrix_linear_eq_lem_3932 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (IsMvpolyPolyCardExistsPred10 : IsSubmoduleAbsIffPred8) (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) : IsSubmodulePrimeCoprimeExistsPred := by
  intro D U y l _ M Z₀ ht M0 c mZ h_step_hyp_39412 ε₀ e₀
  have p0 := (Fact.out : l.Prime).pos
  obtain ⟨π, π', r, mU, polynomialRingsDef_1172⟩ := mvpoly_poly_eq_zero_lem_122 core_arithmetic_le_lem_6338 val_fld_3346 ht
  have matrix_linear_iff_lem_120 := r.map ℚ_[l]
  have ny := (r.map ℝ).matrix_linear_prop_lem_2132 (det_ne_zero_lem_14 D.mem) (y := y) fun x => (submodule_iff_lem_42 mU).1 (matrix_linear_mem_of_submodule_lem_232 ht.1.2.2 _ ((submodule_iff_lem_42 mU).2 ((r.map ℝ).pp x)))
  obtain ⟨C, hC⟩ : ∃ C : Submonoid (CoreArithmeticNs1920 D.n ℚ_[l]), ∀ g, g ∈ C ↔
      g ∈ closure (witt_subspace_eq_lem_2366 D.L (coeff_deg_sum_mem_lem ℚ_[l] π) (coeff_deg_sum_mem_lem ℚ_[l] π') (subsetEqualIndicator l D M) : Set (CoreArithmeticNs1920 D.n ℚ_[l])) :=
    ⟨(witt_subspace_eq_lem_2366 D.L _ _ (subsetEqualIndicator l D M)).topologicalClosure, fun _ => Iff.rfl⟩
  obtain ⟨ε, e, e1, matrix_linear_lt_lem_188⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, OptimalSubvarieties D.L (coeff_deg_sum_mem_lem ℚ_[l] π) (coeff_deg_sum_mem_lem ℚ_[l] π') g → ‖g - 1‖ < ε → g ∈ C := by
    obtain ⟨ε, e, H⟩ := norm_exists_of_submodule_abs_lem (l := l) r M0 fun x m => IsMvpolyPolyCardExistsPred10 D U y π π' ht r mU polynomialRingsDef_1172 x ((mU x).2 m)
    refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 (Metric.mem_closure_iff.2 fun ε' e' => ?_)⟩
    obtain ⟨g', ⟨_, ⟨γ, m, rfl⟩, k⟩, d'⟩ := H g a (d.le.trans (min_le_left _ _)) ε' e'
    exact ⟨g', ⟨_, ⟨_, matrix_linear_mem_lem_1630 p0 m, (E.MatrixLinearNs1604.matrix_eventually_lem_2 γ).symm⟩, k⟩, by rwa [dist_comm, dist_eq_norm]⟩
  have h_step_hyp_36074 : ∀ g g', OptimalSubvarieties D.L (coeff_deg_sum_mem_lem ℚ_[l] π) (coeff_deg_sum_mem_lem ℚ_[l] π') g → ‖g - 1‖ < ε → g * g' = 1 → g' ∈ C := fun g g' a d i => by
    obtain ⟨_, i', -, n'⟩ := core_arithmetic_prop_lem_1014 (d.trans_le e1)
    rw [← left_inv_eq_right_inv (mul_eq_one_comm.1 i) i'] at n'
    refine matrix_linear_lt_lem_188 g' (a.core_arithmetic_eq_lem_90 i) ?_
    rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
    exact (norm_sum_eq_lem_28 n' _).trans_lt d
  have main : ∀ Z, coeff_deg_sum_mem_lem ℚ_[l] π *ᵥ Z = Z → IsNilpotent (ad D.L ℚ_[l] Z) → IsNilpotent.exp (ad D.L ℚ_[l] Z) ∈ C := fun Z mZ nil => by
    obtain ⟨h, li, t, IsConvexMeasureExistsPred82⟩ := submoduleDef_10 D.mem matrix_linear_iff_lem_120 mZ nil
    obtain ⟨a, matrix_eq_lem_2602, ha⟩ := matrix_linear_exists_lem_454 matrix_linear_iff_lem_120.sum_eq_lem_6 (fun y m k => matrix_linear_iff_of_det_lem (det_ne_zero_lem_14 D.mem) fun x => by
      rw [← matrix_linear_iff_lem_120.convex_measure_mem_lem_12.1 m, ← matrix_linear_iff_lem_120.matrixLinearDef_2, matrix_linear_eq_lem_2948]; exact k _ ⟨_, rfl⟩) (h := coeff_deg_sum_mem_lem ℚ_[l] π *ᵥ h) ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := (matrixLinearDef_60 (l := l) ‖a‖ one_pos).exists
    have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k convexMeasureDef_642
    have core_arithmetic_ne_zero_lem_632 : ∀ (j : ℕ) b, coeff_deg_sum_mem_lem ℚ_[l] π *ᵥ b = b → ad D.L ℚ_[l] (coeff_deg_sum_mem_lem ℚ_[l] π *ᵥ h) ^ j *ᵥ b = ad D.L ℚ_[l] h ^ j *ᵥ b := fun j => by
      induction j with
      | zero => simp
      | succ j ih => intro b m; rw [pow_succ, pow_succ, ← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_iff_lem_120.act' li.1 m, ih _ (matrix_linear_iff_lem_120.matrix_linear_le_of_matrix_lem_2 li.1 m)]
    have artinGaloisDef_260 : ∀ (s : CoreArithmeticNs1920 D.n ℚ_[l]) (u : ℚ_[l]), MatrixLinearNs2814 D.L s → (∀ k, ∀ w ∈ ConvexMeasureNs1494 (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
        OptimalSubvarieties D.L (coeff_deg_sum_mem_lem ℚ_[l] π) (coeff_deg_sum_mem_lem ℚ_[l] π') s := fun s u as hs => ⟨as, matrix_linear_eq_lem_8432 t fun k w m => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hs k w m, mulVec_smul]
      exact hs k _ (coeff_iff_lem_68.2 (by rw [mulVec_mulVec, li.1, ← mulVec_mulVec, coeff_iff_lem_68.1 m, mulVec_smul])), ext_iff_mulVec.2 fun x => by
      rw [← mulVec_mulVec, hs 0 _ (coeff_iff_lem_68.2 (by rw [mulVec_mulVec, li.2]; simp)), zpow_zero, one_smul]⟩
    obtain ⟨s, as, hs⟩ := matrix_linear_mem_lem_92 t (convexMeasureDef_642 (l := l))
    obtain ⟨s', artin_galois_eq_lem_592, hs'⟩ := matrix_linear_mem_lem_92 t (inv_ne_zero (convexMeasureDef_642 (l := l)))
    have i : s * s' = 1 := matrix_linear_eq_lem_8432 t fun k w m => by
      rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ convexMeasureDef_642, _root_.one_zpow,
        one_smul, one_mulVec]
    have tensorPower : ∀ (s s' : CoreArithmeticNs1920 D.n ℚ_[l]) (u : ℚ_[l]), s * s' = 1 → MatrixLinearNs2814 D.L s → (∀ k, ∀ w ∈ ConvexMeasureNs1494 (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
        ∃ j, 0 < j ∧ s ^ j ∈ C := fun s s' u i as hs => by
      obtain ⟨τ, m, j, v, v', w, ideal_zmod_eventually_lem, core_arithmetic_iff_lem_206, IsIntegralExistsPred, val_iff_lem_160, matrix_linear_iff_lem_906, abs_lt_lem_58, e2⟩ := matrix_linear_prop_of_coprime_norm_lem r (R.core_arithmetic_exists_lem_600 matrix_linear_exists_lem_470 sqrtNormIntegralDef _) M0 c ht.1.1 ny i (artinGaloisDef_260 s u as hs)
        (Submodule.smul_mem _ ((l : ℚ_[l]) ^ k) matrix_eq_lem_2602) (by rw [norm_smul, norm_pow]; exact hk.le) (fun b coreArithmeticDef_2492 => by
          simp only [matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, smul_eq_zero_iff_right t0]
          refine ⟨(ha b coreArithmeticDef_2492).1, fun z => ⟨?_, ((ha b coreArithmeticDef_2492).2 z).2⟩⟩
          obtain ⟨j, hj⟩ := ((ha b coreArithmeticDef_2492).2 z).1
          rw [hs 0 b (matrix_linear_mem_lem_1260 t j (core_arithmetic_ne_zero_lem_632 j b (matrix_linear_iff_lem_120.convex_measure_mem_lem_12.1 coreArithmeticDef_2492) ▸ hj)), zpow_zero, one_smul]) e
      obtain ⟨w', IsSumEqZeroPred24, -⟩ := core_arithmetic_prop_lem_1014 (abs_lt_lem_58.trans_le e1)
      have := C.mul_mem (h_step_hyp_36074 v v' IsIntegralExistsPred val_iff_lem_160 core_arithmetic_iff_lem_206) (C.mul_mem (C.mul_mem ((hC _).2 (subset_closure ⟨_, ⟨τ, m, rfl⟩,
        e2 ▸ ((IsIntegralExistsPred.mul ((artinGaloisDef_260 s u as hs).pow j)).mul (IsIntegralExistsPred.core_arithmetic_eq_lem_90 core_arithmetic_iff_lem_206)).mul matrix_linear_iff_lem_906, 1, MatrixLinearNs332.mvpoly_poly_eq_lem, (mul_one _).symm⟩)) (h_step_hyp_36074 w w' matrix_linear_iff_lem_906 abs_lt_lem_58 IsSumEqZeroPred24))
        (matrix_linear_lt_lem_188 v IsIntegralExistsPred val_iff_lem_160))
      rw [e2, mul_assoc _ w, IsSumEqZeroPred24, mul_one, mul_assoc _ v', mul_eq_one_comm.1 core_arithmetic_iff_lem_206, mul_one, ← mul_assoc, mul_eq_one_comm.1 core_arithmetic_iff_lem_206,
        one_mul] at this
      exact ⟨j, ideal_zmod_eventually_lem, this⟩
    obtain ⟨j, ideal_zmod_eventually_lem, matrix_linear_mem_of_norm_lem_8⟩ := tensorPower s s' _ i as hs
    obtain ⟨j', h_step_hyp_140, h_step_hyp_19828⟩ := tensorPower s' s _ (mul_eq_one_comm.1 i) artin_galois_eq_lem_592 hs'
    have e2 : ∀ i : ℕ, s ^ i *ᵥ Z = (l : ℚ_[l]) ^ (2 * i) • Z := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ s, ← mulVec_mulVec, hs 2 Z IsConvexMeasureExistsPred82, mulVec_smul, ih, smul_smul, zpow_ofNat, ← pow_add, add_comm, mul_add]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (matrixLinearDef_60 (l := l) ‖Z‖ (lt_min e (pow_pos (abelianHeightsDef_526 (l := l)) 2)))
    have d := hN (2 * (j * j' * N)) ((Nat.le_mul_of_pos_left N (mul_pos ideal_zmod_eventually_lem h_step_hyp_140)).trans (Nat.le_mul_of_pos_left _ two_pos))
    rw [← norm_pow, ← norm_smul, ← e2] at d
    obtain ⟨h1, h2, -⟩ := norm_exists_lem_184 (L := D.L) (matrix_linear_iff_lem_120.convex_measure_mem_lem_12.2 (by rw [e2, mulVec_smul, mZ])) (d.le.trans (min_le_right _ _))
    have m1 := matrix_linear_lt_lem_188 _ (matrix_linear_eq_lem_7918 h1 fun x m => matrix_linear_iff_lem_120.lin_indep_eq_of_matrix_lem (matrix_linear_iff_lem_120.convex_measure_mem_lem_12.1 m)) (h2.trans_lt (d.trans_le (min_le_left _ _)))
    have integrable_deriv_eq_of_cont_lem := pow_mul_pow_eq_one (j * j' * N) i
    rw [(abs_eq_lem_54 as _).matrix_linear_eq_lem_11628 integrable_deriv_eq_of_cont_lem, matrix_linear_eq_lem_10852 nil integrable_deriv_eq_of_cont_lem] at m1
    have log_sum_prod_exists_lem := C.pow_mem matrix_linear_mem_of_norm_lem_8 (j' * N)
    have abelian_heights_eq_lem_2914 := C.pow_mem h_step_hyp_19828 (j * N)
    rw [← pow_mul, ← mul_assoc] at log_sum_prod_exists_lem abelian_heights_eq_lem_2914
    rw [mul_comm j'] at abelian_heights_eq_lem_2914
    have := C.mul_mem abelian_heights_eq_lem_2914 (C.mul_mem m1 log_sum_prod_exists_lem)
    rwa [mul_assoc _ (s' ^ _), mul_eq_one_comm.1 integrable_deriv_eq_of_cont_lem, mul_one, ← mul_assoc, mul_eq_one_comm.1 integrable_deriv_eq_of_cont_lem, one_mul] at this
  obtain ⟨N, hN⟩ := (matrixLinearDef_60 (l := l) ‖IsNilpotent.exp (ad D.L ℚ_[l] Z₀)‖ e₀).exists
  obtain ⟨Z, rfl⟩ : ∃ Z, Z₀ = (l : ℚ_[l]) ^ N • Z := ⟨_, (smul_inv_smul₀ (pow_ne_zero N convexMeasureDef_642) _).symm⟩
  have nil : IsNilpotent (ad D.L ℚ_[l] Z) := by
    have := h_step_hyp_39412.smul ((l : ℚ_[l]) ^ N)⁻¹
    rwa [matrix_linear_eq_zero_lem_1314, inv_smul_smul₀ (pow_ne_zero N convexMeasureDef_642)] at this
  have tensor_liouville_eq_lem : ∀ m : ℕ, IsNilpotent.exp (ad D.L ℚ_[l] Z) ^ m = IsNilpotent.exp (ad D.L ℚ_[l] ((m : ℚ_[l]) • Z)) := fun m => by
    rw [matrix_linear_eq_zero_lem_1314]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Nat.cast_succ, add_smul, one_smul, IsNilpotent.exp_add_of_commute ((Commute.refl _).smul_left _)
        (nil.smul _) nil]
  rw [← Nat.cast_pow, ← tensor_liouville_eq_lem] at hN ⊢
  obtain ⟨_, d, _, ⟨α, m, rfl⟩, a, ζ, z, rfl⟩ := mem_closure_iff_nhds.1 ((hC _).1 (main Z (smul_right_injective _ (pow_ne_zero N (convexMeasureDef_642 (l := l)))
    ((mulVec_smul _ _ _).symm.trans ((submodule_iff_lem_42 mU).1 mZ))) nil)) _ (Metric.tendsto_nhds.1 ((continuous_pow (l ^ N)).tendsto _) ε₀ e₀)
  obtain ⟨-, ζ', z', i⟩ := z.core_arithmetic_eq_lem_90
  obtain ⟨β, coreArithmeticDef_504, eβ⟩ := (subsetEqualIndicator l D M).pow_mem ⟨α, m, rfl⟩ (l ^ N)
  have h_step_hyp_20704 := eβ ▸ a.pow (l ^ N)
  have inj : Function.Injective (coeff_deg_sum_mem_lem (n := D.n) ℚ_[l]) := Matrix.map_injective Rat.cast_injective
  have mvpoly_poly_eq_lem_1986 : β * π = π * β := inj (by rw [map_mul, map_mul, h_step_hyp_20704.2.1])
  have polynomial_rings_eq_lem_4406 : β * π' = π' := inj (by rw [map_mul, h_step_hyp_20704.2.2])
  obtain ⟨-, β', -, h_step_hyp_13022, -⟩ := (core_arithmetic_iff_lem_988 p0).1 coreArithmeticDef_504
  refine ⟨β, coreArithmeticDef_504, fun x k => by rw [← (polynomialRingsDef_1172 x).1 k, mulVec_mulVec, polynomial_rings_eq_lem_4406], Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨x, k, rfl⟩
    exact (mU _).2 (by rw [mulVecLin_apply, mulVec_mulVec, ← mvpoly_poly_eq_lem_1986, ← mulVec_mulVec, (mU x).1 k])) (finrank_eq_lem_206 fun x _ k => by
      rw [← one_mulVec x, ← mul_eq_one_comm.1 h_step_hyp_13022, ← mulVec_mulVec, k, mulVec_zero]), (matrix_norm_iff_lem e₀).1 ?_⟩
  rw [Set.mem_setOf_eq, dist_eq_norm, Commute.mul_pow (z.2.2 _ a), eβ] at d
  generalize IsNilpotent.exp (ad D.L ℚ_[l] Z) ^ l ^ N = G at d hN
  rw [show core_arithmetic_eq_lem_218 β - G = (coeff_deg_sum_mem_lem ℚ_[l] β * ζ ^ l ^ N - G) * ζ' ^ l ^ N + G * (ζ' ^ l ^ N - 1) by
    rw [sub_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one, mul_sub, mul_one, sub_add_sub_cancel]; rfl]
  refine (norm_add_le_max _ _).trans_lt (max_lt ((norm_sum_eq_lem_28 (pow_mem (S := core_arithmetic_mem_lem_4 D.n l) z'.core_arithmetic_eq_lem_90.1 _) _).trans_lt d)
    ((norm_mul_le _ _).trans_lt (lt_of_le_of_lt ?_ hN)))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_le_lem_628 z'.2.1 N).trans (pow_le_pow_of_le_one abelianHeightsDef_526.le matrixDef_4.le N.le_succ)) (norm_nonneg _)

end PureShimura.ArtinGaloisNs896.A
