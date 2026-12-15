import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixEq1944
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixEq1202
import Proofs.MatrixLinear.LMatrixLinear406

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.E
open Matrix Complex PureShimura.L Metric Filter Topology
open NormedSpace (exp)
open MatrixLinearNs826.MatrixLinearNs1062 (polynomial_rings_eq_lem_2166 suppSumProdDef complexAnalyticDef_42 primeDef)
variable {n : ℕ} {D : PolynomialRingsNs280} {y b Y : IsPolynomialRingsEqPred490 D.n ℝ} {U : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)}
theorem matrix_linear_eq_lem {A : CoreArithmeticNs1920 n ℝ} {v : IsPolynomialRingsEqPred490 n ℝ} (h : A *ᵥ A *ᵥ v = -v) : exp ((Real.pi / 2) • A) *ᵥ v = A *ᵥ v := by
  refine dotProduct_eq _ _ fun u => ?_
  have d := fun t => (((Real.hasDerivAt_sin t).fun_mul (CombinatoricsGraphNs1064.G.has_deriv_eq_of_matrix_lem_6 A u v t)).fun_add ((Real.hasDerivAt_cos t).fun_mul
    (CombinatoricsGraphNs1064.G.has_deriv_eq_of_matrix_lem_6 A u (A *ᵥ v) t))).congr_deriv (g' := 0) (by rw [h, mulVec_neg, dotProduct_neg]; ring)
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) (Real.pi / 2) 0
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  rw [dotProduct_comm _ u, dotProduct_comm _ u]
  linarith
def CoreArithmeticNs2718 (U : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)) (A : CoreArithmeticNs1920 n ℝ) : Prop := ∀ x ∈ U, A *ᵥ x ∈ U
variable (D) in
def matrix_linear_le_lem_32 (U : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)) : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ) where
  carrier := {u | CoreArithmeticNs2718 U (ad D.L ℝ u)}
  add_mem' a b x m := by rw [matrix_linear_eq_lem_7480, add_mulVec]; exact add_mem (a x m) (b x m)
  zero_mem' x _ := by rw [sum_eq_zero_lem_176, zero_mulVec]; exact zero_mem _
  smul_mem' c _ a x m := by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec]; exact U.smul_mem c (a x m)
variable (h : y ∈ matrix_linear_nonempty_lem_12 D.L)
include h
theorem matrix_linear_mem_lem_1628 (p : MatrixLinearNs2128 D.L y Y) (k : CoreArithmeticNs2718 U (matrixDef_210 D.L y * matrixDef_210 D.L (suppSumProdDef D.L y Y))) : Y ∈ matrix_linear_le_lem_32 D U := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (p.sym h)
  have := polynomial_rings_eq_lem_2166 h p c 1
  rw [one_smul] at this
  rw [this, ← mul_assoc, matrix_linear_eq_lem_4560 h.1, one_mul] at k
  obtain ⟨d⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (c.sym (complexAnalyticDef_42 1))
  have e : d.F (fun a => Real.log a / -2) = ad D.L ℝ Y := c.ext' fun a _ v core_arithmetic_eq_lem_15176 => by
    rw [d.matrix_linear_exists_lem_20 (c.matrix_linear_exists_lem_20 core_arithmetic_eq_lem_15176 _), complexAnalyticDef_42, Real.log_exp, core_arithmetic_eq_lem_15176]
    congr 1
    ring
  exact fun x m => e ▸ d.artin_galois_exists_of_submodule_lem k _ x m
theorem IsCoreArithmeticEqPred2 (gp : ∀ x, N.MatrixLinearNs34 D (exp (ad D.L ℝ x))) (m : b ∈ matrixLinearDef_486 D.L y) (m' : ad D.L ℝ y *ᵥ b ∈ matrixLinearDef_486 D.L y)
    (k : CoreArithmeticNs2718 U (matrixDef_210 D.L y * matrixDef_210 D.L (absDef_232 D.L y b))) (k' : CoreArithmeticNs2718 U (matrixDef_210 D.L y * matrixDef_210 D.L (absDef_232 D.L y (ad D.L ℝ y *ᵥ b)))) :
    ad D.L ℝ y *ᵥ b ∈ matrix_linear_le_lem_32 D U := by
  obtain ⟨Y, p, e, z⟩ := matrix_linear_exists_lem_1332 h m
  obtain ⟨u, a⟩ := gp ((Real.pi / 2) • y)
  have r1 : ∀ v, MatrixLinearNs2128 D.L y v → exp (ad D.L ℝ ((Real.pi / 2) • y)) *ᵥ v = ad D.L ℝ y *ᵥ v := fun v q => by
    rw [matrix_linear_eq_zero_lem_1314, matrix_linear_eq_lem (matrix_linear_iff_lem_1210.1 q)]
  have abelianHeightsDef_526 : exp (ad D.L ℝ ((Real.pi / 2) • y)) *ᵥ y = y := by
    have : ad D.L ℝ ((Real.pi / 2) • y) *ᵥ y = 0 := by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, matrix_linear_eq_zero_lem_986, smul_zero]
    rw [CombinatoricsGraphNs1064.G.sum_eq_lem_1124 (by rw [this, mulVec_zero]), this, add_zero]
  generalize exp (ad D.L ℝ ((Real.pi / 2) • y)) = R at u a r1 abelianHeightsDef_526
  have i := mul_nonsing_inv R u
  have i' := nonsing_inv_mul R u
  have convexMeasureDef_866 : R *ᵥ absDef_232 D.L y b = absDef_232 D.L y (ad D.L ℝ y *ᵥ b) := (cont_iff_lem m').2 (by
    have := congrArg (R *ᵥ ·) ((cont_iff_lem m).1 (rfl : absDef_232 D.L y b = _))
    simpa only [sub_mulVec, add_mulVec, one_mulVec, mulVec_sub, mulVec_add, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 a, abelianHeightsDef_526, r1 b m.1] using this)
  have s1 := matrix_linear_mem_lem_1628 h p (show CoreArithmeticNs2718 U (_ * matrixDef_210 D.L (exp _ *ᵥ y)) from e ▸ k)
  have s2 := matrix_linear_mem_lem_1628 (U := U.comap R.mulVecLin) h p fun x w => by
    have := k' _ w
    rw [← convexMeasureDef_866, MatrixLinearNs2814.matrixDef_210 a i, show matrixDef_210 D.L y = R * matrixDef_210 D.L y * R⁻¹ from (congrArg _ abelianHeightsDef_526.symm).trans (MatrixLinearNs2814.matrixDef_210 a i), mulVecLin_apply, e] at this
    simpa only [← mulVec_mulVec, mulVec_mulVec _ R⁻¹ R, i', one_mulVec, Submodule.mem_comap, mulVecLin_apply, suppSumProdDef] using this
  have witt_subspace_eq_lem_2272 : ad D.L ℝ y *ᵥ Y ∈ matrix_linear_le_lem_32 D U := fun x w => by
    have := s2 (R⁻¹ *ᵥ x) (show R *ᵥ _ ∈ U by rwa [mulVec_mulVec, i, one_mulVec])
    rwa [Submodule.mem_comap, mulVecLin_apply, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 a, r1 Y p, mulVec_mulVec _ R, i, one_mulVec] at this
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (p.sym h)
  have g := (gp Y).2
  have t := (cont_iff_lem m).1 e.symm
  rw [← c.id, c.exp, Function.comp_id] at t g
  have t' : c.F (Real.exp + 1) *ᵥ ad D.L ℝ b *ᵥ y = c.F (Real.exp - 1) *ᵥ y := by
    rw [map_add, map_sub, map_one, add_mulVec, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 g, c.matrix_linear_exists_lem_20 (a := 0) (by rw [z, zero_smul]), Real.exp_zero, one_smul]
    simp only [sub_mulVec, add_mulVec, one_mulVec] at t ⊢
    linear_combination -t
  have := c.artin_galois_exists_of_submodule_lem (U := matrix_linear_le_lem_32 D U) (fun u w x o => by
    rw [matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact sub_mem (s1 _ (w x o)) (w _ (s1 x o)))
      (fun a => (Real.exp a + 1)⁻¹ * ((Real.exp a - 1) / a)) _ witt_subspace_eq_lem_2272
  rwa [matrix_eq_lem_1910 y Y, mulVec_neg, ← congrArg (· *ᵥ y) c.id, mulVec_mulVec, ← map_mul, show _ * id = (fun a => (Real.exp a + 1)⁻¹) *
    (Real.exp - 1) from funext fun a => by by_cases o : a = 0 <;> simp [o, mul_assoc], map_mul, ← mulVec_mulVec, ← t', mulVec_mulVec,
    ← map_mul, show (fun a => (Real.exp a + 1)⁻¹) * (Real.exp + 1) = 1 from
      funext fun a => inv_mul_cancel₀ (add_pos (Real.exp_pos a) one_pos).ne', map_one, one_mulVec, ← matrix_eq_lem_1910] at this
omit h
theorem abs_sum_eventually_of_cont_compact_lem {X ι : Type} [TopologicalSpace X] [Fintype ι] {K : Set X} (c : IsCompact K) {l : ι → X → ℝ}
    (h : ∀ p, ContinuousOn (l p) K) (s : ∀ x ∈ K, 0 < ∑ p, l p x) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ K, δ ≤ ∑ p, l p x ∧ ∀ p, δ * |l p x| ≤ 1 := by
  obtain ⟨a, a0, ha⟩ := c.exists_forall_le' (continuousOn_finset_sum _ fun p _ => h p) s
  obtain ⟨b, matrix_linear_eq_lem_4104, hb⟩ := c.exists_forall_le' (f := fun x => (1 + ∑ p, |l p x|)⁻¹) (a := 0) ((continuousOn_const.add
    (continuousOn_finset_sum _ fun p _ => (h p).abs)).inv₀ fun x _ => (by positivity : 0 < 1 + ∑ p, |l p x|).ne') fun x _ => by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min a0 matrix_linear_eq_lem_4104)] with δ m x k
  refine ⟨(m.2.le.trans (min_le_left _ _)).trans (ha x k), fun p => (mul_le_mul ((m.2.le.trans (min_le_right _ _)).trans (hb x k))
    ((Finset.single_le_sum (f := fun p => |l p x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)).trans (le_add_of_nonneg_left
      zero_le_one)) (abs_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))⟩
theorem abelian_heights_le_lem_14 {ι : Type} [Fintype ι] {l : ι → ℝ} {δ N : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1) (c : (Fintype.card ι : ℝ) = N) (s : δ ≤ ∑ p, l p)
    (b : ∀ p, δ * |l p| ≤ 1) : ∑ p, Real.exp (l p * -(δ ^ 3 / (2 * (N + 1)))) ≤ (1 - δ ^ 4 / (2 * (N + 1)) ^ 2) * N := by
  have MatrixLinearNs996 : 0 ≤ N := c ▸ Nat.cast_nonneg _
  obtain ⟨ε, e0, e1, e⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * (N + 1) * ε = 1 ∧ ε = (2 * (N + 1))⁻¹ := ⟨_, by positivity, mul_inv_cancel₀ (by positivity), rfl⟩
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← e]
  have k : ∀ p, |l p * -(δ ^ 3 * ε)| ≤ δ ^ 2 * ε := fun p => by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < δ ^ 3 * ε)]
    nlinarith [mul_le_mul_of_nonneg_right (b p) (by positivity : 0 ≤ δ ^ 2 * ε)]
  have t := Finset.sum_le_sum (s := Finset.univ) fun p _ => ((le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ((k p).trans
    (mul_le_one₀ (pow_le_one₀ d0.le d1) e0.le (by nlinarith))))).trans (sq_abs (l p * _) ▸ pow_le_pow_left₀ (abs_nonneg _) (k p) 2)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c] at t
  have u : δ ^ 4 * ε * (2 * (N + 1) * ε) = δ ^ 4 * ε := by rw [e1, mul_one]
  nlinarith [mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ δ ^ 3 * ε), (by positivity : 0 ≤ δ ^ 4 * ε ^ 2)]
theorem matrix_linear_eq_of_matrix_lem_312 {j : ℕ} {Q : CoreArithmeticNs1920 n ℝ} (q : Q.PosDef) {B : Matrix (Fin n) (Fin j) ℝ} (r : B.rank = j) : (Bᵀ * Q * B).PosDef :=
  q.conjTranspose_mul_mul_same (inj_eq_of_matrix_lem_4 B r)
theorem matrix_linear_eq_lem_3254 : IsConvexMeasureEqPred200 := fun gp det_prop_of_matrix_card_lem_6 D t P hI hW hP pc c d β χ ch => by
  have h := D.mem
  have artinGaloisDef_260 := fun x => ((gp D).2.2.1 _ ((gp D).2.1 x)).1.1
  let ρ : (Fin d → ℂ) →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℝ := reLm.compLeft _ ∘ₗ β.toLinearMap.restrictScalars ℝ
  have hb : ∀ a ∈ ball 0 1, ρ a ∈ matrixLinearDef_486 D.L D.y₀ ∧ χ a = absDef_232 D.L D.y₀ (ρ a) ∧ ρ (I • a) = -(ad D.L ℝ D.y₀ *ᵥ ρ a) := fun a m => by
    obtain ⟨b, k, e⟩ := (closed_eq_lem_2 h).1.le (ch.pt a m).1.1
    have t := (ch.pt a m).2.1
    rw [← e, matrix_linear_eq_lem_3852 h k] at t
    have r : ρ a = b := (congrArg (fun v i => re (v i)) t.symm).trans (matrix_linear_mem_lem_1394 _ b)
    refine ⟨r ▸ k, r ▸ e.symm, funext fun i => ?_⟩
    rw [r, show ρ (I • a) i = re ((I • β a) i) from congrArg (fun v => re (v i)) (β.map_smul I a), ← t]
    simp [Lie.IsMvpolyPolyMvpolyLePred2, mvpoly_poly_eq_lem_10, Lie.matrix_linear_le_of_matrix_lem_2]
  have mvpolyPolyIdealDef_20 := fun a m => matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 (ch.pt a m).1.1)
  have ms : ∀ (i : Fin d) (m : ℕ) (ζ : ℂ), ‖ζ‖ = 2⁻¹ → Pi.single i (I ^ m * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun i m ζ e => by
    rw [mem_ball_zero_iff, Pi.norm_single, norm_mul, norm_pow, norm_I, e]; norm_num
  let K := fun j => {z : ℂ × Matrix (Fin j) (Fin D.n) ℝ | ‖z.1‖ = 2⁻¹ ∧ z.2 * D.exp_norm_exists_lem_6 D.y₀ * z.2ᵀ = 1 ∧ z.2 * matrix_linear_mem_lem_2370 D.L ℝ * z.2ᵀ = 0 ∧
    P * z.2ᵀ = z.2ᵀ * (z.2 * D.exp_norm_exists_lem_6 D.y₀ * (P * z.2ᵀ)) ∧ (1 - z.2 * D.exp_norm_exists_lem_6 D.y₀ * (P * z.2ᵀ)).det = 0}
  have rk : ∀ j, ∀ z ∈ K j, z.2ᵀ.rank = j := fun j z k => (rank_le_width _).antisymm
    (by simpa [k.2.1] using rank_mul_le_right (z.2 * D.exp_norm_exists_lem_6 D.y₀) z.2ᵀ)
  have IsTensorLiouvilleLePred : ∀ j, IsCompact (K j) := fun j => ((isCompact_sphere (0 : ℂ) 2⁻¹).prod (show IsCompact (_ : Set (Matrix (Fin j) (Fin D.n) ℝ))
    from isCompact_univ_pi fun _ => matrix_linear_exists_lem_198 (matrix_linear_eq_lem_5762 h) 1 (S := {x | x ⬝ᵥ D.exp_norm_exists_lem_6 D.y₀ *ᵥ x = 1}) (isClosed_eq (by fun_prop) continuous_const)
      fun _ => Eq.le)).of_isClosed_subset ((isClosed_eq (by fun_prop) continuous_const).inter ((isClosed_eq (by fun_prop)
        continuous_const).inter ((isClosed_eq (by fun_prop) continuous_const).inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter
          (isClosed_eq (by fun_prop) continuous_const))))) fun z k => ⟨mem_sphere_zero_iff_norm.2 k.1, fun i _ =>
            (dotProduct_mulVec _ _ _).trans ((congrFun₂ k.2.1 i i).trans (one_apply_eq i))⟩
  let l := fun j (p : Fin d × Fin 4) (z : ℂ × Matrix (Fin j) (Fin D.n) ℝ) =>
    Real.log (tac_step_4 (D.exp_norm_exists_lem_6 (χ (Pi.single p.1 (I ^ p.2.1 * z.1)))) z.2ᵀ)
  have h_cont_hyp_212 : ContinuousOn χ (ball 0 1) := ContinuousOn.congr (fun a m => ((cont_eq_lem_312 (hb a m).1).comp
    ρ.continuous_of_finiteDimensional.continuousAt).continuousWithinAt) fun a m => (hb a m).2.1
  have cg : ∀ j, Continuous fun w : IsPolynomialRingsEqPred490 D.n ℝ × Matrix (Fin j) (Fin D.n) ℝ => tac_step_4 (D.exp_norm_exists_lem_6 w.1) w.2ᵀ := fun j => by
    unfold tac_step_4 PolynomialRingsNs280.exp_norm_exists_lem_6; fun_prop
  have cl : ∀ j p, ContinuousOn (l j p) (K j) := fun j p => ((cg j).comp_continuousOn ((h_cont_hyp_212.comp
    ((continuous_single p.1).comp (continuous_const.mul continuous_fst)).continuousOn fun z k => ms _ _ _ k.1).prodMk
      continuousOn_snd)).log fun z k => (matrix_linear_eq_of_matrix_lem_312 (mvpolyPolyIdealDef_20 _ (ms _ _ _ k.1)) (rk j z k)).det_pos.ne'
  have mvpolyPolyIdealDef_138 : ∀ j, ∀ z ∈ K j, 0 < ∑ p, l j p z := fun j z k => not_le.1 fun le => by
    have r := rk j z k
    obtain ⟨ζ, B⟩ := z
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := k
    let ℓ := fun a => Real.log (tac_step_4 (D.exp_norm_exists_lem_6 (χ a)) Bᵀ)
    let U := LinearMap.range Bᵀ.mulVecLin
    have pr : ∀ a ∈ ball 0 1, 0 ≤ ℓ a + ℓ (-a) ∧ (ℓ a + ℓ (-a) ≤ 0 → CoreArithmeticNs2718 U (matrixDef_210 D.L D.y₀ * matrixDef_210 D.L (absDef_232 D.L D.y₀ (ρ a)))) := fun a m => by
      have m' : -a ∈ ball 0 1 := by simpa using m
      have o := matrix_linear_exists_of_matrix_lem_46 det_prop_of_matrix_card_lem_6 D _ (ch.pt a m).1.1 (ch.matrix_linear_eq_lem_3368 a m ▸ (ch.pt _ m').1.1) j _ r
      have g1 := (matrix_linear_eq_of_matrix_lem_312 (mvpolyPolyIdealDef_20 a m) r).det_pos
      have g2 := (matrix_linear_eq_of_matrix_lem_312 (mvpolyPolyIdealDef_20 _ m') r).det_pos
      rw [← ch.matrix_linear_eq_lem_3368 a m, show tac_step_4 (D.exp_norm_exists_lem_6 D.y₀) Bᵀ = 1 from (congrArg det linear_recurrence_eq_lem_500).trans det_one, one_pow] at o
      rw [show ℓ a + ℓ (-a) = _ from (Real.log_mul g1.ne' g2.ne').symm, ← (hb a m).2.1]
      refine ⟨Real.log_nonneg o.1, fun w => ?_⟩
      obtain ⟨A, e⟩ := o.2 ((Real.log_nonpos_iff (mul_pos g1 g2).le).1 w)
      rintro _ ⟨u, rfl⟩
      exact ⟨A *ᵥ u, by simp only [mulVecLin_apply, mulVec_mulVec, e]⟩
    have e1 : ∀ (i : Fin d) (m : ℕ), (Pi.single i (I ^ (m + 1) * ζ) : Fin d → ℂ) = I • Pi.single i (I ^ m * ζ) := fun i m => by
      rw [← Pi.single_smul', smul_eq_mul, pow_succ', mul_assoc]
    have e2 : ∀ (i : Fin d) (m : ℕ), (Pi.single i (I ^ (m + 2) * ζ) : Fin d → ℂ) = -Pi.single i (I ^ m * ζ) := fun i m => by
      rw [e1, e1, smul_smul, I_mul_I, neg_smul, one_smul]
    have absDef_436 : ∀ i m, (∀ m' ≤ 2, CoreArithmeticNs2718 U (matrixDef_210 D.L D.y₀ * matrixDef_210 D.L (absDef_232 D.L D.y₀ (ρ (Pi.single i (I ^ m' * ζ)))))) → m ≤ 1 →
        ρ (Pi.single i (I ^ m * ζ)) ∈ matrix_linear_le_lem_32 D U := fun i m s o => by
      have u := (hb _ (ms i (m + 1) ζ linear_recurrence_eq_lem_486)).2.2
      rw [← e1, e2, map_neg, neg_inj] at u
      rw [u]
      exact IsCoreArithmeticEqPred2 h artinGaloisDef_260 (hb _ (ms i _ ζ linear_recurrence_eq_lem_486)).1 (u ▸ (hb _ (ms i m ζ linear_recurrence_eq_lem_486)).1) (s _ (by omega)) (u ▸ s m (by omega))
    have p0 := fun i m => pr _ (ms i m ζ linear_recurrence_eq_lem_486)
    have matrix_linear_le_lem_2338 : ∑ i, (ℓ (Pi.single i (I ^ 0 * ζ)) + ℓ (-Pi.single i (I ^ 0 * ζ)) + (ℓ (Pi.single i (I ^ 1 * ζ)) +
        ℓ (-Pi.single i (I ^ 1 * ζ)))) ≤ 0 := le_of_eq_of_le (by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.sum_univ_four, ← e2, ← e2, add_add_add_comm, ← add_assoc]; rfl) le
    have al : ∀ a, ρ a ∈ matrix_linear_le_lem_32 D U := fun a => by
      rw [← Finset.univ_sum_single a, map_sum]
      refine sum_mem fun i _ => ?_
      have s := (Finset.single_le_sum (fun i _ => add_nonneg (p0 i 0).1 (p0 i 1).1) (Finset.mem_univ i)).trans matrix_linear_le_lem_2338
      have s' : ∀ m' ≤ 2, _ := fun m' o => (p0 i m').2 (by
        interval_cases m'
        · linarith [(p0 i 1).1]
        · linarith [(p0 i 0).1]
        · rw [e2 i 0, neg_neg]; linarith [(p0 i 1).1])
      have z0 : ζ ≠ 0 := norm_ne_zero_iff.1 (linear_recurrence_eq_lem_486.trans_ne (by norm_num))
      rw [show a i = (a i / ζ).re • (I ^ 0 * ζ) + (a i / ζ).im • (I ^ 1 * ζ) by
        rw [real_smul, real_smul, pow_zero, pow_one, one_mul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ z0],
        Pi.single_add, Pi.single_smul', Pi.single_smul', map_add, map_smul, map_smul]
      exact add_mem (Submodule.smul_mem _ _ (absDef_436 i 0 s' zero_le_one)) (Submodule.smul_mem _ _ (absDef_436 i 1 s' le_rfl))
    have := hW (LinearMap.range (P * Bᵀ).mulVecLin) (by
      rintro _ ⟨u, rfl⟩
      rw [mulVecLin_apply]
      refine ⟨by rw [mulVec_mulVec, ← Matrix.mul_assoc, hP], by
        rw [linear_recurrence_eq_lem_844, ← mulVec_mulVec, matrix_linear_eq_of_matrix_lem_778, transpose_transpose, linear_recurrence_eq_lem_320, zero_mulVec, dotProduct_zero], fun v m f => ?_⟩
      obtain ⟨a, e⟩ := (ch.IsMatrixLinearLePred72 (Lie.IsMvpolyPolyMvpolyLePred2 D.L D.y₀ v)).2 ⟨matrix_linear_eq_lem_5052 (matrix_linear_eq_lem_12942 ((matrix_linear_iff_lem_1196 h).1 m)), by
        rw [Lie.IsMvpolyPolyMvpolyLePred2, mulVec_add, mulVec_smul, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158, f, Lie.matrix_linear_le_of_matrix_lem_2, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 hI.1.1.2, f, hI.2.2.1]⟩
      obtain ⟨w, e'⟩ := al a _ ⟨u, rfl⟩
      rw [show ρ a = v from (congrArg (fun v i => re (v i)) e).trans (matrix_linear_mem_lem_1394 _ v), mulVecLin_apply, mulVecLin_apply] at e'
      exact ⟨w, by rw [mulVecLin_apply, ← mulVec_mulVec, e', ← mulVec_mulVec, mulVec_mulVec _ P, pc, ← mulVec_mulVec]⟩)
    rw [show P * Bᵀ = 0 from mulVec_injective (funext fun u => (this.le ⟨u, rfl⟩).trans (zero_mulVec u).symm)] at linear_recurrence_eq_lem_372
    simp at linear_recurrence_eq_lem_372
  obtain ⟨δ, hδ, d0, d1⟩ := ((eventually_all.2 fun j : Fin (D.n + 1) => abs_sum_eventually_of_cont_compact_lem (IsTensorLiouvilleLePred j) (cl j) (mvpolyPolyIdealDef_138 j)).and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨2⁻¹, δ ^ 3 / (2 * (4 * d + 1)), δ ^ 4 / (2 * (4 * d + 1)) ^ 2, by norm_num, by norm_num, by positivity, by positivity,
    fun ζ hζ j B r iso ⟨A, hA⟩ ne => ?_⟩
  have q := matrix_linear_eq_of_matrix_lem_312 (matrix_linear_eq_lem_5762 h) r
  obtain ⟨C, C', _, i, e, -⟩ := matrix_exists_lem_154 q (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have val_lt_lem_128 : ∀ Q : CoreArithmeticNs1920 D.n ℝ, (B * C)ᵀ * Q * (B * C) = Cᵀ * (Bᵀ * Q * B) * C := fun Q => by simp only [transpose_mul, Matrix.mul_assoc]
  have o : (B * C)ᵀ * D.exp_norm_exists_lem_6 D.y₀ * (B * C) = 1 := by
    rw [val_lt_lem_128, show Bᵀ * D.exp_norm_exists_lem_6 D.y₀ * B = _ from e, mul_assoc, mul_assoc, i', mul_one, ← transpose_mul, i', transpose_one]
  have a1 : P * (B * C) = B * C * (C' * A * C) := by
    rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_assoc C, ← mul_assoc C, i, one_mul]
  have a0 : P * (B * C) ≠ 0 := fun z => ne (by rw [← Matrix.mul_one B, ← i, ← Matrix.mul_assoc B, ← Matrix.mul_assoc, z, Matrix.zero_mul])
  have g : ∀ Q, tac_step_4 Q B = tac_step_4 Q (B * C) * tac_step_4 (D.exp_norm_exists_lem_6 D.y₀) B := fun Q => by
    have := congrArg det i
    rw [tac_step_4, tac_step_4, tac_step_4, val_lt_lem_128, show Bᵀ * D.exp_norm_exists_lem_6 D.y₀ * B = _ from e]
    simp only [det_mul C, det_mul _ C, det_mul Cᵀ, det_mul C'ᵀ, det_transpose, det_one] at this ⊢
    linear_combination -(Bᵀ * Q * B).det * (C.det * C'.det + 1) * this
  have io : (B * C)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ * (B * C) = 0 := by rw [val_lt_lem_128, iso, mul_zero, zero_mul]
  generalize C' * A * C = A' at a1
  generalize B * C = B' at o a1 a0 g io
  have a2 : B'ᵀ * D.exp_norm_exists_lem_6 D.y₀ * (P * B') = A' := by rw [a1, ← Matrix.mul_assoc, o, one_mul]
  have k : (ζ, B'ᵀ) ∈ K j := ⟨hζ, o, io, a1.trans (congrArg (B' * ·) a2.symm), (congrArg (fun M => (1 - M).det) a2).trans
    (by_contra fun z => a0 (by
      rw [← Matrix.mul_one (P * B'), ← mul_nonsing_inv _ (Ne.isUnit z), ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_assoc P, ← a1, ← Matrix.mul_assoc, hP, sub_self, Matrix.zero_mul]))⟩
  obtain ⟨s1, s2⟩ := hδ ⟨j, Nat.lt_succ_of_le (r.ge.trans (rank_le_height B))⟩ _ k
  refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at s1; linarith), le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
    (abelian_heights_le_lem_14 d0 d1.le (by simp [mul_comm]) s1 s2) (Real.rpow_nonneg q.det_pos.le _))⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have u : 0 < tac_step_4 _ B' := (matrix_linear_eq_of_matrix_lem_312 (mvpolyPolyIdealDef_20 _ (ms p.1 p.2 ζ hζ)) (rk j _ k)).det_pos
  exact (congrArg (· ^ _) (g _)).trans ((Real.mul_rpow u.le q.det_pos.le).trans (congrArg (· * _) (Real.rpow_def_of_pos u _)))

end PureShimura.CoreArithmeticNs3740.E
