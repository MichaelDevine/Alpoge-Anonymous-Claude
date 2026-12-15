import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.CoreArithmetic.ArtinGaloisNs78MatrixEq724
import Proofs.CombinatoricsGraph.YMvpolyPolySupp
import Proofs.CoreArithmetic.PMatrixLinearLe
import Proofs.CombinatoricsGraph.PolynomialRingsNs1000NormAbsLt

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs2932
open PureShimura PureShimura.PolynomialRingsNs280 Matrix Complex Metric K Function
open CombinatoricsGraphNs1064.Y (combinatorics_graph_eq_zero_lem_30 core_arithmetic_eq_lem_9512)
open MatrixLinearNs2372 (ex)
variable {D : PolynomialRingsNs280} {R b c j k m : ℕ} {F : ℕ → ℕ} {t : Fin m → ℝ}

instance h_step_hyp_11230 {g : PolynomialRingsNs712 F} {B : ContainsSpecialLinear R} : CoreArithmeticNs1070 (coreArithmeticDef_1832 g B) (F^[j] R) j := ⟨le_rfl⟩
theorem polynomial_rings_eq_lem_2 (g : PolynomialRingsNs712 F) (s : ArtinGaloisNs818 D R) {t : ℕ} (k : ℕ) {j : ℕ} [h : CoreArithmeticNs1070 (coreArithmeticDef_1832 g s.1) t j] (l : j ≤ k := by decide) : t ≤ F^[k] R :=
  absDef (coreArithmeticDef_1832 g s.1) t k l
section
variable {E : Type} [SeminormedAddGroup E] {y : E}
theorem exp_norm_le_lem_96 : mvpoly_poly_coeff_ne_zero_lem b y ≤ Real.exp (b * b * (1 + ‖y‖)) := by
  rw [mul_assoc, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (b * (1 + ‖y‖))]) b
theorem exp_norm_le_lem_16 (h : 1 ≤ b) : mvpoly_poly_coeff_ne_zero_lem b y ≤ ((2 * b * b) ^ b : ℕ) * Real.exp ((1 + ‖y‖) / 2) := by
  have : (0 : ℝ) < b := Nat.cast_pos.2 h
  rw [show (1 + ‖y‖) / 2 = b * ((1 + ‖y‖) / (2 * b)) by field_simp, Real.exp_nat_mul, Nat.cast_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity))) b
  push_cast
  field_simp
end
theorem poly_nat_deg_eq_lem_24 {p q : ℕ} (h : 0 < q) (a : p ≤ R) (a' : q ≤ R) : PolynomialRingsNs410 R ((p : ℚ) / q) := by
  refine ⟨Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C (-p : ℤ), fun e => ?_, Polynomial.natDegree_linear_le.trans (by omega), fun i => ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) e
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
    simp at this
    omega
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, abs_le]
    split_ifs <;> omega
  · have : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
    simp [mul_div_cancel₀, this]

def matrixLinearDef_906 (z : Fin m → ℂ) (j : Fin m) : ℂ := ex (z j / 6)
theorem exp_norm_le_lem_44 (z : Fin m → ℂ) (j : Fin m) : ‖matrixLinearDef_906 z j‖ = Real.exp (-(Real.pi / 3 * (z j).im)) := by
  rw [matrixLinearDef_906, ex, norm_exp]
  simp
  ring
theorem exp_mem_lem_12 {z : Fin m → ℂ} (h : ∀ j, 0 ≤ (z j).im) : matrixLinearDef_906 z ∈ closedBall (0 : Fin m → ℂ) (1 + 1 / b) :=
  mem_closedBall_zero_iff.2 (((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (exp_norm_le_lem_44 z j).trans_le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := h j; positivity)))).trans (le_add_of_nonneg_right (by positivity)))
theorem exp_norm_le_lem_120 (t : Fin m → ℝ) : ‖fun j => I * t j‖ ≤ ‖t‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => by simpa using norm_le_pi_norm t j
theorem exp_norm_le_lem_18 {A W : ℝ} (t0 : ∀ j, 0 ≤ t j) (h0 : A ≤ W) (h : ∀ j, A ≤ W * Real.exp (-t j)) : A ≤ W * Real.exp (-‖t‖) := by
  cases isEmpty_or_nonempty (Fin m)
  · simpa [Subsingleton.elim t 0] using h0
  · obtain ⟨j, u⟩ := Finite.exists_max t
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (t0 j)).2 fun i => (Real.norm_of_nonneg (t0 i)).trans_le (u i))
      ((le_abs_self _).trans (norm_le_pi_norm t j)) ▸ h j
theorem matrixDetDef_42 {a : D.MatrixLinearNs1498} (n : ArtinGaloisNs2926 R b a) {x} (hx : x ∈ a.K) {z : Fin a.m → ℂ} (h : ∀ j, 0 ≤ (z j).im) :
    ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖ ≤ mvpoly_poly_coeff_ne_zero_lem b z ∧ 1 ≤ mvpoly_poly_coeff_ne_zero_lem b z * ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖ :=
  let ⟨_, _, _, u⟩ := n.tr x hx z fun j => (neg_nonpos.2 (by positivity)).trans (h j); u
theorem polynomial_rings_le_lem_388 {A u v : ℝ} (h : 1 ≤ u * v) (a : 0 ≤ A) : A ≤ A * v ^ k * u ^ k :=
  (le_mul_of_one_le_right a (one_le_pow₀ h (n := k))).trans_eq (by ring)

theorem tensorLiouvilleDef_130 (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (coreArithmeticDef_1672 : CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred) {a : D.MatrixLinearNs1498} (n : ArtinGaloisNs2926 R b a) (mvpoly_poly_eq_lem_1986 : 1 ≤ b) (l : (b * (1 + 4)) ^ b ≤ c) {x} (hx : x ∈ a.K)
    {f} (h : D.ArtinGaloisNs1316 3 k f) {s : ℝ} (u : ∀ y ∈ IsCoreArithmeticEqPred2670 D c, ‖f y‖ ≤ s) : ∃ Θ : (Fin a.m → ℂ) → ℂ, DifferentiableOn ℂ Θ (closedBall 0 (1 + 1 / b)) ∧
      (∀ q ∈ closedBall 0 (1 + 1 / b : ℝ), ‖Θ q‖ ≤ s * c ^ k ∧ (CombinatoricsGraphNs1064.MatrixLinearNs2538 D k f → (∃ j, q j = 0) → Θ q = 0)) ∧
      ∀ z y, (∀ j, 0 ≤ (z j).im) → D.SchemesCurvesNs116 (a.sumDef_266 z) x y → ‖f y‖ = ‖Θ (matrixLinearDef_906 z)‖ * ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖ ^ k := by
  have tr := n.tr x hx
  have h_norm_le_hyp_56 : (1 / b : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 mvpoly_poly_eq_lem_1986) b.cast_nonneg
  have val_fld_3528 : (0 : ℝ) ≤ 1 / b := by positivity
  generalize (1 / b : ℝ) = η at *
  obtain ⟨x', t', -⟩ := tr (fun _ => -(I * η)) fun j => by simp
  have X := a.matrix_linear_exists_lem_198.2 hx
  obtain ⟨η', e0, O, -, o, -, H⟩ := coreArithmeticDef_1672 D 3 a {x'} three_pos isCompact_singleton (Set.singleton_subset_iff.2 t'.1)
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  replace o : D.co D.y₀ x' ∈ O := o ⟨x', rfl, rfl⟩
  obtain ⟨ideal_zmod_eventually_lem, ideal_norm_ideal_iff_lem, -⟩ := (cn D).1 _ (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _) x X x' t'
  obtain ⟨ρ, e⟩ : ∃ ρ, ρ = Real.exp (Real.pi / 3 * η) := ⟨_, rfl⟩
  have r : 1 + η ≤ ρ := by nlinarith [Real.add_one_le_exp (Real.pi / 3 * η), Real.pi_gt_three]
  have abelianHeightsDef_526 : 0 < ρ := by linarith
  have mp : ∀ q ∈ closedBall (0 : Fin a.m → ℂ) ρ, ((ρ : ℂ)⁻¹ • q, D.co D.y₀ x') ∈ ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η' / (3 : ℕ))) ×ˢ O :=
    fun q m => ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt (by
      rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg abelianHeightsDef_526.le]
      exact inv_mul_le_one_of_le₀ (mem_closedBall_zero_iff.1 m) abelianHeightsDef_526.le) (Real.one_lt_exp_iff.2 (by positivity))), o⟩
  obtain ⟨T, eT⟩ : ∃ T : (Fin a.m → ℂ) → ℂ, T = fun q => Θ ((ρ : ℂ)⁻¹ • q, D.co D.y₀ x') / D.detDef_26 (D.e2 (a.sumDef_266 fun _ => -(I * η))) x ^ k := ⟨_, rfl⟩
  have d : DifferentiableOn ℂ T (closedBall 0 ρ) := eT ▸ ArtinGaloisNs78.diff_on_diff_eq_lem_38 (a1.differentiableOn.comp (by fun_prop) mp) _
  have key : ∀ z y, (∀ j, -η ≤ (z j).im) → D.SchemesCurvesNs116 (a.sumDef_266 z) x y → ‖f y‖ = ‖T (matrixLinearDef_906 z)‖ * ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖ ^ k := fun z y hz t => by
    obtain ⟨z, rfl⟩ : ∃ z', z = z' + fun _ => -(I * η) := ⟨_, (sub_add_cancel _ _).symm⟩
    have e1 := (artinGaloisDef_260 D).2.1 a z fun _ => -(I * η)
    have e2 : (ρ : ℂ)⁻¹ • matrixLinearDef_906 (z + fun _ => -(I * η)) = fun j => ex (z j / (2 * (3 : ℕ))) := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, e, ofReal_exp, ← exp_neg, matrixLinearDef_906, ex, ex, ← exp_add, Pi.add_apply]
      congr 1
      push_cast
      linear_combination (-(Real.pi / 3) * η) * I_sq
    rw [← a2 x' t'.1 o z y (fun j => by have := hz j; simp at this; linarith)
      ((core_arithmetic_eq_lem_9512 artinGaloisDef_260 X (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _) t' (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a z)).2 (e1 ▸ t)), ← norm_pow, ← norm_mul, e1, ideal_norm_ideal_iff_lem, eT]
    simp only [e2]
    congr 1
    rw [mul_pow]
    field_simp
  have IsMvpolyPolyCardExistsPred10 := ArtinGaloisNs78.matrix_linear_prop_of_diff_lem_2 abelianHeightsDef_526 d (S := s * c ^ k) fun w hw => by
    obtain ⟨z, complexAnalyticDef_58⟩ : ∃ z : Fin a.m → ℂ, z = fun j => (3 / Real.pi * arg (w j) : ℝ) - I * η := ⟨_, rfl⟩
    have im : ∀ j, -η ≤ (z j).im := fun j => by rw [complexAnalyticDef_58]; simp only [sub_im, ofReal_im, I_mul_im, ofReal_re, zero_sub, le_refl]
    have nz : ‖z‖ ≤ (4 : ℕ) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
      rw [complexAnalyticDef_58]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_of_nonneg val_fld_3528, norm_mul, Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (abs_arg_le_pi (w j)) (by positivity : 0 ≤ 3 / Real.pi)
      rw [div_mul_cancel₀ _ Real.pi_ne_zero] at this
      rw [Real.norm_eq_abs, Nat.cast_ofNat]
      linarith
    have primeSpectrumIdealPrimeSpectrumDef_10 : matrixLinearDef_906 z = w := funext fun j => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [← norm_mul_exp_arg_mul_I (w j), hw, e, ofReal_exp, ← exp_add, matrixLinearDef_906, ex, complexAnalyticDef_58]
      congr 1
      push_cast
      have i : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ this
      linear_combination (-(Real.pi / 3) * η) * I_sq + (arg (w j) * I) * i
    obtain ⟨y, t, core_arithmetic_le_lem_1694, -, h_val_hyp_172⟩ := tr z im
    have p := artin_galois_le_lem_3524 nz l
    refine (polynomial_rings_le_lem_388 (k := k) (h_val_hyp_172.trans (mul_le_mul_of_nonneg_right p (norm_nonneg _))) (norm_nonneg _)).trans ?_
    rw [← primeSpectrumIdealPrimeSpectrumDef_10, ← key z y im t]
    exact mul_le_mul_of_nonneg_right (u y ⟨t.1, core_arithmetic_le_lem_1694.trans p⟩) (by positivity)
  have artin_galois_le_lem_2234 := closedBall_subset_closedBall (x := (0 : Fin a.m → ℂ)) r
  exact ⟨T, d.mono artin_galois_le_lem_2234, fun q m => ⟨IsMvpolyPolyCardExistsPred10 q (artin_galois_le_lem_2234 m), fun v ⟨j, w⟩ => by rw [eT]; simp only [a3 v _ (mp q (artin_galois_le_lem_2234 m)) ⟨j, by simp [w]⟩, zero_div]⟩,
    fun z y v => key z y fun j => (neg_nonpos.2 val_fld_3528).trans (v j)⟩

end PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs2932
