import Proofs.ArtinGalois.LinearRecurrenceNs164ArtinGaloisExists
import Proofs.MatrixLinear.LinearRecurrenceNs164FinrankExistsPred8

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.LinearRecurrenceNs164
open Matrix Module Complex PureShimura.L PureShimura.Top.U IntermediateField
open TensorLiouvilleNs180 (LinearRecurrenceNs94 IsMvpolyPolyCoeffNeZeroPred)
open PolynomialRingsNs1684 (ArtinGaloisNs2550)
open CoreArithmeticNs3762 (ArtinGaloisNs3002)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs806.ArtinGaloisNs1886 (matrix_linear_le_lem_944 matrix_linear_le_lem_414)

def IsSubmodulePropPred2 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ p (v : ArtinGaloisNs2550 p) x δ, c < p → ArtinGaloisNs1064.LinearRecurrenceNatNs8 v → v.σ ζ = ζ →
  D.CombinatoricsGraphNs366 x → PolynomialRingsNs1660 D v x δ → ∀ x' u, (S.C D).SchemesCurvesNs244 v.σ x x' u → ∃ α, (∃ j, ArtinGaloisNs3002 D D (p ^ j) α) ∧ CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α x = x' ∧
    ∀ d β, Nat.Coprime d p → ArtinGaloisNs3002 D D d β → CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β x' = x → ∀ (z : IsPolynomialRingsEqPred490 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (I • mvpoly_poly_eq_lem_10 x) *ᵥ z = (k : ℂ) • z → CoreArithmeticNs3762.coeff_deg_sum_mem_lem (β * α) *ᵥ z = a • z → v.ν a = v.ν p ^ k
def IsDetSeparableNormNeZeroPred : Prop := ∀ (D : PolynomialRingsNs280), ∀ x ∈ D.X, ∀ δ, D.Hom D δ → δ.det ≠ 0 → submoduleMatrixMatrixDef_2 δ *ᵥ x = x → (minpoly ℚ δ).Separable ∧ ∀ b ∈ IsMvpolyPolyCoeffNeZeroPred δ, ‖b‖ = 1

theorem ArtinGaloisNs1938.convex_measure_prop_of_measurable_lem {Y Y' M M' T} (h : ArtinGaloisNs1938 Y M) (h' : ArtinGaloisNs1938 Y' M') (a : M ∣ T) (b : M' ∣ T) (t : 0 < T) : ArtinGaloisNs1938 (Y ∪ Y') T :=
  ⟨t, fun l O σ p v i d x m => m.elim (h.2 l O σ p v i (fun e => d (e.trans a)) x) (h'.2 l O σ p v i (fun e => d (e.trans b)) x)⟩
theorem matrix_linear_prop_lem_1048 {κ : Type} {x : κ → ℂ} (h : x ≠ 0) {σ τ : LinearRecurrenceNs94} (e : ∀ i j, σ (x i / x j) = τ (x i / x j)) :
    ConvexMeasureNs1122 (fun i => σ (x i)) fun i => τ (x i) := by
  obtain ⟨j, a : x j ≠ 0⟩ := Function.ne_iff.1 h
  have b := (map_ne_zero τ).2 a
  exact ⟨τ (x j) / σ (x j), div_ne_zero b ((map_ne_zero σ).2 a), funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← map_div₀, e, map_div₀, div_mul_cancel₀ _ b]⟩
theorem abelian_heights_le_lem_14 (C C₀ c n : ℕ) (c0 : 0 < C₀) : ∃ a : ℕ, ∀ d N q E : ℕ, 0 < d → 0 < N → N ≤ C * E ^ 2 → E ≤ ((q * 2) ^ n) ^ n →
    q ≤ (⌈Real.log (C₀ * N : ℕ)⌉₊ + d + 2) ^ c → (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a := by
  refine ⟨C + ((C₀ + 1 + 1 + 1 + 1) * c + 1) * n * n * 2, fun d N q E d0 MatrixLinearNs996 h1 h2 h3 => ?_⟩
  obtain ⟨l1, sqrtNormIntegralDef⟩ := log_le_lem_474 MatrixLinearNs996
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 d0
  have t := (Nat.ceil_lt_add_one (Real.log_natCast_nonneg (C₀ * N))).le
  generalize ⌈Real.log (C₀ * N : ℕ)⌉₊ = m at t h3
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 c0.ne') (Nat.cast_ne_zero.2 MatrixLinearNs996.ne')] at t
  have core_arithmetic_le_lem_1308 := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 c0)
  have x1 : Real.log N ≤ (d * Real.log (3 * N) + 2) ^ 1 := by nlinarith
  have core_arithmetic_le_lem_5742 : (d : ℝ) + 2 ≤ (d * Real.log (3 * N) + 2) ^ 1 := by nlinarith
  have x0 : 2 ≤ d * Real.log (3 * N) + 2 := by nlinarith
  generalize d * Real.log (3 * N) + 2 = X at *
  have core_arithmetic_le_lem_1694 : (q : ℝ) ≤ _ := (show (q : ℝ) ≤ (m + d + 2 : ℝ) ^ c by exact_mod_cast h3).trans (matrix_linear_le_lem_414 (by positivity)
    (le_trans (by linarith) (matrix_linear_le_lem_944 x0 (matrix_linear_le_lem_944 x0 (artin_galois_le_lem_3698 x0 C₀) x1) core_arithmetic_le_lem_5742)) c)
  have y2 : (E : ℝ) ≤ _ := (show (E : ℝ) ≤ ((q * 2 : ℝ) ^ n) ^ n by exact_mod_cast h2).trans (matrix_linear_le_lem_414 (by positivity)
    (matrix_linear_le_lem_414 (by positivity) ((mul_le_mul core_arithmetic_le_lem_1694 x0 zero_le_two (by positivity)).trans_eq (pow_succ X _).symm) n) n)
  rw [pow_add]
  exact (show (N : ℝ) ≤ C * (E : ℝ) ^ 2 by exact_mod_cast h1).trans
    (mul_le_mul (artin_galois_le_lem_3698 x0 C) (matrix_linear_le_lem_414 (by positivity) y2 2) (by positivity) (by positivity))
theorem mono_le_lem_54 {p : ℕ} (v : ArtinGaloisNs2550 p) {k : ℤ} (h : |k| ≤ 1) {a : ℂ} (e : v.ν a = v.ν p ^ k) : v.ν (p * a) ≤ 1 := by
  have := v.ν.pos (Nat.cast_ne_zero.2 v.hp.1.ne_zero)
  rw [map_mul, e, ← zpow_one_add₀ this.ne']
  exact zpow_le_one₀ this (TensorLiouvilleNs180.val_le_of_mvpoly_poly_lem v).le (by have := abs_le.1 h; omega)
theorem core_arithmetic_eq_lem_9512 {D : PolynomialRingsNs280} (α β : CoreArithmeticNs1920 D.n ℚ) (x) : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (α * β) x = CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β x) :=
  (congrArg (· *ᵥ x) (matrix_eq_lem_2850 α β)).trans (mulVec_mulVec _ _ _).symm
theorem artin_galois_exists_lem_722 {D : PolynomialRingsNs280} {α β : CoreArithmeticNs1920 D.n ℚ} (h : α * β = 1) (x) : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β x) = x :=
  (core_arithmetic_eq_lem_9512 α β x).symm.trans (h ▸ (congrArg (· *ᵥ x) matrix_eq_lem_870).trans (one_mulVec x))

theorem artin_galois_prop_lem_1304 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (finrank_eq_lem_10 : MatrixLinearNs2372.MatrixLinearNs1854.MatrixLinearNs756) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (core_arithmetic_eq_lem_10620 : MatrixLinearNs2372.ComplexAnalyticNs108.IsTotDegExistsPred4) (core_arithmetic_eq_lem_13686 : MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred) (ch : E.PolynomialRingsMapsNs) (pl : ArtinGaloisNs1064.IsValIffPred16)
    (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (artinGaloisDef_260 : IsDetSeparableNormNeZeroPred) (S : WittSubspaceNs1120) (fr : IsSubmodulePropPred2 S) {D : PolynomialRingsNs280} (IsCoreArithmeticExistsPred526 : Top.IsMvpolyPolyMvpolyExistsPred18 D) : IsFinrankExistsPred8 S D := by
  classical
  obtain ⟨c₀, ζ, h_step_hyp_13982, fr⟩ := fr D IsCoreArithmeticExistsPred526
  obtain ⟨B, a3⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨f, linear_recurrence_eq_lem_96, h_eq_hyp_2504, h_prime_eq_hyp_10, linear_recurrence_eq_lem_228⟩ : ∃ f : Polynomial ℚ, f ≠ 0 ∧ I ∈ f.rootSet ℂ ∧ ζ ∈ f.rootSet ℂ ∧ (S.C D).ζ 3 ∈ f.rootSet ℂ := by
    obtain ⟨f, a, b⟩ : IsAlgebraic ℚ I := (IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)).isAlgebraic
    obtain ⟨⟨g, a', b'⟩, h, a'', b''⟩ := And.intro h_step_hyp_13982 a3
    have := mul_ne_zero (mul_ne_zero a a') a''
    exact ⟨_, this, by simp only [Polynomial.mem_rootSet_of_ne this, map_mul, b, b', b'', mul_zero, zero_mul, and_self]⟩
  obtain ⟨M₀, u0⟩ := val_eq_of_galois_lem (f.rootSet_finite ℂ) (fun σ _ => TensorLiouvilleNs180.zmodZmodDef_8 σ) fun a m => ⟨f, linear_recurrence_eq_lem_96, (Polynomial.mem_rootSet.1 m).2⟩
  obtain ⟨c, two⟩ := IsCoreArithmeticEqPred2 finrank_eq_lem_10 f1 core_arithmetic_eq_lem_10620 core_arithmetic_eq_lem_13686 ch pl ((f.rootSet ℂ).ncard + (2 * D.n + 1) ^ D.n * D.n)
  have C0 : 0 < M₀ * (6 * c₀.factorial) * ((2 * D.n).factorial * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs) := by
    have := u0.1; have := Int.natAbs_pos.2 (matrix_det_ne_zero_of_sum_lem_6 D); positivity
  obtain ⟨a, nm⟩ := abelian_heights_le_lem_14 (D.n.factorial * (D.n + 1) ^ D.n * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs) _ c D.n C0
  obtain ⟨b, g⟩ := finrank_eq_lem_10.2 a
  refine ⟨b, fun x k hk cm => ?_⟩
  have ex := (core_arithmetic_le_lem_6338 D _ x (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 cm.1))).1
  have deriv_norm_integral_le_lem_2 := Nat.find_spec ex
  have mvpolyPolySumDef_62 := fun N' => Nat.find_min' ex (m := N')
  generalize Nat.find ex = N at deriv_norm_integral_le_lem_2 mvpolyPolySumDef_62
  refine ⟨N, ⟨_, matrix_linear_eq_lem_13516 cm.1, (matrix_linear_eq_lem_13516 cm.1).2.1, deriv_norm_integral_le_lem_2⟩, g _ _ ?_⟩
  have zmodDef_270 : {a | ∃ σ i, complexAnalyticDef_2 x σ i = a} = (fun q : IsPolynomialRingsEqPred490 D.n ℂ × Fin D.n => q.1 q.2) ''
      (Set.range (complexAnalyticDef_2 x) ×ˢ Set.univ) := Set.ext fun a => by simp
  have artinGaloisDef_670 := (ncard_le_lem_68 cm).1.prod (Set.finite_univ (α := Fin D.n))
  have cont_eq_lem_108 : (2 * D.n).factorial * (N * (matrix_linear_mem_lem_2370 D.L ℤ).det).natAbs ∣
      M₀ * (6 * c₀.factorial) * ((2 * D.n).factorial * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs) * N :=
    ⟨M₀ * (6 * c₀.factorial), by rw [Int.natAbs_mul, Int.natAbs_natCast]; ring⟩
  obtain ⟨_, _, two⟩ := two _ _ ((f.rootSet_finite ℂ).union (zmodDef_270.symm ▸ artinGaloisDef_670.image _ : {a | ∃ σ i, complexAnalyticDef_2 x σ i = a}.Finite))
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left ((congrArg Set.ncard zmodDef_270).trans_le ((Set.ncard_image_le artinGaloisDef_670).trans
      (Set.ncard_prod.trans_le (Nat.mul_le_mul (ncard_le_lem_68 cm).2 (by simp))))) _))
    (fun σ a m => m.imp (TensorLiouvilleNs180.zmodZmodDef_8 σ) fun ⟨ρ, i, e⟩ => ⟨ρ.trans σ, i, congrArg σ e⟩)
    (u0.convex_measure_prop_of_measurable_lem (det_abs_exists_lem_4 cm deriv_norm_integral_le_lem_2) (((dvd_mul_right _ _).mul_right _).mul_right N) cont_eq_lem_108 (mul_pos C0 deriv_norm_integral_le_lem_2.1))
  have submoduleMatrixSubmoduleDef := subset_adjoin ℚ (f.rootSet ℂ ∪ {a | ∃ σ i, complexAnalyticDef_2 x σ i = a})
  generalize adjoin ℚ (f.rootSet ℂ ∪ {a | ∃ σ i, complexAnalyticDef_2 x σ i = a}) = K at *
  have card_le_lem_444 : ∀ i, mvpoly_poly_eq_lem_10 x i ∈ K := fun i => (congrArg (· ∈ K) (inv_mul_cancel_left₀ I_ne_zero _)).mp
    (mul_mem (inv_mem (submoduleMatrixSubmoduleDef (.inl h_eq_hyp_2504))) (submoduleMatrixSubmoduleDef (.inr ⟨.refl ℂ, i, rfl⟩)))
  have step := fun p (v : ArtinGaloisNs2550 p) (h : ¬ p ∣ _ * N ∧ TensorLiouvilleNs180.One v K) =>
    have t : ¬ p ∣ 6 * c₀.factorial := fun z => h.1 (((z.mul_left M₀).mul_right _).mul_right N)
    have e := (S.C D).ex 3 v.σ three_pos dvd_rfl (h.2.polynomial_rings_exists_lem _ (submoduleMatrixSubmoduleDef (.inl linear_recurrence_eq_lem_228)))
    (e.1 x cm.1).imp fun x' m => And.intro (e.2 _ _ _ m.choose_spec.1 m.choose_spec.2)
      (fr p v x _ (not_le.1 fun z => t ((v.hp.1.dvd_factorial.2 z).mul_left 6)) h.2.1 (h.2.polynomial_rings_exists_lem _ (submoduleMatrixSubmoduleDef (.inl h_prime_eq_hyp_10))) cm
        (matrixDef_8 cm deriv_norm_integral_le_lem_2 v (fun z => t (z.mul_right _)) (fun z => h.1 (((Int.natCast_dvd.1 z).mul_left _).trans cont_eq_lem_108)) K
          (submoduleMatrixSubmoduleDef (.inl h_eq_hyp_2504)) card_le_lem_444 h.2).choose_spec x' _ m.choose_spec.1)
  obtain ⟨p, p', v, v', pp, h, h', e, le⟩ := two k hk.2.1
  obtain ⟨_, val_lt_lem_128, α, ⟨j, hα⟩, rfl, fα⟩ := step p v h
  obtain ⟨_, artin_galois_prop_lem_84, α', ⟨j', hα'⟩, rfl, h_step_hyp_27302⟩ := step p' v' h'
  obtain ⟨γ, hγ, eγ⟩ := (B.sep _ val_lt_lem_128.2.1 _ artin_galois_prop_lem_84.2.1).1 (matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_3008 val_lt_lem_128.2.2)
    (matrix_linear_prop_lem_1048 (B.model.ne x cm.1) fun i j => e _ (hk.2.2.2 i j))) artin_galois_prop_lem_84.2.2)
  replace eγ : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α' x = CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (submoduleDef_162 γ) (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α x) := eγ.trans (congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ) _).symm
  obtain ⟨β, hβ, h_step_hyp_13022⟩ := core_arithmetic_eq_lem_25606 hα
  obtain ⟨β', hβ', h_step_hyp_60926⟩ := core_arithmetic_eq_lem_25606 hα'
  have co := (Nat.coprime_primes v.hp.1 v'.hp.1).2 pp
  have e1 : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (β' * submoduleDef_162 γ) (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α x) = x := by rw [core_arithmetic_eq_lem_9512, ← eγ, artin_galois_exists_lem_722 h_step_hyp_60926]
  have h_step_hyp_32914 : submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 := (matrix_linear_eq_lem_8980 γ).2
  replace fα := fα _ _ (by simpa using co.symm.pow_left j') (complex_analytic_prop_lem_10 hβ' (artin_galois_eq_lem_4926 lv hγ)) e1
  replace h_step_hyp_27302 := h_step_hyp_27302 _ _ (by simpa using co.pow_left j) (complex_analytic_prop_lem_10 hβ (artin_galois_eq_lem_4926 lv (inv_mem hγ)))
    (by rw [core_arithmetic_eq_lem_9512, eγ, artin_galois_exists_lem_722 h_step_hyp_32914, artin_galois_exists_lem_722 h_step_hyp_13022])
  have hη := complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 hβ' (artin_galois_eq_lem_4926 lv hγ)) hα
  have h_step_hyp_9884 : β * submoduleDef_162 γ⁻¹ * α' * (β' * submoduleDef_162 γ * α) = 1 := by
    rw [mul_assoc β', mul_assoc, ← mul_assoc α', mul_eq_one_comm.1 h_step_hyp_60926, one_mul, mul_assoc, ← mul_assoc _ (submoduleDef_162 γ), h_step_hyp_32914, one_mul, h_step_hyp_13022]
  rw [← core_arithmetic_eq_lem_9512] at e1
  generalize β' * submoduleDef_162 γ * α = η, β * submoduleDef_162 γ⁻¹ * α' = η' at *
  obtain ⟨s, norm_sum_eq_lem_28⟩ := artinGaloisDef_260 D x cm.1 η hη.2.1 (isUnit_det_of_left_inverse h_step_hyp_9884).ne_zero e1
  have val_le_lem_230 := matrix_mem_lem_48 hη.2.1 e1 (.refl ℂ)
  have ev := fun a (m : a ∈ IsMvpolyPolyCoeffNeZeroPred η) => (poly_iff_lem_26.1 m).elim fun z w => submodule_abs_le_lem (linear_recurrence_mem_lem_48 cm.1 _) (submodule_abs_exists_lem_74 val_le_lem_230 a) w.2 w.1
  obtain ⟨A, hA⟩ := artin_galois_iff_lem_806.1 fun i j => (hη.2.2.choose_spec.2.2.2 i j).1
  obtain ⟨E, PolynomialRingsNs1206, CoreArithmeticNs3744, E2⟩ := matrix_linear_eq_lem_10600 a2 s norm_sum_eq_lem_28 v v' (fun a m => let ⟨u, u1, u0, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ev a m; mono_le_lem_54 v linear_recurrence_eq_lem_486 (fα u k a u0 linear_recurrence_eq_lem_500 u1))
    (fun a m => by
      obtain ⟨u, u1 : mvpolyPolyMvpolyDef_106 ℂ η *ᵥ u = a • u, u0, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ev a m
      have t := congrArg (mvpolyPolyMvpolyDef_106 ℂ η' *ᵥ ·) u1
      simp only [mulVec_mulVec, ← matrix_eq_lem_2100, h_step_hyp_9884, matrix_eq_lem_1778, one_mulVec, mulVec_smul] at t
      have := h_step_hyp_27302 u k a⁻¹ u0 linear_recurrence_eq_lem_500 ((eq_inv_smul_iff₀ (norm_ne_zero_iff.1 ((norm_sum_eq_lem_28 a m).trans_ne one_ne_zero))).2 t.symm)
      exact mono_le_lem_54 v' (k := -k) (by rwa [abs_neg]) (by rw [_root_.zpow_neg, ← this, map_inv₀, inv_inv]))
    (j := j + j') (A := (p ^ j' * p' ^ j : ℤ) • A) (Matrix.ext fun i l => by
      have : ((A i l : ℚ) : ℂ) = (((p' ^ j' * 1 * p ^ j : ℕ) * η i l : ℚ) : ℂ) := congrArg _ (congrFun₂ hA i l)
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast at this ⊢
      rw [this]; ring)
    (κ := fun a => Classical.epsilon fun k : ℤ => v.ν a = v.ν p ^ k) fun a z => wt (linear_recurrence_mem_lem_48 cm.1 (.refl ℂ)) val_le_lem_230
      fun u k u0 _ u1 core_arithmetic_eq_lem_20322 => zpow_right_injective₀ (v.ν.pos (Nat.cast_ne_zero.2 v.hp.1.ne_zero)) (TensorLiouvilleNs180.val_le_of_mvpoly_poly_lem v).ne
        ((fα u k a u0 core_arithmetic_eq_lem_20322 u1).symm.trans (Classical.epsilon_spec (p := fun k : ℤ => v.ν a = v.ν p ^ k) ⟨k, fα u k a u0 core_arithmetic_eq_lem_20322 u1⟩))
  obtain ⟨N', n1, polynomial_rings_not_lem_24⟩ := den cm deriv_norm_integral_le_lem_2 (((v.hp.1.coprime_iff_not_dvd.2 fun z => h.1 (z.mul_left _)).mul_left
    (v'.hp.1.coprime_iff_not_dvd.2 fun z => h'.1 (z.mul_left _))).symm) PolynomialRingsNs1206 (by rw [IsPolyCoeffNatDegNeZeroPred, ← matrix_linear_eq_zero_lem_1314]; exact E2)
  have := hk.2.1
  exact nm _ _ _ _ finrank_pos deriv_norm_integral_le_lem_2.1 ((mvpolyPolySumDef_62 N' polynomial_rings_not_lem_24).trans n1) CoreArithmeticNs3744 le

theorem mvpoly_poly_coeff_le_lem_2 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {k y} (h : C.ArtinGaloisNs846 k y) : ∃ η, C.PolynomialRingsNs56 k y η := by
  obtain ⟨j, a : C.θ 3 y j ≠ 0⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h.1)
  have := h.2.1
  obtain ⟨M, M0, e⟩ := prod_lt_lem_56 (Set.finite_range fun i => C.θ 3 y i / C.θ 3 y j) (Set.forall_mem_range.2 fun i =>
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, h.2.2.2 i j⟩ : k)).algHom k.val)
  have m := fun i => mul_mem (k.natCast_mem M) (h.2.2.2 i j)
  obtain ⟨B, hB⟩ := (Set.finite_range fun q : (k →ₐ[ℚ] ℂ) × _ => ‖q.1 ⟨_, m q.2⟩‖).bddAbove
  refine ⟨|B|, abs_nonneg B, M / C.θ 3 y j, div_ne_zero (Nat.cast_ne_zero.2 M0.ne') a, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨m i, e _ ⟨i, rfl⟩, fun σ => (hB ⟨(σ.toRingHom.toRatAlgHom.comp k.val, i), rfl⟩).trans
    (by linarith [le_abs_self B, Real.add_one_le_exp |B|])⟩
theorem artin_galois_eq_lem_656 (en : Top.IsArtinGaloisExistsPred26) (dg : Top.IsFinrankExistsPred132) (cd : Top.IsArtinGaloisExistsPred522) (S : WittSubspaceNs1120) (h : ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → IsFinrankExistsPred8 S D) (D : PolynomialRingsNs280) : IsFinrankExistsPred8 S D := by
  obtain ⟨D', α, z, U, l, ⟨-, E, p, s, -⟩, -⟩ := en D
  obtain ⟨a, h⟩ := h D' ⟨E, p, s⟩
  obtain ⟨b, dg⟩ := dg D D' (S.C D) (S.C D') α z l
  obtain ⟨c, cd⟩ := cd D D' α z l
  refine ⟨((b + 1 + 1 + 1) * a + 1 + 1) * c, fun y k i cm => ?_⟩
  obtain ⟨η, hη⟩ := mvpoly_poly_coeff_le_lem_2 _ i
  obtain ⟨k', -, d, i', -⟩ := dg y k η i hη
  obtain ⟨N', x', n'⟩ := h _ k' i' ⟨i'.1, submodule_eq_zero_lem_50.2 fun φ ψ => by
    have c : ∀ (ψ : ℝ →ₗ[ℚ] ℚ) x, ad D'.L ℚ (ψ ∘ z) *ᵥ α *ᵥ x = 0 := fun ψ x => by
      rw [← submodule_mem_lem_92, ← matrix_eq_lem_1592, mulVec_mulVec, l.cen.1, zero_mulVec, core_arithmetic_eq_lem_3960]
    have d : ∀ ψ : ℝ →ₗ[ℚ] ℚ, ψ ∘ (submoduleMatrixMatrixDef_2 α *ᵥ y + z) = α *ᵥ (ψ ∘ y) + ψ ∘ z := fun ψ => by
      rw [← matrix_iff_lem_134]; exact funext fun _ => ψ.map_add _ _
    rw [d, d, matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, c, ← MatrixLinearNs2806.matrix_linear_le_of_matrix_lem_2 l.lie, submodule_eq_zero_lem_50.1 cm.2, submodule_eq_zero_lem_50.1 l.cen.2, matrix_eq_lem_1910, c]
    simp⟩
  obtain ⟨N, x, n⟩ := cd y i.1 N' x'
  refine ⟨N, x, ?_⟩
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have x0 : (2 : ℝ) ≤ finrank ℚ k + 2 := by linarith
  have x1 := x0.trans_eq (pow_one _).symm
  have core_arithmetic_le_lem_1694 : (finrank ℚ k' : ℝ) ≤ _ := (show (finrank ℚ k' : ℝ) ≤ b * finrank ℚ k by exact_mod_cast d).trans
    ((mul_le_mul (artin_galois_le_lem_3698 x0 b) (le_add_of_nonneg_right zero_le_two) linear_recurrence_eq_lem_476 (by positivity)).trans_eq (pow_succ _ _).symm)
  have y2 : (N' : ℝ) ≤ _ := (show (N' : ℝ) ≤ (finrank ℚ k' + 2 : ℝ) ^ a by exact_mod_cast n').trans
    (matrix_linear_le_lem_414 (by positivity) (matrix_linear_le_lem_944 x0 core_arithmetic_le_lem_1694 x1) a)
  exact_mod_cast (show (N : ℝ) ≤ (N' + 2 : ℝ) ^ c by exact_mod_cast n).trans (matrix_linear_le_lem_414 (by positivity) (matrix_linear_le_lem_944 x0 y2 x1) c)
end PureShimura.LinearRecurrenceNs164
