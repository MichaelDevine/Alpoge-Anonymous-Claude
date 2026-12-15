import Proofs.ComplexAnalytic.GCoreArithmeticNs1836
import Proofs.ComplexAnalytic.ComplexAnalyticNs6MvpolyPolyExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.G
open Matrix Filter Topology PureShimura.ComplexAnalyticNs6 MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428
open MvPolynomial (eval rename)
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2)

namespace ComplexAnalyticNs186
theorem complex_analytic_eq_zero_of_det_lem {n : ℕ} {P A : CoreArithmeticNs1920 n ℂ} (hP : P * P = P) (u : IsUnit A.det) (h : (1 - P) * A * P = 0) :
    (1 - P) * A⁻¹ * P = 0 := by
  have st : ∀ B ∈ LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - P, P)),
      LinearMap.mulLeft ℂ A B ∈ LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - P, P)) := fun B (e : (1 - P) * B * P = 0) => by
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    show (1 - P) * (A * B) * P = 0
    rw [← mul_assoc, mul_assoc _ B, e, ← mul_assoc, h, zero_mul]
  obtain ⟨B, e⟩ := LinearMap.surjective_of_injective (f := (LinearMap.mulLeft ℂ A).restrict st) (fun B B' e =>
    Subtype.ext (((isUnit_iff_isUnit_det A).2 u).mul_left_cancel (congrArg Subtype.val e)))
    ⟨1, show (1 - P) * 1 * P = 0 by rw [mul_one, sub_mul, one_mul, hP, sub_self]⟩
  rw [inv_eq_right_inv (show A * B.1 = 1 from congrArg Subtype.val e)]
  exact B.2

theorem complex_analytic_mem_lem {D : PolynomialRingsNs280} (ch : N.PolynomialRingsMapsNs) (aut : N.IsArtinGaloisExistsPred448) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) {G : CoreArithmeticNs1920 D.n ℂ} (u : IsUnit G.det)
    (h : (1 - D.mvpoly_poly_coeff_ne_zero_lem y) * G * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = 0) :
    D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * G⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem y = G⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem y ∧ D.mvpoly_poly_coeff_ne_zero_lem y * G⁻¹⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = G⁻¹⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ := by
  have a := complex_analytic_eq_zero_lem_12 ch aut hy
  have b := ((aut D).1 _ (((aut D).2.2 _ WittSubspaceNs1056.matrix_linear_mem_lem_1022).2.1 (-D.co D.y₀ y) (by
    rw [mulVec_neg, (((ch D).1 _ WittSubspaceNs1056.matrix_linear_mem_lem_1022).2 y hy).1]))).1
  generalize D.e2 (-D.co D.y₀ y) = E at a b
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h
  refine ⟨?_, by rw [nonsing_inv_nonsing_inv _ u, ← h]⟩
  have c := complex_analytic_eq_zero_of_det_lem (A := E * G) (WittSubspaceNs1056.matrix_linear_eq_zero_lem_112 D.mem) (det_mul E G ▸ b.mul u) (by
    rw [← mul_assoc, mul_assoc _ G, h, ← mul_assoc, ← mul_assoc, a, zero_mul, zero_mul])
  rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at a
  have d := congrArg (· * (E * D.mvpoly_poly_coeff_ne_zero_lem y)) c
  simp only [zero_mul] at d
  rw [mul_assoc, ← a, Matrix.mul_inv_rev, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ b, sub_mul, one_mul,
    sub_eq_zero, ← mul_assoc] at d
  exact d.symm

theorem complex_analytic_eq_of_mvpoly_poly_lem_2 {A κ : Type} [Fintype κ] {θ : A → κ → ℂ} {c₀ : κ} {y : A} (n : θ y c₀ ≠ 0) {Q : MvPolynomial κ ℂ} {w : ℕ}
    (q : Q.IsHomogeneous w) : eval (θ y) Q = θ y c₀ ^ w * eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ y) Q := by
  rw [← OptimalSubvarieties.MatrixLinearNs1428.artin_galois_eq_zero_of_mvpoly_poly_lem_26 q]
  exact congrArg (eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_66 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : MatrixLinearNs2372.F.ArtinGaloisNs80 X θ 𝒯) {c₀ : κ}
    {T : Finset κ} (hT : T ∈ 𝒯) {h : MvPolynomial κ ℂ} {w : ℕ} (q : h.IsHomogeneous w)
    (h0 : ∀ x, eval x h ≠ 0 → x c₀ ≠ 0 ∧ ∏ i ∈ T, x i ≠ 0) (z : Option κ → ℂ)
    (hz : ∀ f, (∀ y ∈ X, eval (θ y) h ≠ 0 → eval (schemesCurvesDef_798 θ c₀ h y) f = 0) → eval z f = 0) :
    ∃ y ∈ X, eval (θ y) h ≠ 0 ∧ schemesCurvesDef_798 θ c₀ h y = z := by
  have r : ∀ y P, eval (schemesCurvesDef_798 θ c₀ h y) (rename some P) = eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ y) P := fun y P => MvPolynomial.eval_rename _ _ _
  have a1 := hz (.X (some c₀) - 1) fun y _ n => by
    rw [map_sub, map_one, MvPolynomial.eval_X, sub_eq_zero]
    exact div_self (h0 _ n).1
  have a2 := hz (rename some h * .X none - 1) fun y _ n => by
    rw [map_sub, map_one, map_mul, MvPolynomial.eval_X, r, sub_eq_zero]
    exact mul_inv_cancel₀ (right_ne_zero_of_mul (complex_analytic_eq_of_mvpoly_poly_lem_2 (h0 _ n).1 q ▸ n))
  rw [map_sub, map_one, sub_eq_zero] at a1 a2
  rw [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X] at a2
  rw [MvPolynomial.eval_X] at a1
  have a3 := left_ne_zero_of_mul_eq_one a2
  obtain ⟨y, hy, s, -, e⟩ := m.image (z ∘ some) (fun e => (h0 _ a3).1 (congrFun e c₀)) ⟨T, hT, (h0 _ a3).2⟩
    fun k P p v => (MvPolynomial.eval_rename _ _ _).symm.trans (hz _ fun y hy n => (r y P).trans
      ((mul_eq_zero.1 ((complex_analytic_eq_of_mvpoly_poly_lem_2 (h0 _ n).1 p).symm.trans (v y hy))).resolve_left (pow_ne_zero _ (h0 _ n).1)))
  have polynomial_rings_le_lem_1128 : MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ y = z ∘ some := funext fun k => by
    rw [e, eq_inv_of_mul_eq_one_left ((congrFun e c₀).symm.trans a1)]
    exact div_eq_inv_mul _ _
  refine ⟨y, hy, right_ne_zero_of_mul (OptimalSubvarieties.MatrixLinearNs1428.artin_galois_eq_zero_of_mvpoly_poly_lem_26 q s (θ y) ▸ e ▸ a3), funext ?_⟩
  rintro (_ | k)
  · exact (congrArg (fun x => (eval x h)⁻¹) polynomial_rings_le_lem_1128).trans (eq_inv_of_mul_eq_one_right a2).symm
  · exact congrFun polynomial_rings_le_lem_1128 k
end ComplexAnalyticNs186

open ComplexAnalyticNs186 in
theorem artinGaloisDef_1108 (ch : N.PolynomialRingsMapsNs) (aut : N.IsArtinGaloisExistsPred448) (matrix_linear_mem_lem_394 : CombinatoricsGraphNs1064.IsDetEventuallyPred) (finrankDef_12 : ArtinGaloisStruct8) (polynomial_rings_eq_lem_2490 : IsMatrixDetDerivEqPred) : CoreArithmeticNs1694 := by
  intro D M κ _ θ 𝒯 hM h3 hB c y₁ hy₁
  classical
  obtain ⟨𝓗, hH, deriv_sum_eq_of_coeff_lem, -, artin_galois_prop_lem_1672⟩ := finrankDef_12 D c
  have mvpolyPolyIdealDef_20 := fun v core_arithmetic_eq_lem_15176 => (c.bij.1 v core_arithmetic_eq_lem_15176).1
  obtain ⟨a, matrix_linear_eq_lem_13958⟩ : ∃ a : D.core_arithmetic_eq_of_matrix_lem_476 M → (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ γ, a γ = fun v => c.cd (arithmeticAction γ.1 (c.pt v)) :=
    ⟨_, fun _ => rfl⟩
  have pa : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ c.pt (a γ v) = arithmeticAction γ.1 (c.pt v) ∧ DifferentiableAt ℂ (a γ) v := fun γ v core_arithmetic_eq_lem_15176 => by
    have := c.bij.2 _ (WittSubspaceNs1056.polynomial_rings_mem_lem_578 (WittSubspaceNs1056.combinatorics_graph_le_lem_676 γ.2) (mvpolyPolyIdealDef_20 v core_arithmetic_eq_lem_15176))
    rw [matrix_linear_eq_lem_13958]
    exact ⟨this.1, this.2.1, (c.artin_galois_prop_lem_1672 _ (WittSubspaceNs1056.combinatorics_graph_le_lem_676 γ.2) v core_arithmetic_eq_lem_15176).differentiableAt⟩
  have matrix_linear_eq_lem_6810 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((artin_galois_prop_lem_1672 _).1 ((hH F).1 h).1).congr c.op.1 fun v core_arithmetic_eq_lem_15176 => congrArg F (c.bij.1 v core_arithmetic_eq_lem_15176).2
  have up : ∀ φ ∈ D.IsNormAbsExistsPred8, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (core_arithmetic_mem_lem_1202 h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have h_step_hyp_56342 : ∀ k, (fun v => θ (c.pt v) k) ∈ 𝓗 := fun k => up _ (hB.artin_galois_prop_lem_1672 k)
  obtain ⟨v1, hv1, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y₁ := ⟨_, (c.bij.2 _ hy₁).1, (c.bij.2 _ hy₁).2.1⟩
  obtain ⟨c₀, t0⟩ := Function.ne_iff.1 (hB.model.ne _ hy₁)
  obtain ⟨T, hT, t1⟩ := hB.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ hy₁
  obtain ⟨f, inj⟩ := artin_galois_eq_lem_7100 hB (fun k => matrix_linear_eq_lem_6810 _ (h_step_hyp_56342 k)) hv1 t0
  obtain ⟨k₀, linear_recurrence_eq_lem_476, full⟩ := hB.full
  have f1 : ∀ {w φ}, D.ArtinGaloisNs1316 M w φ → ∀ γ, ∀ v ∈ c.Ω, φ (c.pt (a γ v)) = D.detDef_26 (IsAbsPropPred2 D γ.1) (c.pt v) ^ w * φ (c.pt v) :=
    fun h γ v core_arithmetic_eq_lem_15176 => by rw [(pa γ v core_arithmetic_eq_lem_15176).2.1]; exact h.2 _ γ.2 _ (mvpolyPolyIdealDef_20 v core_arithmetic_eq_lem_15176)
  have f2 : ∀ w, ∀ F ∈ 𝓗, (∀ γ, ∀ v ∈ c.Ω, F (a γ v) = (D.detDef_26 (IsAbsPropPred2 D γ.1) (c.pt v) ^ k₀) ^ w * F v) →
      ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous w ∧ ∀ v ∈ c.Ω, F v = eval (θ (c.pt v)) Q := fun w F x x' => by
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x, fun γ hγ y hy => by
      have := x' ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      simp only [matrix_linear_eq_lem_13958, (c.bij.2 y hy).2.1, ← pow_mul] at this
      exact this⟩
    exact ⟨Q, witt_subspace_eq_lem_336, fun v core_arithmetic_eq_lem_15176 => (congrArg F (c.bij.1 v core_arithmetic_eq_lem_15176).2).symm.trans (core_arithmetic_exists_lem_182 _ (mvpolyPolyIdealDef_20 v core_arithmetic_eq_lem_15176))⟩
  have val_fld_632 : ∀ k, D.ArtinGaloisNs1316 M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have h_mem_hyp_3918 : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.detDef_26 (IsAbsPropPred2 D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => f1 (val_fld_632 k)
  have ideal_zmod_eventually_lem : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ v ∈ c.Ω, D.detDef_26 (IsAbsPropPred2 D γ.1) (c.pt v) ^ k₀ ≠ 0 := fun γ v core_arithmetic_eq_lem_15176 z =>
    hB.model.ne _ (mvpolyPolyIdealDef_20 _ (pa γ v core_arithmetic_eq_lem_15176).1) (funext fun k => (h_mem_hyp_3918 k γ v core_arithmetic_eq_lem_15176).trans (by rw [z, zero_mul]; rfl))
  obtain ⟨j, IsPrimeAbsMemPred, g1, g2, coreArithmeticDef_2204⟩ := ((tendsto_id.const_mul_atTop' linear_recurrence_eq_lem_476).eventually (matrix_linear_mem_lem_394 D M hM h3 _ hy₁)).exists
  have artin_galois_eq_lem_10278 : ∀ γ, ∀ v ∈ c.Ω, IsPrimeAbsMemPred (c.pt (a γ v)) = (D.detDef_26 (IsAbsPropPred2 D γ.1) (c.pt v) ^ k₀) ^ j • (IsAbsPropPred2 D γ.1 * IsPrimeAbsMemPred (c.pt v)) :=
    fun γ v core_arithmetic_eq_lem_15176 => by rw [(pa γ v core_arithmetic_eq_lem_15176).2.1, ← pow_mul]; exact (coreArithmeticDef_2204 _ (mvpolyPolyIdealDef_20 v core_arithmetic_eq_lem_15176)).2 _ γ.2
  have mG : MatrixLinearNs382 𝓗 fun v => IsPrimeAbsMemPred (c.pt v) := fun i l => up _ (g1 i l)
  have sum_prop_of_coeff_lem : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 M, (IsAbsPropPred2 D γ.1).det ^ 2 = 1 := fun γ => by
    rw [IsAbsPropPred2, ← Int.cast_det, ← Int.cast_pow, Int.isUnit_sq (Matrix.isUnits_det_units _), Int.cast_one]
  obtain ⟨x, hx⟩ : ∃ x : κ → (Fin c.N → ℂ) → ℂ, ∀ k v, x k v = θ (c.pt v) k * (θ (c.pt v) c₀)⁻¹ := ⟨_, fun _ _ => rfl⟩
  have matrixLinearDef_1328 : ∀ v k, MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt v) k = x k v := fun v k => (div_eq_mul_inv _ _).trans (hx k v).symm
  have IsMvpolyPolyMvpolyLePred2 : ∀ γ, ∀ v ∈ c.Ω, MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt (a γ v)) = MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt v) := fun γ v core_arithmetic_eq_lem_15176 => funext fun k => by
    rw [MatrixLinearNs2372.F.linear_recurrence_le_lem, h_mem_hyp_3918 _ γ v core_arithmetic_eq_lem_15176, h_mem_hyp_3918 _ γ v core_arithmetic_eq_lem_15176, mul_div_mul_left _ _ (ideal_zmod_eventually_lem γ v core_arithmetic_eq_lem_15176)]; rfl
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : (Fin c.N → ℂ) → Matrix (Fin c.N) (Fin c.N) ℂ, ∀ v k p,
    J v k p = fderiv ℂ (x (f k)) v (Pi.single p 1) := ⟨fun v => of _, fun _ _ _ => rfl⟩
  have IsProdLePred14 : ∀ (φ : (Fin c.N → ℂ) → ℂ) v w, fderiv ℂ φ v w = ∑ p, fderiv ℂ φ v (Pi.single p 1) * w p := fun φ v w => by
    conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have core_arithmetic_eq_lem_13294 : ∀ v w k, fderiv ℂ (x (f k)) v w = (J v *ᵥ w) k := fun v w k =>
    (IsProdLePred14 _ v w).trans (Finset.sum_congr rfl fun p _ => by rw [← matrix_eq_zero_lem_168])
  have matrixDef_332 : ∀ k, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → AnalyticAt ℂ (x k) v := fun k v core_arithmetic_eq_lem_15176 n => by
    rw [funext (hx k)]
    exact (matrix_linear_eq_lem_6810 _ (h_step_hyp_56342 _) v core_arithmetic_eq_lem_15176).mul ((matrix_linear_eq_lem_6810 _ (h_step_hyp_56342 _) v core_arithmetic_eq_lem_15176).inv n)
  obtain ⟨ArtinGaloisNs2734, coreArithmeticDef_1512, ideal_mem_lem_64, primeSpectrumIdealPrimeSpectrumDef_10⟩ : ∃ ArtinGaloisNs2734 ∈ 𝓗, (∀ γ, ∀ v ∈ c.Ω, ArtinGaloisNs2734 (a γ v) = D.detDef_26 (IsAbsPropPred2 D γ.1) (c.pt v) ^ ((c.N + 1) * k₀ + 1) * ArtinGaloisNs2734 v) ∧
      ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → ArtinGaloisNs2734 v = θ (c.pt v) c₀ ^ (c.N + 1) * (J v).det := by
    have := polynomial_rings_eq_lem_2490 D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => val_fld_632 _
    refine ⟨_, up _ this.1, f1 this, fun v core_arithmetic_eq_lem_15176 n => ?_⟩
    beta_reduce
    rw [(c.bij.1 v core_arithmetic_eq_lem_15176).2]
    refine det_card_eq_lem_6 _ (fun k => x (f k) v) _ _ rfl fun k => congrArg₂ (Fin.cons (α := fun _ => ℂ)) (by rw [hx, inv_mul_cancel_right₀ n]; rfl)
      (funext fun p => ?_)
    have a0 := matrix_linear_eq_lem_6810 _ (h_step_hyp_56342 c₀) v core_arithmetic_eq_lem_15176
    have : (fun y => θ (c.pt y) (f k)) =ᶠ[𝓝 v] (fun y => θ (c.pt y) c₀) * x (f k) :=
      (a0.continuousAt.eventually_ne n).mono fun y hy => by rw [Pi.mul_apply, hx, mul_comm, inv_mul_cancel_right₀ hy]
    rw [matrix_eq_zero_lem_168]
    exact (congrArg (· (Pi.single p 1)) (this.fderiv_eq.trans (fderiv_mul a0.differentiableAt
      (matrixDef_332 _ v core_arithmetic_eq_lem_15176 n).differentiableAt)) :)
  obtain ⟨P, p1, p2⟩ := f2 (j * D.n * 2 + ((c.N + 1) * k₀ + 1)) _ (mul_mem (pow_mem mG.det 2) (pow_mem coreArithmeticDef_1512 k₀))
    fun γ v core_arithmetic_eq_lem_15176 => by
      simp only [Pi.mul_apply, Pi.pow_apply, artin_galois_eq_lem_10278 γ v core_arithmetic_eq_lem_15176, det_smul, det_mul, Fintype.card_fin, mul_pow, sum_prop_of_coeff_lem, ideal_mem_lem_64 γ v core_arithmetic_eq_lem_15176]
      ring
  obtain ⟨w, hp, hw, h0, log_height_discr_finrank_exists_lem, artin_galois_eq_lem_8148⟩ : ∃ (w : ℕ) (hp : MvPolynomial κ ℂ), hp.IsHomogeneous w ∧
      (∀ x, eval x hp ≠ 0 → x c₀ ≠ 0 ∧ ∏ i ∈ T, x i ≠ 0) ∧ (fun v => eval (θ (c.pt v)) hp) ∈ 𝓗 ∧ ∀ v ∈ c.Ω,
        eval (θ (c.pt v)) hp = (IsPrimeAbsMemPred (c.pt v)).det ^ 2 * ArtinGaloisNs2734 v ^ k₀ * (θ (c.pt v) c₀ * ∏ i ∈ T, θ (c.pt v) i) := by
    have q := p1.mul ((MvPolynomial.isHomogeneous_X ℂ c₀).mul (MvPolynomial.IsHomogeneous.prod T (fun i => .X i)
      (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℂ i))
    refine ⟨_, _, q, fun x n => ?_, up _ ((full _ _).2 ⟨_, q, fun _ _ => rfl⟩).1, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    · simp only [map_mul, map_prod, MvPolynomial.eval_X] at n
      exact mul_ne_zero_iff.1 (right_ne_zero_of_mul n)
    · simp only [map_mul, map_prod, MvPolynomial.eval_X, ← p2 v core_arithmetic_eq_lem_15176, Pi.mul_apply, Pi.pow_apply]
  clear p1 p2 ideal_mem_lem_64 val_fld_632 f1 full
  have logHeightFinrankDef_2 : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt (a γ v))) hp = (D.detDef_26 (IsAbsPropPred2 D γ.1) (c.pt v) ^ k₀) ^ w * eval (θ (c.pt v)) hp :=
    fun γ v core_arithmetic_eq_lem_15176 => by
      rw [← OptimalSubvarieties.MatrixLinearNs1428.artin_galois_eq_zero_of_mvpoly_poly_lem_26 hw]
      exact congrArg (eval · hp) (funext fun k => h_mem_hyp_3918 k γ v core_arithmetic_eq_lem_15176)
  have combinatorics_graph_mem_lem_360 : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → eval (θ (c.pt (a γ v))) hp ≠ 0 := fun γ v core_arithmetic_eq_lem_15176 n =>
    logHeightFinrankDef_2 γ v core_arithmetic_eq_lem_15176 ▸ mul_ne_zero (pow_ne_zero _ (ideal_zmod_eventually_lem γ v core_arithmetic_eq_lem_15176)) n
  obtain ⟨𝓠, le, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := mvpoly_poly_exists_lem_126 c.op.1 matrix_linear_eq_lem_6810 deriv_sum_eq_of_coeff_lem log_height_discr_finrank_exists_lem
  have poly : ∀ φ ∈ 𝓠, (∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → φ (a γ v) = φ v) → ∃ A, ∀ v ∈ c.Ω,
      eval (θ (c.pt v)) hp ≠ 0 → φ v = eval (schemesCurvesDef_798 θ c₀ hp (c.pt v)) A := fun φ m i => by
    obtain ⟨e, F, mF, IsArtinGaloisLtPred82⟩ := (witt_subspace_eq_lem_336 _ m).2.2
    obtain ⟨Q, r1, r2⟩ := f2 (w * (e + 1)) _ (mul_mem mF log_height_discr_finrank_exists_lem) fun γ v core_arithmetic_eq_lem_15176 => by
      rw [Pi.mul_apply, Pi.mul_apply]
      by_cases n : eval (θ (c.pt v)) hp = 0
      · simp [logHeightFinrankDef_2 γ v core_arithmetic_eq_lem_15176, n]
      · rw [← IsArtinGaloisLtPred82 v core_arithmetic_eq_lem_15176 n, ← IsArtinGaloisLtPred82 _ (pa γ v core_arithmetic_eq_lem_15176).1 (combinatorics_graph_mem_lem_360 γ v core_arithmetic_eq_lem_15176 n), i γ v core_arithmetic_eq_lem_15176 n, logHeightFinrankDef_2 γ v core_arithmetic_eq_lem_15176, pow_mul _ w]
        ring
    refine ⟨rename some Q * .X none ^ (e + 1), fun v core_arithmetic_eq_lem_15176 n => ?_⟩
    have n0 := (h0 _ n).1
    have matrix_linear_le_lem_238 := r2 v core_arithmetic_eq_lem_15176
    rw [Pi.mul_apply, ← IsArtinGaloisLtPred82 v core_arithmetic_eq_lem_15176 n, complex_analytic_eq_of_mvpoly_poly_lem_2 n0 r1, mul_assoc, ← pow_succ, complex_analytic_eq_of_mvpoly_poly_lem_2 n0 hw, mul_pow, pow_mul, mul_left_comm] at matrix_linear_le_lem_238
    rw [map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_rename]
    show _ = eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt v)) Q * (eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt v)) hp)⁻¹ ^ (e + 1)
    rw [← mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ n0)) matrix_linear_le_lem_238, inv_pow,
      mul_inv_cancel_right₀ (pow_ne_zero _ (right_ne_zero_of_mul (complex_analytic_eq_of_mvpoly_poly_lem_2 n0 hw ▸ n)))]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero linear_recurrence_eq_lem_476.ne'
  have n1 : ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → (IsPrimeAbsMemPred (c.pt v)).det ≠ 0 ∧ IsUnit (J v).det := fun v core_arithmetic_eq_lem_15176 n => by
    have := mul_ne_zero_iff.1 (left_ne_zero_of_mul (artin_galois_eq_lem_8148 v core_arithmetic_eq_lem_15176 ▸ n))
    exact ⟨fun e => this.1 (by rw [e, sq, zero_mul]), Ne.isUnit fun e => this.2 (by
      rw [primeSpectrumIdealPrimeSpectrumDef_10 v core_arithmetic_eq_lem_15176 (h0 _ n).1, e, mul_zero, pow_succ, mul_zero])⟩
  have m0 := le (h_step_hyp_56342 c₀)
  have m1 := le mG.det
  have log_sum_prod_exists_lem := le coreArithmeticDef_1512
  have matrix_linear_ne_zero_lem_350 := le (prod_mem (t := T) fun i _ => h_step_hyp_56342 i)
  have abelian_heights_eq_lem_2914 := core_arithmetic_exists_lem_182 (fun v => θ (c.pt v) c₀) _ (mul_mem (mul_mem (pow_mem m1 2) (pow_mem log_sum_prod_exists_lem (k' + 1))) matrix_linear_ne_zero_lem_350) fun v core_arithmetic_eq_lem_15176 _ => by
    simp only [artin_galois_eq_lem_8148 v core_arithmetic_eq_lem_15176, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]; ring
  obtain ⟨G, hG⟩ : ∃ G : (Fin c.N → ℂ) → CoreArithmeticNs1920 D.n ℂ, G = fun v => (θ (c.pt v) c₀ ^ j)⁻¹ • IsPrimeAbsMemPred (c.pt v) := ⟨_, rfl⟩
  have val_fld_1812 : MatrixLinearNs382 𝓠 G := by
    simp only [hG, ← inv_pow]
    exact MatrixLinearNs382.smul (pow_mem abelian_heights_eq_lem_2914 j) fun i l => le (mG i l)
  have derivSumDef_2 : ∀ v, eval (θ (c.pt v)) hp ≠ 0 → (G v).det * (θ (c.pt v) c₀ ^ j) ^ D.n = (IsPrimeAbsMemPred (c.pt v)).det := fun v n => by
    rw [hG, det_smul, Fintype.card_fin, inv_pow, mul_comm, mul_inv_cancel_left₀ (pow_ne_zero _ (pow_ne_zero _ (h0 _ n).1))]
  have convexMeasureDef_106 : ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → IsUnit (G v).det := fun v core_arithmetic_eq_lem_15176 n =>
    (left_ne_zero_of_mul (derivSumDef_2 v n ▸ (n1 v core_arithmetic_eq_lem_15176 n).1)).isUnit
  have val_fld_5106 := complex_analytic_eq_of_matrix_det_lem val_fld_1812 (core_arithmetic_exists_lem_182 _ _ (mul_mem (pow_mem (pow_mem m0 j) D.n) (mul_mem (mul_mem m1 (pow_mem log_sum_prod_exists_lem (k' + 1)))
    (mul_mem m0 matrix_linear_ne_zero_lem_350))) fun v core_arithmetic_eq_lem_15176 n => by
      simp only [artin_galois_eq_lem_8148 v core_arithmetic_eq_lem_15176, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, ← mul_assoc, derivSumDef_2 v n]; ring)
  have IsMatrixLinearLePred76 : ∀ k, x k ∈ 𝓠 := fun k => funext (hx k) ▸ mul_mem (le (h_step_hyp_56342 k)) abelian_heights_eq_lem_2914
  have val_fld_2816 : MatrixLinearNs382 𝓠 J := fun k p => by
    simp only [matrix_eq_zero_lem_168]
    exact (witt_subspace_eq_lem_336 _ (IsMatrixLinearLePred76 _)).2.1 _
  have val_fld_4138 := complex_analytic_eq_of_matrix_det_lem val_fld_2816 (core_arithmetic_exists_lem_182 _ _ (mul_mem (pow_mem m0 (c.N + 1)) (mul_mem (mul_mem (pow_mem m1 2) (pow_mem log_sum_prod_exists_lem k'))
    (mul_mem m0 matrix_linear_ne_zero_lem_350))) fun v core_arithmetic_eq_lem_15176 n => by
      simp only [artin_galois_eq_lem_8148 v core_arithmetic_eq_lem_15176, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
      rw [← mul_assoc, mul_comm (det _), ← primeSpectrumIdealPrimeSpectrumDef_10 v core_arithmetic_eq_lem_15176 (h0 _ n).1]; ring)
  obtain ⟨X, hX⟩ : ∃ X : Fin c.N → (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ k v, X k v = (J v)⁻¹ *ᵥ Pi.single k 1 :=
    ⟨_, fun _ _ => rfl⟩
  have mvpolyPolyProdDef_8 : ∀ k p, (fun v => X k v p) ∈ 𝓠 := fun k p => by
    simp only [hX, mulVec_single_one]
    exact val_fld_4138 p k
  have finrankDef_12 : ∀ k, ∀ φ ∈ 𝓠, (fun v => fderiv ℂ φ v (X k v)) ∈ 𝓠 := fun k φ m => by
    rw [funext fun v => IsProdLePred14 φ v (X k v)]
    exact sum_mem_lem_2140 _ fun p => mul_mem ((witt_subspace_eq_lem_336 _ m).2.1 _) (mvpolyPolyProdDef_8 k p)
  have polynomial_rings_eq_lem_5734 : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → ∀ φ ∈ 𝓠, ∀ ψ, (∀ y ∈ c.Ω, φ (a γ y) = ψ y) → ∀ z,
      fderiv ℂ φ (a γ v) (fderiv ℂ (a γ) v z) = fderiv ℂ ψ v z := fun γ v core_arithmetic_eq_lem_15176 n φ m ψ e z => by
    have : φ ∘ a γ =ᶠ[𝓝 v] ψ := mem_of_superset (c.op.1.mem_nhds core_arithmetic_eq_lem_15176) e
    rw [← this.fderiv_eq, fderiv_comp v ((witt_subspace_eq_lem_336 _ m).1 _ (pa γ v core_arithmetic_eq_lem_15176).1 (combinatorics_graph_mem_lem_360 γ v core_arithmetic_eq_lem_15176 n)).differentiableAt (pa γ v core_arithmetic_eq_lem_15176).2.2]
    rfl
  have iX : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → ∀ k, X k (a γ v) = fderiv ℂ (a γ) v (X k v) := fun γ v core_arithmetic_eq_lem_15176 n k => by
    have e : J (a γ v) *ᵥ fderiv ℂ (a γ) v (X k v) = J v *ᵥ X k v := funext fun l => by
      rw [← core_arithmetic_eq_lem_13294, ← core_arithmetic_eq_lem_13294]
      exact polynomial_rings_eq_lem_5734 γ v core_arithmetic_eq_lem_15176 n _ (IsMatrixLinearLePred76 _) _ (fun y hy => by rw [← matrixLinearDef_1328, ← matrixLinearDef_1328, IsMvpolyPolyMvpolyLePred2 γ y hy]) _
    conv_rhs at e => rw [hX, mulVec_mulVec, mul_nonsing_inv _ (n1 v core_arithmetic_eq_lem_15176 n).2, one_mulVec]
    rw [hX, ← e, mulVec_mulVec, nonsing_inv_mul _ (n1 _ (pa γ v core_arithmetic_eq_lem_15176).1 (combinatorics_graph_mem_lem_360 γ v core_arithmetic_eq_lem_15176 n)).2, one_mulVec]
  have mvpolyPolyDef_182 : ∀ o, (fun v => schemesCurvesDef_798 θ c₀ hp (c.pt v) o) ∈ 𝓠 := by
    rintro (_ | k)
    · exact core_arithmetic_exists_lem_182 (fun v => eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt v)) hp) _ (pow_mem m0 w) fun v _ n =>
        (mul_comm _ _).trans (complex_analytic_eq_of_mvpoly_poly_lem_2 (h0 _ n).1 hw).symm
    · exact (funext fun v => matrixLinearDef_1328 v k : (fun v => schemesCurvesDef_798 θ c₀ hp (c.pt v) (some k)) = x k) ▸ IsMatrixLinearLePred76 k
  choose A hA using fun k o => poly _ (finrankDef_12 k _ (mvpolyPolyDef_182 o)) fun γ v core_arithmetic_eq_lem_15176 n => by
    beta_reduce
    rw [iX γ v core_arithmetic_eq_lem_15176 n]
    exact polynomial_rings_eq_lem_5734 γ v core_arithmetic_eq_lem_15176 n _ (mvpolyPolyDef_182 o) _ (fun y hy => by simp only [schemesCurvesDef_798, IsMvpolyPolyMvpolyLePred2 γ y hy]) _
  have coreArithmeticDef_2210 : ∀ k, MatrixLinearNs382 𝓠 fun v => convexMeasureDef_96 ℂ (fun v => (G v)⁻¹) v (X k v) * G v := fun k =>
    MatrixLinearNs382.mul (f := fun v => convexMeasureDef_96 ℂ (fun v => (G v)⁻¹) v (X k v)) (fun p q => finrankDef_12 k _ (val_fld_5106 p q)) val_fld_1812
  choose B hB' using fun k p q => poly _ (coreArithmeticDef_2210 k p q) fun γ v core_arithmetic_eq_lem_15176 n => by
    have e1 : ∀ y ∈ c.Ω, G (a γ y) = IsAbsPropPred2 D γ.1 * G y := fun y hy => by
      simp only [hG, artin_galois_eq_lem_10278 γ y hy, h_mem_hyp_3918 c₀ γ y hy, mul_pow, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ (pow_ne_zero j (ideal_zmod_eventually_lem γ y hy))]
    have e2 : convexMeasureDef_96 ℂ (fun v => (G v)⁻¹) (a γ v) (X k (a γ v)) = convexMeasureDef_96 ℂ (fun v => (G v)⁻¹) v (X k v) * (IsAbsPropPred2 D γ.1)⁻¹ :=
      Matrix.ext fun r s => by
        rw [iX γ v core_arithmetic_eq_lem_15176 n]
        exact (polynomial_rings_eq_lem_5734 γ v core_arithmetic_eq_lem_15176 n _ (val_fld_5106 r s) (fun y => ((G y)⁻¹ * (IsAbsPropPred2 D γ.1)⁻¹) r s) (fun y hy => by
          beta_reduce
          rw [e1 y hy, Matrix.mul_inv_rev]) _).trans (MatrixLinearNs2372.MatrixLinearNs1428.deriv_eq_of_diff_matrix_lem (entryLinearMap ℂ ℂ r s ∘ₗ
            LinearMap.mulRight ℂ (IsAbsPropPred2 D γ.1)⁻¹) (fun i l => ((witt_subspace_eq_lem_336 _ (val_fld_5106 i l)).1 v core_arithmetic_eq_lem_15176 n).differentiableAt) _)
    beta_reduce
    rw [e1 v core_arithmetic_eq_lem_15176, e2, mul_assoc, nonsing_inv_mul_cancel_left _ _ (IsUnit.of_pow_eq_one (sum_prop_of_coeff_lem γ) two_ne_zero)]
  refine ⟨c₀, w, hp, fun v => (G v)⁻¹, X, A, fun k => of (B k), hw, ?_, fun i => matrix_linear_eq_lem_6810 _ (h_step_hyp_56342 i), matrix_linear_eq_zero_of_mvpoly_poly_lem_66 hB.model hT hw h0,
    fun v core_arithmetic_eq_lem_15176 n => ?_⟩
  · have e : ⇑(fderiv ℂ (fun y p => MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt y) (f p)) v1) = (J v1).mulVec := funext fun z => by
      simp only [matrixLinearDef_1328]
      rw [fderiv_pi fun p => (matrixDef_332 _ v1 hv1 t0).differentiableAt]
      exact funext fun k => core_arithmetic_eq_lem_13294 v1 z k
    rw [e, mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det] at inj
    rw [artin_galois_eq_lem_8148 v1 hv1, primeSpectrumIdealPrimeSpectrumDef_10 v1 hv1 t0]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ t0) inj.ne_zero)))
      (mul_ne_zero t0 t1)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := complex_analytic_mem_lem ch aut (mvpolyPolyIdealDef_20 v core_arithmetic_eq_lem_15176) (convexMeasureDef_106 v core_arithmetic_eq_lem_15176 n) (by
    rw [hG, mul_smul_comm, smul_mul_assoc, (coreArithmeticDef_2204 _ (mvpolyPolyIdealDef_20 v core_arithmetic_eq_lem_15176)).1, smul_zero])
  refine ⟨(h0 _ n).1, (isUnit_nonsing_inv_det _ (convexMeasureDef_106 v core_arithmetic_eq_lem_15176 n)).ne_zero, fun p q => (witt_subspace_eq_lem_336 _ (val_fld_5106 p q)).1 v core_arithmetic_eq_lem_15176 n, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406,
    fun z => ⟨J v *ᵥ z, ?_⟩, fun k => ⟨analyticAt_pi_iff.2 fun p => (witt_subspace_eq_lem_336 _ (mvpolyPolyProdDef_8 k p)).1 v core_arithmetic_eq_lem_15176 n, fun o => hA k o v core_arithmetic_eq_lem_15176 n,
      fun p q => ?_⟩⟩
  · simp only [hX, ← mulVec_smul, ← mulVec_sum]
    rw [← pi_eq_sum_univ', mulVec_mulVec, nonsing_inv_mul _ (n1 v core_arithmetic_eq_lem_15176 n).2, one_mulVec]
  · rw [show (of (B k)).map (eval (schemesCurvesDef_798 θ c₀ hp (c.pt v))) = convexMeasureDef_96 ℂ (fun v => (G v)⁻¹) v (X k v) * G v from
      Matrix.ext fun p q => (hB' k p q v core_arithmetic_eq_lem_15176 n).symm, mul_nonsing_inv_cancel_right _ _ (convexMeasureDef_106 v core_arithmetic_eq_lem_15176 n)]
    rfl

end PureShimura.G
