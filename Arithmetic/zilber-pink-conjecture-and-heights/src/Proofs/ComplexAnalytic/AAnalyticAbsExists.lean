import Proofs.ComplexAnalytic.ComplexAnalyticNs6MvpolyPolyExists
import Proofs.CoreArithmetic.ComplexAnalyticNs6CoreArithmeticEq
set_option autoImplicit false
noncomputable section
namespace MixedShimura.A
open Matrix Complex Filter Topology Metric PureShimura
open MatrixLinearNs2372.MatrixLinearNs1428 (IsAnalyticMatrixMatrixEqPred ComplexAnalyticNs22 MatrixLinearNs382)
open PureShimura.ComplexAnalyticNs6 hiding MatrixLinearNs1134 ComplexAnalyticNs122
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2)
variable {D : PolynomialRingsNs280} {c : ComplexAnalyticNs30 D} {M : ℕ} {a : D.core_arithmetic_eq_of_matrix_lem_476 M → (Fin c.N → ℂ) → Fin c.N → ℂ}

theorem analytic_abs_exists_lem (matrix_linear_mem_lem_394 : CombinatoricsGraphNs1064.IsDetEventuallyPred) (finrankDef_12 : ArtinGaloisStruct8) (polynomial_rings_eq_lem_2490 : IsMatrixDetDerivEqPred) {ρ MatrixLinearNs1262 WittSubspaceNs282} (polynomial_rings_eq_lem_4404 : ComplexAnalyticNs74 c M a ρ MatrixLinearNs1262 WittSubspaceNs282)
    (h₁ : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ AnalyticAt ℂ (a γ) v) {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯} (hM : 0 < M)
    (h3 : 3 ∣ M) (hB : D.Base M θ 𝒯) (c₀ : κ) (f : Fin c.N → κ) {v1} (hv1 : v1 ∈ c.Ω) :
    ∃ (G : (Fin c.N → ℂ) → CoreArithmeticNs1920 D.n ℂ) (h : (Fin c.N → ℂ) → ℂ), IsAnalyticMatrixMatrixEqPred ℂ G {v ∈ c.Ω | θ (c.pt v) c₀ ≠ 0} ∧ AnalyticOnNhd ℂ h c.Ω ∧
      (∀ v ∈ c.Ω, (1 - D.mvpoly_poly_coeff_ne_zero_lem (c.pt v)) * G v * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = 0 ∧ ∀ γ, G (a γ v) = IsAbsPropPred2 D γ.1 * G v) ∧
      (θ (c.pt v1) c₀ ≠ 0 → IsUnit (matrix_linear_eq_lem_128 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v1).det → h v1 ≠ 0) ∧
      (∀ v ∈ c.Ω, h v ≠ 0 → IsUnit (matrix_linear_eq_lem_128 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
        IsUnit (G v).det) ∧ ∀ k i l, ∃ Q Q' : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, h v ≠ 0 →
        AnalyticAt ℂ (fun y => artinGaloisDef_92 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) G k y i l) v ∧
        MvPolynomial.eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt v)) Q' ≠ 0 ∧
        artinGaloisDef_92 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) G k v i l =
          MvPolynomial.eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt v)) Q * (MvPolynomial.eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt v)) Q')⁻¹ := by
  obtain ⟨𝓗, hH, deriv_sum_eq_of_coeff_lem, -, artin_galois_prop_lem_1672⟩ := finrankDef_12 D c
  have mvpolyPolyIdealDef_20 := fun v core_arithmetic_eq_lem_15176 => (c.bij.1 v core_arithmetic_eq_lem_15176).1
  have matrix_linear_eq_lem_6810 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((artin_galois_prop_lem_1672 _).1 ((hH F).1 h).1).congr c.op.1 fun v core_arithmetic_eq_lem_15176 => congrArg F (c.bij.1 v core_arithmetic_eq_lem_15176).2
  have up : ∀ φ ∈ D.IsNormAbsExistsPred8, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (core_arithmetic_mem_lem_1202 h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have f1 : ∀ {w φ}, D.ArtinGaloisNs1316 M w φ → ComplexAnalyticNs88 a 𝓗 w fun v => φ (c.pt v) := fun {_ φ} h => ⟨up _ h.1, fun γ v core_arithmetic_eq_lem_15176 =>
    (congrArg φ (polynomial_rings_eq_lem_4404.IsConvexMeasureExistsPred2 γ core_arithmetic_eq_lem_15176)).trans (h.2 _ γ.2 _ (mvpolyPolyIdealDef_20 v core_arithmetic_eq_lem_15176))⟩
  obtain ⟨k₀, linear_recurrence_eq_lem_476, full⟩ := hB.full
  have f2 : ∀ {w F}, ComplexAnalyticNs88 a 𝓗 (k₀ * w) F → ∃ Q : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      F v = θ (c.pt v) c₀ ^ w * MvPolynomial.eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt v)) Q := fun {w F} x => by
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x.1, fun γ hγ y hy => by
      have := x.2 ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      rwa [(polynomial_rings_eq_lem_4404.1 _ _).1, (c.bij.2 y hy).2.1] at this⟩
    refine ⟨Q, fun v core_arithmetic_eq_lem_15176 n => ?_⟩
    rw [← OptimalSubvarieties.MatrixLinearNs1428.artin_galois_eq_zero_of_mvpoly_poly_lem_26 witt_subspace_eq_lem_336, ← congrArg F (c.bij.1 v core_arithmetic_eq_lem_15176).2, core_arithmetic_exists_lem_182 _ (mvpolyPolyIdealDef_20 v core_arithmetic_eq_lem_15176)]
    exact congrArg (MvPolynomial.eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)
  have val_fld_632 : ∀ k, D.ArtinGaloisNs1316 M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have h_mem_hyp_3918 : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.detDef_26 (IsAbsPropPred2 D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => (f1 (val_fld_632 k)).2
  have h_step_hyp_56342 := fun k => (f1 (val_fld_632 k)).1
  have ideal_zmod_eventually_lem : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ v ∈ c.Ω, D.detDef_26 (IsAbsPropPred2 D γ.1) (c.pt v) ≠ 0 := fun γ v core_arithmetic_eq_lem_15176 z => hB.model.ne _ (mvpolyPolyIdealDef_20 _ (h₁ γ v core_arithmetic_eq_lem_15176).1)
    (funext fun k => (h_mem_hyp_3918 k γ v core_arithmetic_eq_lem_15176).trans (by rw [z, zero_pow linear_recurrence_eq_lem_476.ne', zero_mul]; rfl))
  obtain ⟨j, IsPrimeAbsMemPred, g1, g2, coreArithmeticDef_2204⟩ := ((tendsto_id.const_mul_atTop' linear_recurrence_eq_lem_476).eventually (matrix_linear_mem_lem_394 D M hM h3 _ (mvpolyPolyIdealDef_20 _ hv1))).exists
  have artin_galois_eq_lem_10278 : ∀ γ, ∀ v ∈ c.Ω, IsPrimeAbsMemPred (c.pt (a γ v)) = D.detDef_26 (IsAbsPropPred2 D γ.1) (c.pt v) ^ (k₀ * j) • (IsAbsPropPred2 D γ.1 * IsPrimeAbsMemPred (c.pt v)) :=
    fun γ v core_arithmetic_eq_lem_15176 => (congrArg IsPrimeAbsMemPred (polynomial_rings_eq_lem_4404.IsConvexMeasureExistsPred2 γ core_arithmetic_eq_lem_15176)).trans ((coreArithmeticDef_2204 _ (mvpolyPolyIdealDef_20 v core_arithmetic_eq_lem_15176)).2 _ γ.2)
  have mG : MatrixLinearNs382 𝓗 fun v => IsPrimeAbsMemPred (c.pt v) := fun i l => up _ (g1 i l)
  obtain ⟨ArtinGaloisNs2734, IsProdLePred14, primeSpectrumIdealPrimeSpectrumDef_10⟩ : ∃ ArtinGaloisNs2734, ComplexAnalyticNs88 a 𝓗 ((c.N + 1) * k₀ + 1) ArtinGaloisNs2734 ∧ ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      ArtinGaloisNs2734 v = θ (c.pt v) c₀ ^ (c.N + 1) * (matrix_linear_eq_lem_128 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det :=
    ⟨_, f1 (polynomial_rings_eq_lem_2490 D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => val_fld_632 _), fun v core_arithmetic_eq_lem_15176 n => by
      rw [(c.bij.1 v core_arithmetic_eq_lem_15176).2]
      exact det_deriv_eq_lem_4 (matrix_linear_eq_lem_6810 _ (h_step_hyp_56342 c₀) v core_arithmetic_eq_lem_15176) (fun k => matrix_linear_eq_lem_6810 _ (h_step_hyp_56342 (f k)) v core_arithmetic_eq_lem_15176) n rfl fun _ => rfl⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero linear_recurrence_eq_lem_476.ne'
  obtain ⟨h, w, sum_exists_lem_330, artin_galois_eq_lem_8148⟩ : ∃ h w, ComplexAnalyticNs88 a 𝓗 ((k' + 1) * w) h ∧
      ∀ v, h v = (IsPrimeAbsMemPred (c.pt v)).det ^ 2 * θ (c.pt v) c₀ * ArtinGaloisNs2734 v ^ (k' + 1) :=
    ⟨_, j * (D.n * 2) + 1 + ((c.N + 1) * (k' + 1) + 1), _root_.cast (congrArg (ComplexAnalyticNs88 a 𝓗 · _) (by ring))
      (((ComplexAnalyticNs88.det mG artin_galois_eq_lem_10278).mul (f1 (val_fld_632 c₀))).mul (IsProdLePred14.pow (k' + 1))), fun _ => rfl⟩
  clear f1 val_fld_632 full hH artin_galois_prop_lem_1672 up matrix_linear_mem_lem_394 finrankDef_12 polynomial_rings_eq_lem_2490
  obtain ⟨𝓠, le, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := mvpoly_poly_exists_lem_126 c.op.1 matrix_linear_eq_lem_6810 deriv_sum_eq_of_coeff_lem sum_exists_lem_330.1
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := complex_analytic_prop_of_det_deriv_lem (j := j) (G := fun v => IsPrimeAbsMemPred (c.pt v)) (fun φ x => (witt_subspace_eq_lem_336 φ x).2.1) core_arithmetic_exists_lem_182 (le (h_step_hyp_56342 c₀))
    (fun k => le (h_step_hyp_56342 (f k))) (fun i l => le (mG i l)) (le IsProdLePred14.1) artin_galois_eq_lem_8148 primeSpectrumIdealPrimeSpectrumDef_10
  have n1 : ∀ v, h v ≠ 0 → θ (c.pt v) c₀ ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (artin_galois_eq_lem_8148 v ▸ n))
  have polynomial_rings_not_lem_24 : ∀ v ∈ c.Ω, h v ≠ 0 → (θ (c.pt v) c₀ ^ j ≠ 0 ∧ (IsPrimeAbsMemPred (c.pt v)).det ≠ 0) ∧
      IsUnit (matrix_linear_eq_lem_128 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
      IsUnit ((θ (c.pt v) c₀ ^ j)⁻¹ • IsPrimeAbsMemPred (c.pt v)).det := fun v core_arithmetic_eq_lem_15176 n => by
    have x := pow_ne_zero j (n1 v n)
    have y := n1 v n
    rw [artin_galois_eq_lem_8148, primeSpectrumIdealPrimeSpectrumDef_10 v core_arithmetic_eq_lem_15176 y] at n
    have z := (pow_ne_zero_iff two_ne_zero).1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
    exact ⟨⟨x, z⟩, (right_ne_zero_of_mul ((pow_ne_zero_iff k'.succ_ne_zero).1 (right_ne_zero_of_mul n))).isUnit,
      ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero x)) z)).isUnit⟩
  have artin_galois_eq_lem_1364 : ∀ γ, ∀ y ∈ c.Ω, (θ (c.pt (a γ y)) c₀ ^ j)⁻¹ • IsPrimeAbsMemPred (c.pt (a γ y)) = IsAbsPropPred2 D γ.1 * (θ (c.pt y) c₀ ^ j)⁻¹ • IsPrimeAbsMemPred (c.pt y) :=
    fun γ y hy => by
      rw [artin_galois_eq_lem_10278 γ y hy, h_mem_hyp_3918 c₀ γ y hy, mul_pow, ← pow_mul, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ (pow_ne_zero ((k' + 1) * j) (ideal_zmod_eventually_lem γ y hy))]
  refine ⟨fun v => (θ (c.pt v) c₀ ^ j)⁻¹ • IsPrimeAbsMemPred (c.pt v), h, fun i l v core_arithmetic_eq_lem_15176 =>
    ((matrix_linear_eq_lem_6810 _ (pow_mem (h_step_hyp_56342 c₀) j) v core_arithmetic_eq_lem_15176.1).inv (pow_ne_zero j core_arithmetic_eq_lem_15176.2)).mul (matrix_linear_eq_lem_6810 _ (mG i l) v core_arithmetic_eq_lem_15176.1), matrix_linear_eq_lem_6810 _ sum_exists_lem_330.1,
    fun v core_arithmetic_eq_lem_15176 => ⟨by rw [mul_smul_comm, smul_mul_assoc, (coreArithmeticDef_2204 _ (mvpolyPolyIdealDef_20 v core_arithmetic_eq_lem_15176)).1, smul_zero], (artin_galois_eq_lem_1364 · v core_arithmetic_eq_lem_15176)⟩, fun x y => ?_,
    fun v core_arithmetic_eq_lem_15176 n => (polynomial_rings_not_lem_24 v core_arithmetic_eq_lem_15176 n).2, fun k i l => ?_⟩
  · rw [artin_galois_eq_lem_8148, primeSpectrumIdealPrimeSpectrumDef_10 v1 hv1 x]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) x) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ x) y.ne_zero))
  obtain ⟨a1, -, e, F, mF, IsArtinGaloisLtPred82⟩ := witt_subspace_eq_lem_336 _ (abelian_heights_eq_lem_2914 k i l)
  obtain ⟨Q', p2⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ sum_exists_lem_330.pow (e + 1))
  obtain ⟨Q, p1⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ sum_exists_lem_330.abelian_heights_le_lem_14 mF IsArtinGaloisLtPred82 fun γ v core_arithmetic_eq_lem_15176 n => by
    have n' : h (a γ v) ≠ 0 := (sum_exists_lem_330.2 γ v core_arithmetic_eq_lem_15176).trans_ne (mul_ne_zero (pow_ne_zero _ (ideal_zmod_eventually_lem γ v core_arithmetic_eq_lem_15176)) n)
    have k := fun u hu z => And.intro (polynomial_rings_not_lem_24 u hu z).2.1 (And.intro (polynomial_rings_not_lem_24 u hu z).2.2
      (And.intro (fun k => (witt_subspace_eq_lem_336 _ (m1 k)).1 u hu z) fun i l => (witt_subspace_eq_lem_336 _ (log_sum_prod_exists_lem i l)).1 u hu z))
    refine ⟨(h₁ γ v core_arithmetic_eq_lem_15176).1, n', congrFun (congrFun (complex_analytic_eq_of_diff_det_lem (z := IsAbsPropPred2 D γ.1) (h₁ γ v core_arithmetic_eq_lem_15176).2.differentiableAt
      (by rintro _ (rfl | rfl); exacts [k _ core_arithmetic_eq_lem_15176 n, k _ (h₁ γ v core_arithmetic_eq_lem_15176).1 n'])
      (mem_of_superset (c.op.1.mem_nhds core_arithmetic_eq_lem_15176) fun y hy => ⟨artin_galois_eq_lem_1364 γ y hy, fun k => ?_⟩) _) i) l⟩
    beta_reduce
    rw [h_mem_hyp_3918 _ γ y hy, h_mem_hyp_3918 _ γ y hy, mul_div_mul_left _ _ (pow_ne_zero _ (ideal_zmod_eventually_lem γ y hy))])
  refine ⟨Q, Q', fun v core_arithmetic_eq_lem_15176 n => ?_⟩
  have nz := right_ne_zero_of_mul ((p2 v core_arithmetic_eq_lem_15176 (n1 v n)).symm.trans_ne (pow_ne_zero (e + 1) n))
  refine ⟨a1 v core_arithmetic_eq_lem_15176 n, nz, (eq_mul_inv_iff_mul_eq₀ nz).2 (mul_left_cancel₀ (pow_ne_zero (w * (e + 1)) (n1 v n)) ?_)⟩
  rw [← p1 v core_arithmetic_eq_lem_15176 (n1 v n), mul_left_comm, ← p2 v core_arithmetic_eq_lem_15176 (n1 v n), Pi.mul_apply, Pi.pow_apply, ← IsArtinGaloisLtPred82 v core_arithmetic_eq_lem_15176 n, pow_succ, mul_assoc]

theorem complex_analytic_eq_of_deriv_inj_lem (ch : N.PolynomialRingsMapsNs) (aut : N.IsArtinGaloisExistsPred448) (matrix_linear_mem_lem_394 : CombinatoricsGraphNs1064.IsDetEventuallyPred) (finrankDef_12 : ArtinGaloisStruct8) (polynomial_rings_eq_lem_2490 : IsMatrixDetDerivEqPred) : IsPolynomialRingsEqPred1216 fun D M g pt _ _ =>
    ∀ (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) 𝒯 (U : ComplexAnalyticNs6.MatrixLinearNs1134 g (Option κ)) P c₀ (f : ComplexAnalyticNs6.complexAnalyticDef_106 g → κ), 0 < M → 3 ∣ M → D.Base M θ 𝒯 →
    ComplexAnalyticNs6.IsMvpolyPolyPrimeEqPred U P → (∀ v ∈ U.Ω, θ (pt v) c₀ ≠ 0 ∧ ∀ k, U.x v (some k) = MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (pt v) k) → ∀ v1 ∈ U.Ω,
      Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v1) → ∃ C : ComplexAnalyticNs6.ComplexAnalyticNs122 U v1, (C.f = fun p => some (f p)) ∧
        C.μ = 1 ∧ ∀ γ, ∀ v ∈ U.Ω, C.IsPrimeAbsMemPred (ComplexAnalyticNs6.complexAnalyticDef_36 γ v) = ComplexAnalyticNs6.complexAnalyticDef_30 ℂ γ * C.IsPrimeAbsMemPred v := by
  intro D c M a ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404 κ _ θ 𝒯 U P c₀ f hM h3 hB hP hU v1 hv1 inj
  have sub : ∀ v ∈ U.Ω, v ∈ c.Ω := U.schemes_curves_eq_lem_3268 1 (one_mem _)
  obtain ⟨G, h, a1, a3, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := analytic_abs_exists_lem matrix_linear_mem_lem_394 finrankDef_12 polynomial_rings_eq_lem_2490 polynomial_rings_eq_lem_4404
    (fun γ v core_arithmetic_eq_lem_15176 => ⟨((h₁ v core_arithmetic_eq_lem_15176).2 γ).1, ((h₁ v core_arithmetic_eq_lem_15176).2 γ).2.1⟩) hM h3 hB c₀ f (sub _ hv1)
  have artin_galois_eq_lem_1126 : ∀ v ∈ U.Ω, ∀ k w, fderiv ℂ (fun y => U.x y (some (f k))) v w =
      (matrix_linear_eq_lem_128 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v *ᵥ w) k := fun v core_arithmetic_eq_lem_15176 k w =>
    (DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (mem_of_superset (U.isOpen.mem_nhds core_arithmetic_eq_lem_15176)
      fun y hy => (hU y hy).2 (f k))) w).trans (deriv_eq_lem_138 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v w k)
  have complex_analytic_eq_of_nat_deg_lem : ∀ v ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v) ↔
      IsUnit (matrix_linear_eq_lem_128 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det := fun v core_arithmetic_eq_lem_15176 => by
    rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 v core_arithmetic_eq_lem_15176) _).differentiableAt, ← isUnit_iff_isUnit_det,
      ← mulVec_injective_iff_isUnit]
    exact iff_of_eq (congrArg _ (funext fun w => funext fun k => artin_galois_eq_lem_1126 v core_arithmetic_eq_lem_15176 k w))
  have al : ∀ l, ComplexAnalyticNs22 {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => U.x v l := fun l =>
    (abs_eq_lem_1334 core_arithmetic_eq_lem_18598 core_arithmetic_eq_lem_2048 core_arithmetic_eq_lem_23034 core_arithmetic_eq_lem_6542 core_arithmetic_eq_lem_22606 _ _ U P (fun p => some (f p)) hP l).imp fun _ z => ⟨z.1, fun v core_arithmetic_eq_lem_15176 => z.2 v core_arithmetic_eq_lem_15176.1⟩
  have eq : ∀ γ, ∀ v ∈ U.Ω, G (ComplexAnalyticNs6.complexAnalyticDef_36 γ v) = ComplexAnalyticNs6.complexAnalyticDef_30 ℂ γ * G v := fun γ v core_arithmetic_eq_lem_15176 => by
    rw [complex_analytic_eq_lem_334 γ (sub v core_arithmetic_eq_lem_15176)]
    exact ((mvpoly_poly_eq_lem_1986 v (sub v core_arithmetic_eq_lem_15176)).2 γ).trans (congrArg (fun z : CoreArithmeticNs1920 D.n ℤ => z.map (Int.cast : ℤ → ℂ) * G v) (polynomial_rings_eq_lem_4404.1 γ v).2.symm)
  refine ⟨⟨G, 1, fun p => some (f p), {v ∈ U.Ω | h v ≠ 0}, _, fun i l v core_arithmetic_eq_lem_15176 => a1 i l v ⟨sub v core_arithmetic_eq_lem_15176, (hU v core_arithmetic_eq_lem_15176).1⟩,
    fun γ _ v core_arithmetic_eq_lem_15176 => ⟨1, one_ne_zero, (eq γ v core_arithmetic_eq_lem_15176).trans (one_smul _ _).symm⟩,
    fun v core_arithmetic_eq_lem_15176 => ?_, isOpen_iff_mem_nhds.2 fun v core_arithmetic_eq_lem_15176 => Filter.Eventually.and (U.isOpen.mem_nhds core_arithmetic_eq_lem_15176.1)
      ((a3 v (sub v core_arithmetic_eq_lem_15176.1)).continuousAt.eventually_ne core_arithmetic_eq_lem_15176.2), ⟨hv1, polynomial_rings_eq_lem_4406 (hU _ hv1).1 ((complex_analytic_eq_of_nat_deg_lem _ hv1).1 inj)⟩, fun _ core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.1,
    fun v core_arithmetic_eq_lem_15176 => (complex_analytic_eq_of_nat_deg_lem v core_arithmetic_eq_lem_15176.1).2 (polynomial_rings_eq_lem_3516 v (sub v core_arithmetic_eq_lem_15176.1) core_arithmetic_eq_lem_15176.2).1, analyticOnNhd_const,
    fun v core_arithmetic_eq_lem_15176 => ⟨one_ne_zero, (polynomial_rings_eq_lem_3516 v (sub v core_arithmetic_eq_lem_15176.1) core_arithmetic_eq_lem_15176.2).2.ne_zero⟩, fun k i l v core_arithmetic_eq_lem_15176 => (polynomial_rings_exists_lem_690 k i l).elim fun _ x => x.elim fun _ y =>
      (y v (sub v core_arithmetic_eq_lem_15176.1) core_arithmetic_eq_lem_15176.2).1, fun v core_arithmetic_eq_lem_15176 z => ?_, al, fun k i l => ?_⟩, rfl, rfl, eq⟩
  · have e := (mvpoly_poly_eq_lem_1986 v (sub v core_arithmetic_eq_lem_15176)).1
    have core_arithmetic_eq_lem_15176 := sub v core_arithmetic_eq_lem_15176
    change (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀) * WittSubspaceNs282.map (MvPolynomial.eval v) * G v * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = 0
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    rw [(polynomial_rings_eq_lem_4404.2 v).2, ← c.co core_arithmetic_eq_lem_15176, mul_assoc, e, ← mul_assoc, complex_analytic_eq_zero_lem_12 ch aut (c.bij.1 v core_arithmetic_eq_lem_15176).1, zero_mul]
  · simp only [Pi.one_apply, _root_.inv_one, one_smul]
    exact (sum_eq_of_det_lem_6 (polynomial_rings_eq_lem_3516 v (sub v core_arithmetic_eq_lem_15176.1) core_arithmetic_eq_lem_15176.2).1 (polynomial_rings_eq_lem_3516 v (sub v core_arithmetic_eq_lem_15176.1) core_arithmetic_eq_lem_15176.2).2 z).trans
      (congrArg _ (Finset.sum_congr rfl fun k _ => congrArg (· • _) (artin_galois_eq_lem_1126 v core_arithmetic_eq_lem_15176.1 k z).symm))
  · obtain ⟨Q, Q', p⟩ := polynomial_rings_exists_lem_690 k i l
    obtain ⟨r1, -, r2, matrix_linear_le_lem_238, -⟩ := core_arithmetic_eq_lem_14374 _ _ {v ∈ U.Ω | h v ≠ 0} fun v p => U.x v (some (f p))
    have ar : ∀ k, ComplexAnalyticNs22 {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt v) k := fun k =>
      (al (some k)).imp fun _ z => ⟨z.1, fun v core_arithmetic_eq_lem_15176 => (congrArg _ ((hU v core_arithmetic_eq_lem_15176.1).2 k).symm).trans (z.2 v core_arithmetic_eq_lem_15176)⟩
    exact (r2 _ _ (r1 _ _ Q ar) (matrix_linear_le_lem_238 _ (r1 _ _ Q' ar) fun v core_arithmetic_eq_lem_15176 => (p v (sub v core_arithmetic_eq_lem_15176.1) core_arithmetic_eq_lem_15176.2).2.1)).2.imp fun R z =>
      ⟨z.1, fun v core_arithmetic_eq_lem_15176 => (congrArg _ (p v (sub v core_arithmetic_eq_lem_15176.1) core_arithmetic_eq_lem_15176.2).2.2).trans (z.2 v core_arithmetic_eq_lem_15176)⟩
end MixedShimura.A
