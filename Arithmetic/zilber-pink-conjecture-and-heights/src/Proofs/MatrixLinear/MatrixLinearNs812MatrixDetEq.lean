import Proofs.CoreArithmetic.HMatrixExistsPred92
import Proofs.PolynomialRings.MatrixLinearNs812MatrixLinearLe
import Proofs.CombinatoricsGraph.TCardEq402
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs812
open Matrix Complex MatrixLinearNs642.B PureShimura.AbelianHeightsNs16 Filter Topology Metric
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 MatrixLinearNs1568 IsMultiplicativeSpectrumPoint PolynomialRingsNs660 absDef_314 artinGaloisDef_132 combinatoricsGraphDef_32 toR toC matrixDef_106 den IsDiffOnDiffMatrixMemPred matrix_linear_eq_zero_of_mvpoly_poly_lem_124 mvpolyPolyDef_720 artin_galois_exists_of_submodule_lem ConvexMeasureNs1122)
open MatrixLinearNs2372.PolynomialRingsNs244 (matrix_linear_exists_lem_470 matrix_eq_lem_1104 matrix_linear_eq_lem_9064 matrix_linear_eq_lem_11938)
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2)
variable {g : ℕ}
section
variable {D : PolynomialRingsNs280} {b : Fin D.n → AbelianHeightsNs14 g ℤ} {π : ArtinGaloisNs1088 g → IsPolynomialRingsEqPred490 D.n ℝ} (h : MatrixLinearNs1644 D b π)
include h
theorem MatrixLinearNs1644.matrix_det_eq_lem_194 : ∃ (F : ArtinGaloisNs1088 g → MatrixLinearNs718 D.L D.y₀) (p q : ℕ), 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧ (∀ i j, ∃ (φ : AbelianHeightsNs14 g ℂ →ₗ[ℂ] ℂ) (s : ArtinGaloisNs1088 g), ∀ τ,
    F τ i j = φ (IsProdLePred14 τ s)) ∧ ∀ τ ∈ absDef_314 g, IsFrame D.L D.y₀ (π τ) (F τ) ∧ ∀ (β : IsMultiplicativeSpectrumPoint g) (γ : matrixLinearDef_768 D.n), CombinatoricsGraphNs618 b β.1 γ.1 →
      ∃ u : Matrix _ _ ℂ, IsAbsPropPred2 D γ * of (F τ) = of (F (MatrixLinearNs2372.arithmeticAction β.1 τ)) * u ∧ u.det ^ p = (den β.1 τ).det ^ q := by
  obtain ⟨S, s, IsZmodEqPred32⟩ := h.sym
  let B := Module.finBasisOfFinrankEq ℂ S IsZmodEqPred32
  obtain ⟨l, hl⟩ := (core_arithmetic_le_lem_14 ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.lin_indep_inj_eq_lem_2)
  let cg : ArtinGaloisNs1088 g →* Module.End ℂ S := ⟨⟨fun a => (LinearMap.mulLeftRight ℂ (a, aᵀ)).restrict fun x u => (s _).2 (by
      rw [LinearMap.mulLeftRight_apply, IsSymm, transpose_mul, transpose_mul, transpose_transpose, ((s x).1 u).eq, mul_assoc]),
    LinearMap.ext fun x => Subtype.ext (show 1 * x.1 * 1ᵀ = x.1 by rw [transpose_one, one_mul, mul_one])⟩,
    fun a a' => LinearMap.ext fun x => Subtype.ext (show a * a' * x.1 * (a * a')ᵀ = a * (a' * x.1 * a'ᵀ) * aᵀ by
      simp only [transpose_mul, mul_assoc])⟩
  obtain ⟨p, q, p0, q0, polynomialRingsDef_1072⟩ : ∃ p q : ℕ, 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧
      ∀ a : ArtinGaloisNs1088 g, a.det ≠ 0 → LinearMap.det (cg a) ^ p = a.det ^ q := by
    cases g with
    | zero => exact ⟨1, 1, one_pos, ⟨one_pos, le_rfl⟩, fun a _ => by rw [Subsingleton.elim a 1, map_one, map_one, det_one]⟩
    | succ m =>
      have : Nontrivial S := ⟨⟨1, (s _).2 isSymm_one⟩, 0, fun e => one_ne_zero (congrArg Subtype.val e)⟩
      have rk : Module.finrank ℂ S ≤ (m + 1) * (m + 1) := S.finrank_le.trans_eq (by rw [Module.finrank_matrix]; simp)
      refine ⟨m + 1, 2 * Module.finrank ℂ S, m.succ_pos, ⟨mul_pos two_pos Module.finrank_pos, by omega⟩,
        det_eq_lem_120 (LinearMap.det.comp cg) fun c => ?_⟩
      rw [MonoidHom.comp_apply, show cg (c • 1) = c ^ 2 • 1 from LinearMap.ext fun x => Subtype.ext
        (show c • 1 * x.1 * (c • 1)ᵀ = c ^ 2 • x.1 by
          rw [transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two]),
        LinearMap.det_smul, map_one, mul_one, pow_mul]
  have k : ∀ τ x, core_arithmetic_le_lem_14 ℂ b ((of fun i j => l (IsProdLePred14 τ (B j)) i) *ᵥ x) = IsProdLePred14 τ (B.equivFun.symm x) := fun τ x => by
    obtain ⟨z, e⟩ := h.matrix_linear_exists_lem_398 (matrix_eq_zero_lem_240 τ ((s _).1 (B.equivFun.symm x).2))
    rw [← e, ← show l (core_arithmetic_le_lem_14 ℂ b z) = z from LinearMap.congr_fun hl z, e, Module.Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum,
      map_sum]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct, Finset.sum_apply, mul_comm])
  have IsMatrixLinearLePred76 : ∀ {A A' : Matrix (Fin D.n) (Fin (matrixLinearDef_510 D.L D.y₀)) ℂ}, (∀ x, core_arithmetic_le_lem_14 ℂ b (A *ᵥ x) = core_arithmetic_le_lem_14 ℂ b (A' *ᵥ x)) → A = A' := fun e =>
    Matrix.ext fun i j => by simpa using congrFun (h.lin_indep_inj_eq_lem_2 (e (Pi.single j 1))) i
  refine ⟨fun τ i j => l (IsProdLePred14 τ (B j)) i, p, q, p0, q0, fun i j => ⟨LinearMap.proj i ∘ₗ l, B j, fun _ => rfl⟩, fun τ t =>
    ⟨⟨h.bij.1 t, IsMatrixLinearLePred76 fun x => smul_right_injective _ (two_ne_zero (α := ℂ)) ?_, ?_⟩, fun β γ a =>
      ⟨LinearMap.toMatrix B B (cg (den β.1 τ)), IsMatrixLinearLePred76 fun x => matrix_linear_eq_of_ideal_lem (w := β.1.map (Int.castRingHom ℂ)) (w' := β⁻¹.1.map (Int.castRingHom ℂ))
        (by rw [← Matrix.map_mul, MatrixLinearNs2372.PolynomialRingsNs244.matrix_linear_eq_lem_11938]; exact map_one (Int.castRingHom ℂ).mapMatrix) ?_,
        by rw [LinearMap.det_toMatrix, polynomialRingsDef_1072 _ (((MatrixLinearNs2372.abelian_heights_eq_lem_1568 g).2.1 β).2 τ t).1]⟩⟩⟩
  · have e : toC (MatrixLinearNs2372.artinGaloisDef_132 τ) = (2 : ℂ) • core_arithmetic_le_lem_14 ℂ b fun i => π τ i := by
      rw [h.artinGaloisDef_132 τ t, ← map_smul, ← map_smul]
      exact (matrix_eq_lem_768 ofRealHom _).trans (congrArg _ (funext fun i => by simp))
    change (2 : ℂ) • _ = (2 : ℂ) • _
    rw [← mulVec_mulVec, MatrixLinearNs642.MatrixLinearNs1136.matrix_eq_lem_346, h.matrix_linear_le_of_matrix_lem_2, smul_mulVec, map_smul, k, ← matrix_linear_eq_lem_6840 t, e, smul_sub, smul_mul_assoc, mul_smul_comm]
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x e => ?_)).trans (Module.finrank_fin_fun ℂ)
    exact B.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext (inj_eq_lem_184 τ _ ((k τ x).symm.trans ((congrArg _ e).trans (map_zero _)))))
  · obtain ⟨z, rfl⟩ := B.equivFun.surjective x
    refine Eq.trans ?_ (congrArg (fun y => core_arithmetic_le_lem_14 ℂ b y * _) (mulVec_mulVec _ _ _))
    rw [← mulVec_mulVec, k, show LinearMap.toMatrix B B (cg (den β.1 τ)) *ᵥ B.equivFun z =
      B.equivFun (cg (den β.1 τ) z) from LinearMap.toMatrix_mulVec_repr B B _ z, LinearEquiv.symm_apply_apply]
    refine (a.map (Int.castRingHom ℂ) _).symm.trans ?_
    rw [k, LinearEquiv.symm_apply_apply, matrix_linear_eq_lem_13012 β t]
    rfl
variable {t : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} (ht : ∀ τ ∈ absDef_314 g, t (π τ) = τ)
include ht
theorem MatrixLinearNs1644.det_ne_zero_of_has_deriv_deriv_lem (fr : IsMatrixLinearExistsPred404) (polynomial_rings_iff_lem_218 : MatrixLinearNs642.MvpolyPolyCoeffStruct60) : (∀ y, D.ArtinGaloisNs2220 y → HasDerivAt (fun s i j => t (y s) i j) 0 0 →
    ∀ i, deriv (fun s => D.co D.y₀ (y s) i) 0 = 0) ∧ ∃ H ∈ AbelianHeightsNs16.finrankDef_12 D, ∃ p q : ℕ, 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧
      ∀ τ ∈ absDef_314 g, H (π τ) ≠ 0 ∧
      ∀ (β : IsMultiplicativeSpectrumPoint g) (γ : matrixLinearDef_768 D.n), CombinatoricsGraphNs618 b β.1 γ.1 →
        H (π (MatrixLinearNs2372.arithmeticAction β.1 τ)) ^ p * (den β.1 τ).det ^ q = D.detDef_26 (IsAbsPropPred2 D γ) (π τ) ^ p * H (π τ) ^ p := by
  obtain ⟨F, p, q, p0, q0, f1, f2⟩ := h.matrix_det_eq_lem_194
  obtain ⟨B, T, d, _, -, matrix_linear_eq_lem_6810, ⟨E, e⟩, k⟩ := fr D
  choose φ s f1 using f1
  have k' := fun τ m => (k _ (h.bij.1 m)).2.2.2.2.2 _ (f2 τ m).1
  have d0 : ∀ τ ∈ absDef_314 g, d (F τ) ≠ 0 := fun τ m => let ⟨_, a, _, c⟩ := (k' τ m).2; c.trans_ne a
  refine ⟨fun y a z i => ?_, fun y => d (F (t y)), ?_, p, q, p0, q0, fun τ m => ⟨(congrArg (fun x => d (F x)) (ht τ m)).trans_ne (d0 τ m), fun β γ a => ?_⟩⟩
  · have m : ∀ r ∈ ball (0 : ℂ) 1, t (y r) ∈ absDef_314 g ∧ D.co D.y₀ (y r) = T (F (t (y r))) := fun r u => by
      obtain ⟨τ, m, c⟩ := h.bij.2.2 (a.2.1 r u)
      rw [← c, ht τ m]
      exact ⟨m, (k' τ m).1.symm⟩
    have polynomial_rings_eq_lem_3844 : Differentiable ℂ fun x : Fin g → Fin g → ℂ => F (of x) := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
      simp only [f1]
      exact matrix_linear_mem_lem_1844 (R := abelian_heights_lt_lem_46 _) (t := of) differentiable_const (fun i j => show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x i j by
        fun_prop) _ _
    have deriv_coeff_nat_deg_le_lem_2 : DifferentiableAt ℂ (T ∘ fun x : Fin g → Fin g → ℂ => F (of x)) fun i j => t (y 0) i j :=
      .comp _ ((matrix_linear_eq_lem_6810 _).2 (d0 _ (m 0 (mem_ball_self one_pos)).1)).differentiableAt (polynomial_rings_eq_lem_3844 _)
    have d2 := deriv_coeff_nat_deg_le_lem_2.hasFDerivAt.comp_hasDerivAt 0 z
    have := d2.congr_of_eventuallyEq (f₁ := fun r => D.co D.y₀ (y r))
      (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (m r u).2)
    rw [map_zero] at this
    exact (hasDerivAt_pi.1 this i).deriv
  · simp only [e, det_apply', Matrix.mul_apply, of_apply, f1]
    exact artin_galois_lt_of_sum_lem fun _ _ => mul_mem (mvpoly_poly_mem_lem_186 _) (card_prod_ne_zero_lem_2 fun _ _ => artin_galois_lt_of_sum_lem fun _ _ => mul_mem (mvpoly_poly_mem_lem_186 _) (matrix_linear_mem_lem_1844 mvpoly_poly_mem_lem_186 (h.artinGaloisDef_934 ht fr polynomial_rings_iff_lem_218) _ _))
  · obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := (f2 τ m).2 β γ a
    obtain ⟨w, -, abelianHeightsDef_260, complexAnalyticDef_38⟩ := (k' τ m).2
    beta_reduce
    rw [ht τ m, ht _ (MatrixLinearNs2372.PolynomialRingsNs244.polynomial_rings_mem_lem_578 MatrixLinearNs2372.abelian_heights_eq_lem_1568 β m), ← core_arithmetic_eq_lem_20322, ← mul_pow, ← mul_pow, complexAnalyticDef_38, ← (k _ (h.bij.1 m)).2.2.2.2.1, e,
      show d (IsAbsPropPred2 D γ * matrix_norm_sum_eq_lem D B (π τ) :) = (E * (IsAbsPropPred2 D γ * matrix_norm_sum_eq_lem D B (π τ))).det from e _, ← det_mul, ← det_mul]
    exact congrArg (fun M => det M ^ p) ((Matrix.mul_assoc _ _ _).trans ((congrArg (E * ·) (u1.symm.trans
      (by rw [abelianHeightsDef_260]; exact (Matrix.mul_assoc _ _ _).symm : _ = IsAbsPropPred2 D γ * matrix_norm_sum_eq_lem D B (π τ) * w))).trans (Matrix.mul_assoc _ _ _).symm))
end
theorem IsArtinGaloisLtPred2 {L : ℕ} (h_eq_hyp_7516 : 0 < L) {H : Subgroup (IsMultiplicativeSpectrumPoint g)} (h : ∀ δ : IsMultiplicativeSpectrumPoint g, MatrixLinearNs2372.TensorLiouvilleNs68 L δ.1 1 → δ ∈ H) : H.index ≤ (L ^ (g + g)) ^ (g + g) := by
  have : NeZero L := ⟨h_eq_hyp_7516.ne'⟩
  refine (Nat.card_le_card_of_injective (β := artinGaloisDef_1040 g → artinGaloisDef_1040 g → ZMod L) (fun q : IsMultiplicativeSpectrumPoint g ⧸ H => matrix_linear_exists_lem_470 L q.out.1) fun a b e => ?_).trans_eq (by simp)
  refine (QuotientGroup.out_eq' a).symm.trans ((QuotientGroup.eq.2 (h _ (matrix_eq_lem_1104.2 ?_))).trans (QuotientGroup.out_eq' b))
  rw [Submonoid.coe_mul, map_mul, ← show matrix_linear_exists_lem_470 L a.out.1 = matrix_linear_exists_lem_470 L b.out.1 from e, ← map_mul, ← Submonoid.coe_mul, inv_mul_cancel]
  rfl
open PureShimuraBounds PureShimuraBounds.ArtinGaloisNs2270 in
theorem matrix_linear_eq_lem_11552 (a2 : MatrixLinearNs2372.MatrixLinearNs2) (lc : MatrixLinearNs2372.IsCompactNormExistsPred) (core_arithmetic_eq_lem_9840 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs820) (polynomial_rings_eq_of_matrix_lem_166 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred322) (polynomial_rings_iff_lem_218 : MatrixLinearNs642.MvpolyPolyCoeffStruct60) (fr : IsMatrixLinearExistsPred404) (lv : PureShimura.F.CanonicalHeights) : MixedShimuraBounds.H.IsProdExistsPred10 := by
  intro g D ρ π s N 𝒯 R idealNormIdealDiscrDef_2 abelian_heights_eq_lem_2914 matrix_linear_eq_lem_4104 matrixDef_32 IsSqrtPrimeLePred _
  classical
  obtain ⟨b, rfl, h⟩ := matrix_linear_exists_lem_520 s
  have l1 := MatrixLinearNs2372.matrix_linear_eq_lem_7998
  have sqrtNormIntegralDef := MatrixLinearNs2372.abelian_heights_eq_lem_1568
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 idealNormIdealDiscrDef_2
  have matrix_linear_le_lem_238 : R * (R * R) ≤ A 1 R := (pow_three R).ge.trans (tensorPower matrix_linear_eq_lem_4104 (j := 0) le_rfl (IsAbelianHeightsLePred24 matrix_linear_eq_lem_4104 (by decide)))
  have r2 : g + g ≤ PolynomialRingsNs274.tensorPower R := by nlinarith [PolynomialRingsNs274.sqrt_norm_sum_le_lem R]
  have abelianHeightsDef_526 : 65536 ≤ R := matrix_linear_eq_lem_4104
  have polynomial_rings_not_lem_24 : N ^ 2 ≤ R * R := (pow_two N).trans_le (Nat.mul_le_mul IsSqrtPrimeLePred IsSqrtPrimeLePred)
  obtain ⟨coreArithmeticDef_2492, witt_subspace_eq_lem_3180⟩ := CoreArithmeticNs3740.T.card_eq_lem_402 g N 𝒯 idealNormIdealDiscrDef_2
  obtain ⟨e, e0, artin_galois_le_lem_2990, coreArithmeticDef_2492⟩ : ∃ e, 0 < e ∧ e ≤ A 2 R ∧ ∀ (δ : IsMultiplicativeSpectrumPoint g) (z : ℂ), ∀ τ ∈ absDef_314 g, δ ∈ artin_galois_exists_of_submodule_lem g N →
      matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N (MatrixLinearNs2372.arithmeticAction δ.1 τ) = z • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N τ → z ^ (2 * e) = (den δ.1 τ).det ^ e :=
    ⟨_, mul_pos (mul_pos (by decide) (pow_pos idealNormIdealDiscrDef_2.1 2)) (Nat.factorial_pos _), core_arithmetic_le_lem_90 matrix_linear_eq_lem_4104 ((Nat.mul_le_mul (by omega) polynomial_rings_not_lem_24).trans matrix_linear_le_lem_238)
      ((PolynomialRingsNs274.polynomial_rings_le_lem_838 _).trans ((PolynomialRingsNs274.submodule_abs_le_lem_32 (le_trans (by simp) (PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem (a := N) (b := g + g) (by have := PolynomialRingsNs274.matrix_linear_exists_lem_1464 R; omega)
        (by omega)))).trans (PolynomialRingsNs274.mvpoly_poly_le_lem_174 (k := 3) matrix_linear_eq_lem_4104))), coreArithmeticDef_2492⟩
  have primeDef_258 := (IsArtinGaloisLtPred2 (mul_pos two_pos (pow_pos idealNormIdealDiscrDef_2.1 2)) witt_subspace_eq_lem_3180).trans (tensorPower matrix_linear_eq_lem_4104 (tensorPower matrix_linear_eq_lem_4104 ((Nat.mul_le_mul (by omega) polynomial_rings_not_lem_24).trans matrix_linear_le_lem_238)
    (r2.trans (PolynomialRingsNs274.mvpoly_poly_le_lem_174 (k := 1) matrix_linear_eq_lem_4104))) (up (r2.trans (PolynomialRingsNs274.mvpoly_poly_le_lem_174 (k := 1) matrix_linear_eq_lem_4104))))
  replace lc := lc g N 𝒯 idealNormIdealDiscrDef_2
  obtain ⟨MatrixLinearNs996, -, _, c', _, -, -, -, -, -, B⟩ := idealNormIdealDiscrDef_2
  obtain ⟨t, ht⟩ : ∃ t : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g, ∀ τ ∈ absDef_314 g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : IsPolynomialRingsEqPred490 D.n ℝ → Prop}, (∀ τ ∈ absDef_314 g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, ⟨q0, polynomialRingsDef_1072⟩, h2⟩ := h.det_ne_zero_of_has_deriv_deriv_lem ht fr polynomial_rings_iff_lem_218
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : IsMultiplicativeSpectrumPoint g →* matrixLinearDef_768 D.n, (∀ β, IsMatrixLinearEqPred634 D.L D.y₀ (Φ β)) ∧ ∀ β, CombinatoricsGraphNs618 b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.polynomial_rings_exists_lem_458 sqrtNormIntegralDef
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).matrix_linear_eq_of_mvpoly_poly_lem_8 h.inj (matrix_linear_eq_lem_11938 _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (artin_galois_exists_of_submodule_lem g N).map Φ ≤ D.core_arithmetic_eq_of_matrix_lem_476 N := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D N).1 _).2 ⟨f1 β, matrix_zmod_iff_lem_2.2 (((f2 β).zmodZmodDef N).matrix_linear_eq_of_mvpoly_poly_lem_8 (w' := matrix_linear_exists_lem_470 N β⁻¹.1) (h.inj_zmod_exists_lem MatrixLinearNs996)
      (by rw [← map_mul, matrix_linear_eq_lem_11938, map_one]) fun x => ?_)⟩
    rcases B.polynomial_rings_prop_of_mvpoly_poly_lem_702 β u with a | a <;> rw [matrix_eq_lem_1104.1 (matrix_linear_eq_lem_9064 (dvd_mul_left N 2) a)] <;> simp
  have nm : ∀ i, (fun y => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N (t y) i) ∈ AbelianHeightsNs16.finrankDef_12 D := fun i => h.finrankDef_12 ht fr polynomial_rings_iff_lem_218 (f := fun τ => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N τ i) (B.artin_galois_prop_lem_1672 i)
    (CoreArithmeticNs192.MatrixLinearNs672.norm_eq_lem_430 core_arithmetic_eq_lem_9840 polynomial_rings_eq_of_matrix_lem_166 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ absDef_314 g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  have polynomial_rings_eq_lem_3886 : ∀ M, D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Φ.range := fun M γ u =>
    let ⟨β, a⟩ := h.core_arithmetic_exists_lem_338 sqrtNormIntegralDef l1 (polynomial_rings_eq_lem_90 lv u); ⟨β, Units.ext ((f2 β).matrix_linear_eq_of_mvpoly_poly_lem_8 h.inj (matrix_linear_eq_lem_11938 _) a)⟩
  have nz := (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (artin_galois_exists_of_submodule_lem g N))).index_ne_zero
  have matrixLinearDef_216 := (Subgroup.index_antitone (Subgroup.le_comap_map Φ (artin_galois_exists_of_submodule_lem g N))).trans primeDef_258
  rw [Subgroup.index_comap] at nz matrixLinearDef_216
  refine ⟨(artin_galois_exists_of_submodule_lem g N).map Φ, p * e, r + 1, fun y => H y ^ (p * e), t, ⟨le.trans (Subgroup.closure_mono fun _ a =>
      ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 abelian_heights_eq_lem_2914).trans (a.2 i j)⟩),
      Nat.pos_of_ne_zero fun z => nz (Subgroup.relIndex_eq_zero_of_le_right (polynomial_rings_eq_lem_3886 3) z),
      (Subgroup.relIndex_le_of_le_right (polynomial_rings_eq_lem_3886 3) nz).trans matrixLinearDef_216⟩,
    le_trans (by rw [hr]; exact le_of_eq (by ring)) (core_arithmetic_le_lem_90 matrix_linear_eq_lem_4104 artin_galois_le_lem_2990 (up (polynomialRingsDef_1072.trans (le_trans (by nlinarith [Nat.mul_le_mul matrixDef_32 matrixDef_32]) matrix_linear_le_lem_238)))), ht, fun y m => (H0 y m).1,
    ⟨mul_pos p0 e0, MatrixLinearNs996, abelian_heights_eq_lem_2914, ⟨le, ⟨fun z => nz (Subgroup.relIndex_eq_zero_of_le_right (polynomial_rings_eq_lem_3886 N) z)⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (card_prod_ne_zero_lem_2 fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    have w := coreArithmeticDef_2492 β z τ m u a
    beta_reduce
    rw [← h.arithmeticAction sqrtNormIntegralDef (f2 β) m, ht τ m, ht _ (MatrixLinearNs2372.PolynomialRingsNs244.polynomial_rings_mem_lem_578 sqrtNormIntegralDef β m), a]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
    rw [show z ^ (r + 1) = ((den β.1 τ).det ^ q) ^ e by
      rw [hr, pow_mul, w, pow_right_comm], pow_mul, ← mul_assoc, ← mul_pow, (h2 τ m).2 β _ (f2 β)]
    ring
  · obtain ⟨c, c1, -⟩ := IsMatrixLinearLePred76 (n0 τ m)
    have a' : ∀ i, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N τ' i * (H (π τ') ^ (p * e) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N τ' c ^ r) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N τ i * (z * (H (π τ) ^ (p * e) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N τ c ^ r)) :=
      fun i => by
        have := congrFun a (Fin.cons i fun _ => c)
        simp only [Pi.smul_apply, smul_eq_mul, IsNormLePred22, ht τ m, ht τ' m'] at this
        rw [this, mul_left_comm]
    have matrixLinearDef_936 := mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (p * e) (h2 τ m).1) (pow_ne_zero r c1))
    obtain ⟨β, u, rfl⟩ := B.sep τ m τ' m' (matrix_linear_eq_of_matrix_lem_4 matrixLinearDef_936 (right_ne_zero_of_mul ((a' c).trans_ne (mul_ne_zero c1 matrixLinearDef_936))) a')
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.arithmeticAction sqrtNormIntegralDef (f2 β) m⟩
  · have o := H0 _ (a.2.1 0 (mem_ball_self one_pos))
    obtain ⟨c, c1, -⟩ := IsMatrixLinearLePred76 (n0 _ o.2)
    exact im y a (has_deriv_prop_of_diff_deriv_lem B (x := fun r => t (y r)) (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      diff_eq_lem_12 a (h.artinGaloisDef_934 ht fr polynomial_rings_iff_lem_218 i j).1) (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (H0 _ (a.2.1 r u)).2)
      (mvpoly_poly_ne_zero_lem_320 (f := fun r => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N (t (y r))) (fun x => H (y x) ^ (p * e) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N (t (y x)) c ^ r) (fun i => diff_eq_lem_12 a (nm i).1)
        (((diff_eq_lem_12 a h1.1).pow _).mul ((diff_eq_lem_12 a (nm c).1).pow r)) (mul_ne_zero o.1 (pow_ne_zero r c1))
        fun i => by simpa only [IsNormLePred22] using w (Fin.cons i fun _ => c)))
  · obtain ⟨S, u, a⟩ := B.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ m
    have ev : ∀ y, MvPolynomial.eval (fun I : Fin (r + 1) → MatrixLinearNs1568 g N => H y ^ (p * e) * ∏ l, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N (t y) (I l))
        (∏ i ∈ S, MvPolynomial.X fun _ => i) = (H y ^ (p * e)) ^ 4 ^ g * MatrixLinearNs2372.polynomial_rings_prop_of_mvpoly_poly_lem_412 N S (t y) ^ (r + 1) := fun y => by
      simp only [map_prod, MvPolynomial.eval_X, Fin.prod_const]
      rw [Finset.prod_mul_distrib, Finset.prod_const, B.card S u, Finset.prod_pow, MatrixLinearNs2372.polynomial_rings_prop_of_mvpoly_poly_lem_412]
    obtain ⟨l, hl⟩ := (core_arithmetic_le_lem_14 ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.lin_indep_inj_eq_lem_2)
    have pc : ContinuousOn π (absDef_314 g) := ((l.continuous_of_finiteDimensional.comp_continuousOn (l1 g).2.2.1).const_smul
      (2 : ℝ)⁻¹).congr fun x v => by
        change _ = (2 : ℝ)⁻¹ • l (artinGaloisDef_132 x)
        rw [h.artinGaloisDef_132 x v, map_smul, inv_smul_smul₀ two_ne_zero]
        exact (LinearMap.congr_fun hl _).symm
    refine ⟨4 ^ g, ∏ i ∈ S, MvPolynomial.X fun _ => i, by positivity, ?_, (ev _).trans_ne (mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (h2 τ m).1)) (pow_ne_zero _ (by rw [ht τ m]; exact a))), fun ε ε0 => ?_⟩
    · rw [← B.card S u, Finset.card_eq_sum_ones]
      exact .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (linear_recurrence_eq_lem_486 v), linear_recurrence_eq_lem_500.image_of_continuousOn (pc.mono linear_recurrence_eq_lem_486), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := linear_recurrence_eq_lem_320 S u x v (IsMvpolyPolyCoeffNeZeroPred r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := IsMatrixLinearLePred76 (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → MatrixLinearNs1568 g N => H (π x) ^ (p * e) * ∏ l, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (MatrixLinearNs2372.polynomial_rings_prop_of_mvpoly_poly_lem_412 N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.arithmeticAction sqrtNormIntegralDef (f2 β) (linear_recurrence_eq_lem_486 v')⟩
end PureShimura.MatrixLinearNs806.MatrixLinearNs812
