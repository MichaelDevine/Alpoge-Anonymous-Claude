import Proofs.CoreArithmetic.NMatrixCoeffMatrix
import Proofs.MatrixLinear.SchemeSettingMvpolyPolySum
import Proofs.MatrixLinear.AbelianHeightsMatrix504
import Proofs.MatrixLinear.AbelianHeightsHelpersZmodZmod242
import Proofs.CombinatoricsGraph.AbelianHeightsAbsLe2184
import Proofs.WittSubspace.WittSubspaceNs1154WittSubspaceEq

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.N
open MatrixLinearNs2372.SchemeSetting Arithmetic2.AbelianHeights Matrix Complex MvPolynomial

theorem matrix_linear_eq_lem_4086 : CoreArithmeticNs3868.IsPolynomialRingsLtPred88 fun g => 1 / (zmodZmodDef g : ℝ) := fun g =>
  ⟨by have := abelian_heights_lt_lem_88 g; positivity, fun τ hτ => by
    obtain ⟨γ, h⟩ := core_arithmetic_eq_lem_16776 τ hτ
    obtain ⟨hs, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := core_arithmetic_eq_lem_8840 h
    exact ⟨γ.1, γ.2, r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hs.1.apply i j] at this), matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩⟩

theorem matrix_linear_lt_lem_242 (g : ℕ) : 0 < abelianHeightsDef_404 g := Nat.succ_pos _

theorem matrix_linear_eq_lem_786 : CoreArithmeticNs3868.IsMatrixLePred16 abelianHeightsDef_404 := by
  have h := matrix_linear_eq_lem_7032 _ _ matrix_linear_eq_lem_14128 matrix_linear_eq_lem_4086
    (matrix_linear_eq_lem_7450 _ matrix_linear_eq_lem_4170 torus_fourier_eq_lem_40 matrix_linear_eq_lem_6096 combinatorics_graph_eq_lem_2152)
    matrix_linear_eq_lem_292
  intro g a b ha hb
  have hr : (zmodZmodDef g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (abelian_heights_lt_lem_88 g).ne'
  have hle : max (⌈2 * (((g : ℝ) + 3 * ((g : ℝ) + 1)) / (1 / (zmodZmodDef g : ℝ)) ^ 2)⌉₊ + 1) 1 ≤ abelianHeightsDef_404 g :=
    max_le (Nat.succ_le_succ (Nat.ceil_le.2 (le_of_eq (by push_cast; field_simp; ring)))) (matrix_linear_lt_lem_242 g)
  exact h g a b (hle.trans ha) (hle.trans hb)

theorem matrix_linear_prop_of_matrix_lem_284 (g n : ℕ) (hn : n = abelianHeightsDef_404 g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ k : ℕ,
    ∀ F, IsDiffSubmoduleMatrixEqPred ((k + 1) * (2 * n) ^ 2) τ F → CoreArithmeticNs42 (2 * n) (k + 1) τ F := by
  have h := matrix_linear_eq_lem_786 g
  rw [← hn] at h
  obtain ⟨N₀, rfl⟩ : ∃ N₀, n = N₀ + 1 := ⟨_, hn⟩
  intro τ hτ
  have hle : N₀ + 1 ≤ (2 * (N₀ + 1)) ^ 2 := by nlinarith
  have h1 : ∀ F, IsDiffSubmoduleMatrixEqPred ((2 * (N₀ + 1)) ^ 2) τ F → CoreArithmeticNs42 (2 * (N₀ + 1)) 1 τ F := fun F hF =>
    matrix_linear_prop_of_submodule_matrix_lem (by rintro _ ⟨u, rfl⟩; exact matrix_linear_prop_of_matrix_lem_124 (by omega) hτ u)
      (torus_fourier_eq_lem_40 g _ τ (by positivity) hτ F hF)
  intro k
  induction k with
  | zero => intro F hF; rw [zero_add, one_mul] at hF; exact h1 F hF
  | succ k ih =>
    intro F hF
    rw [add_mul (k + 1), one_mul] at hF
    refine matrix_linear_prop_of_submodule_matrix_lem ?_ (h _ _ (hle.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))) hle τ hτ F hF)
    rintro _ ⟨f, f', hf, hf', rfl⟩
    obtain ⟨P, hP, e⟩ := ih f hf
    obtain ⟨Q, hQ, e'⟩ := h1 f' hf'
    exact ⟨P * Q, hP.mul hQ, fun w => by simp [e, e']⟩

theorem matrix_prop_lem_56 (g n : ℕ) (en : n = abelianHeightsDef_404 g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ComplexAnalyticAnalysisNs.ConvexMeasureNs1988 (matrixMatrixDef_128 (2 * n) τ) := by
  have h := matrix_linear_prop_of_matrix_lem_284 g n en
  have hn : 0 < n := en ▸ matrix_linear_lt_lem_242 g
  intro τ hτ
  have hN : 0 < 2 * n := by omega
  have hN' : ((2 * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hd := fun c => matrix_linear_eq_lem_3716 g (2 * n) τ c hτ
  refine ⟨?_, fun z s v core_arithmetic_eq_lem_15176 => ?_, fun w a b => ?_⟩
  · obtain ⟨ε, hε, -, hs⟩ := matrix_linear_eq_lem_914 g (2 * n) τ hτ
    refine contDiff_pi.2 fun c => ?_
    have h1 : ContDiff ℂ 1 fun z : Fin g → ℂ => ((0 : matrixDef_580 g → ℂ), z) := by fun_prop
    have := (hs c).comp_contDiff h1 fun z => ⟨Metric.mem_ball_self hε, Set.mem_univ _⟩
    simpa [Function.comp_def, matrixSumMatrixDef_22, matrixMatrixDef_128] using this
  · have hl := Fintype.linearIndependent_iff.1 (Arithmetic2.AbelianHeights.WittSubspaceNs1154.witt_subspace_eq_lem_2102 g (2 * n) τ z hN ⟨n, rfl⟩ hτ)
      (fun o => o.elim s v) (by
        rw [Fintype.sum_option, ← core_arithmetic_eq_lem_15176]
        congr 1
        ext c
        have e1 : fderiv ℂ (matrixMatrixDef_128 (2 * n) τ) z v c =
            fderiv ℂ (fun w => matrixDef_362 (2 * n) τ w c) z v := by
          have := fderiv_pi (𝕜 := ℂ) (x := z) (φ := fun c w => matrixDef_362 (2 * n) τ w c) fun c => hd c z
          exact congrFun (congrArg (fun L : (Fin g → ℂ) →L[ℂ] CoreArithmeticNs3768 g (2 * n) → ℂ => L v) this) c
        have e2 : v = ∑ j, v j • (Pi.single j 1 : Fin g → ℂ) := by
          ext j; simp [Pi.single_apply]
        rw [e1]
        conv_rhs => rw [e2]
        simp)
    exact ⟨hl none, funext fun j => hl (some j)⟩
  · obtain ⟨P, hP, e⟩ := h τ hτ 7
      (fun x => matrixDef_362 (2 * n) τ ((2 * (2 * n : ℕ) : ℂ) • x - w) a *
        matrixDef_362 (2 * n) τ ((2 * (2 * n : ℕ) : ℂ) • x + w) b)
      ⟨((hd a).comp (by fun_prop)).mul ((hd b).comp (by fun_prop)), fun m x => ⟨by
        simp only [smul_add, add_sub_right_comm, add_right_comm _ _ w, matrix_linear_eq_of_matrix_lem_684 hN hτ.1], by
        simp only [smul_add, add_sub_right_comm, add_right_comm _ _ w, matrix_linear_eq_of_matrix_lem_674 hN hτ.1]
        rw [mul_mul_mul_comm, ← exp_add]
        congr 2
        simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        push_cast; ring⟩⟩
    refine ⟨fun x => eval x P, ⟨P, hP, fun _ => rfl⟩, fun z => ?_⟩
    have := e (((2 * n : ℕ) : ℂ)⁻¹ • z)
    simp only [smul_smul, mul_assoc, mul_inv_cancel₀ hN', mul_one, one_smul] at this
    exact this

theorem mvpoly_poly_ne_zero_of_matrix_lem_2 (g N n : ℕ) (hN : 0 < N) (hn : n = ((g + 1) * N ^ 2) ^ g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ W : (CoreArithmeticNs3768 g N → ℂ) →ₗ[ℂ] Option (Option (Fin g)) → ℂ,
      ∃ F : MvPolynomial (Option (Option (Fin g))) ℂ, F ≠ 0 ∧ F.IsHomogeneous ((g + 1) * n) ∧
        ∀ z, eval (W (matrixMatrixDef_128 N τ z)) F = 0 := by
  classical
  have core_arithmetic_le_lem_1142 : 0 < n := by rw [hn]; positivity
  intro τ hτ W
  let d : (Option (Fin g) → Fin (n + 1)) → Option (Option (Fin g)) →₀ ℕ := fun e =>
    Finsupp.equivFunOnFinite.symm fun o => o.elim ((g + 1) * n - ∑ j, (e j : ℕ)) fun j => e j
  have hdi : Function.Injective d := fun e e' h => funext fun j => Fin.ext (by
    simpa [d] using DFunLike.congr_fun h (some j))
  have IsPolyCoeffNatDegLePred6 : ∀ e, (monomial (d e) (1 : ℂ)).IsHomogeneous ((g + 1) * n) := by
    intro e
    refine isHomogeneous_monomial _ ?_
    have hle : ∑ j, (e j : ℕ) ≤ (g + 1) * n := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun j => (e j : ℕ)) n fun j _ => Nat.lt_succ_iff.1 (e j).2
      simpa using this
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    exact Nat.sub_add_cancel hle
  have hb := matrix_linear_ne_zero_lem_318 g N ((g + 1) * n) τ hN (by positivity) hτ
  generalize matrixMatrixDef_128 N τ = φ at hb ⊢
  clear_value d
  set V := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ | ∃ G : MvPolynomial (CoreArithmeticNs3768 g N) ℂ,
    G.IsHomogeneous ((g + 1) * n) ∧ f = fun z => eval (φ z) G} with hV
  let Λ : MvPolynomial (CoreArithmeticNs3768 g N) ℂ →ₗ[ℂ] (Fin g → ℂ) → ℂ :=
    { toFun := fun G z => eval (φ z) G
      map_add' := fun G H => funext fun z => by simp
      map_smul' := fun c G => funext fun z => by simp [smul_eval] }
  have hfin : FiniteDimensional ℂ V := by
    refine Submodule.finiteDimensional_of_le
      (S₂ := (restrictTotalDegree (CoreArithmeticNs3768 g N) ℂ ((g + 1) * n)).map Λ) (Submodule.span_le.2 ?_)
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, (mem_restrictTotalDegree _ _ _).2 hG.totalDegree_le, rfl⟩
  have hmem : ∀ e, (fun z => eval (W (φ z)) (monomial (d e) (1 : ℂ))) ∈ V := by
    intro e
    obtain ⟨P, hP, coreArithmeticDef_660⟩ := ComplexAnalyticAnalysisNs.complex_analytic_eq_of_mvpoly_poly_lem_26 (IsPolyCoeffNatDegLePred6 e) W
    refine Submodule.subset_span ⟨P, hP, ?_⟩
    funext z
    exact coreArithmeticDef_660 (φ z)
  obtain ⟨f, hf⟩ : ∃ f : (Option (Fin g) → Fin (n + 1)) → V,
      ∀ e z, (f e).1 z = eval (W (φ z)) (monomial (d e) (1 : ℂ)) := ⟨fun e => ⟨_, hmem e⟩, fun _ _ => rfl⟩
  have hnl : ¬ LinearIndependent ℂ f := by
    intro hl
    have h1 := hl.fintype_card_le_finrank.trans hb
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option] at h1
    have h2 : ((g + 1) * n * N ^ 2) ^ g = n ^ (g + 1) := by
      rw [mul_right_comm, mul_pow, ← hn, pow_succ']
    rw [h2] at h1
    exact absurd h1 (not_le.2 (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (Nat.succ_ne_zero g)))
  obtain ⟨c, hc, e₀, he₀⟩ := Fintype.not_linearIndependent_iff.1 hnl
  refine ⟨∑ e, C (c e) * monomial (d e) 1, fun h0 => he₀ ?_,
    IsHomogeneous.sum _ _ _ fun e _ => (IsPolyCoeffNatDegLePred6 e).C_mul _, fun z => ?_⟩
  · have := congrArg (fun P : MvPolynomial (Option (Option (Fin g))) ℂ => P.coeff (d e₀)) h0
    simpa [coeff_sum, coeff_monomial, hdi.eq_iff] using this
  · have := congrFun (congrArg Subtype.val hc) z
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hf,
      Submodule.coe_zero, Pi.zero_apply] at this
    simp only [map_sum, map_mul, eval_C]
    exact this

theorem matrix_prop_lem_74 (g N K : ℕ) (hN : 0 < N) (h2 : 2 ∣ N) : ∀ M : ℕ, 0 < M → N * K.factorial ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ComplexAnalyticAnalysisNs.ConvexMeasureNs58 (matrixMatrixDef_128 N τ) (IsMatrixMatrixExistsPred12 τ M) K := by
  let m : ℕ → ℕ := fun k => N * (k + 1).factorial
  have hm : ∀ k, 0 < m k := fun k => Nat.mul_pos hN (Nat.factorial_pos _)
  have h := fun k => WittSubspaceNs1154.witt_subspace_eq_zero_of_mvpoly_poly_lem_4 g N (k + 1) hN h2
  intro M hM hd τ hτ k hk G hG core_arithmetic_eq_lem_15176 z
  cases k with
  | zero =>
    have h1 := hG.complex_analytic_eq_lem_742 0 (matrixMatrixDef_128 N τ z)
    have h2 := hG.complex_analytic_eq_lem_742 0 (matrixMatrixDef_128 N τ (IsMatrixMatrixExistsPred12 τ M 0))
    rw [zero_smul, pow_zero, one_mul] at h1 h2
    rw [← h1, h2, core_arithmetic_eq_lem_15176]
  | succ k =>
    obtain ⟨P, hP, e⟩ := hG
    obtain ⟨l, hl⟩ : m k ∣ M := (mul_dvd_mul_left N (Nat.factorial_dvd_factorial hk)).trans hd
    rw [e]
    refine h k τ P hτ hP (fun p q => ?_) z
    have h_ne_zero_hyp_608 : (l : ℂ) ≠ 0 := by
      rintro h0
      rw [Nat.cast_eq_zero.1 h0] at hl
      omega
    have hm0 : (m k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hm k).ne'
    have : IsMatrixMatrixExistsPred12 τ M (l • (p, q)) = polynomialRingsDef_88 τ (m k) p q := by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ]
      show (l : ℂ) • (M : ℂ)⁻¹ • matrixMatrixDef_236 τ p q = (m k : ℂ)⁻¹ • matrixMatrixDef_236 τ p q
      rw [smul_smul, hl]
      congr 1
      push_cast; field_simp
    show eval (matrixMatrixDef_128 N τ (polynomialRingsDef_88 τ (m k) p q)) P = 0
    rw [← this, ← e]
    exact core_arithmetic_eq_lem_15176 _

theorem matrix_linear_exists_lem_44 (g M : ℕ) (hM : 0 < M) (log_height_le_lem_26 : matrix_linear_exists_lem_1164 g ∣ M) (τ τ' : ArtinGaloisNs1088 g) (hτ : Siegel τ) (hτ' : Siegel τ')
    (h_step_hyp_2004 : IsMatrixMatrixExistsPred16 M τ τ') :
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, CoreArithmeticNs3394 (M * 2) γ ∧ τ' = matrixMatrixDef_20 γ τ := by
  obtain ⟨n, en⟩ : ∃ n, n = abelianHeightsDef_404 g := ⟨_, rfl⟩
  have hn : 0 < n := en ▸ matrix_linear_lt_lem_242 g
  have sumDef_588 := matrix_prop_lem_56 g n en
  have hN : 0 < 2 * n := by omega
  have hrel := mvpoly_poly_ne_zero_of_matrix_lem_2 g (2 * n) _ hN rfl
  have hden := matrix_prop_lem_74 g (2 * n) (IsSumLePred16 g) hN ⟨n, rfl⟩
  have hmM : 2 * n * (IsSumLePred16 g).factorial ∣ M := by rw [en]; exact log_height_le_lem_26
  have hNM : 2 * n ∣ M := (dvd_mul_right _ _).trans hmM
  have h2 : 2 ∣ M := (dvd_mul_right _ _).trans hNM
  have eK : IsSumLePred16 g = Fintype.card (CoreArithmeticNs3768 g (2 * n)) * ((g + 1) * ((g + 1) * (2 * n) ^ 2) ^ g) +
      (g + 1) * ((g + 1) * (2 * n) ^ 2) ^ g + 16 := by
    rw [IsSumLePred16, ← en, add_mul, one_mul, two_mul g, pow_add]
    simp
  obtain ⟨R, b, hR⟩ := ComplexAnalyticAnalysisNs.polynomial_rings_exists_of_mvpoly_poly_lem_52 (κ := Option (Fin g)) (sumDef_588 τ hτ) (sumDef_588 τ' hτ') (IsMatrixMatrixExistsPred12 τ M) (IsMatrixMatrixExistsPred12 τ' M)
    (by simp [add_comm]) (hrel τ hτ) (by omega) (by omega) (by omega) (hden M hM hmM τ hτ) (hden M hM hmM τ' hτ')
    fun a => by
      obtain ⟨s, hs, e⟩ := core_arithmetic_eq_lem_6226 g (2 * n) M τ τ' a.1 a.2 hM hNM hτ.1 hτ'.1 h_step_hyp_2004
      refine ⟨s⁻¹, inv_ne_zero hs, ?_⟩
      show matrixMatrixDef_128 (2 * n) τ (polynomialRingsDef_88 τ M a.1 a.2) =
        s⁻¹ • matrixMatrixDef_128 (2 * n) τ' (polynomialRingsDef_88 τ' M a.1 a.2)
      rw [e, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hF : ∀ z, IsMatrixExistsPred224 2 τ τ' z
      (LinearMap.toMatrix' (R : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) *ᵥ z + b) := by
    intro z
    obtain ⟨s, hs, e⟩ := hR z
    refine ⟨s, hs, funext fun c => ?_⟩
    obtain ⟨c', hc'⟩ := convex_measure_prop_lem_20 hn c
    have := congrFun e c'
    simp only [matrixMatrixDef_128, Pi.smul_apply, hc'] at this
    rw [LinearMap.toMatrix'_mulVec]
    exact this
  refine core_arithmetic_eq_lem_4920 core_arithmetic_eq_lem_23976 WittSubspaceNs1154.witt_subspace_eq_lem_2032
    (core_arithmetic_lt_lem_910 matrix_linear_eq_lem_3716 WittSubspaceNs1154.witt_subspace_eq_lem_2032
      WittSubspaceNs1154.core_arithmetic_eq_lem_19734 core_arithmetic_eq_lem_23976 convex_measure_eq_lem_4632)
    g M τ τ' _ b hM h2 hτ hτ' hF fun p q => ?_
  obtain ⟨κ₁, hκ₁, e₁⟩ := hF (polynomialRingsDef_88 τ M p q)
  obtain ⟨κ₂, hκ₂, e₂⟩ := core_arithmetic_eq_lem_6226 g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 h_step_hyp_2004
  rw [Nat.cast_ofNat]
  refine WittSubspaceNs1154.core_arithmetic_eq_lem_19734 g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
  rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]

end MatrixLinearNs2372.N
