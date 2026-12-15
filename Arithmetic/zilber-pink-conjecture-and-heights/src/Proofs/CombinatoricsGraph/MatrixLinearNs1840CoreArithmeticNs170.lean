import Proofs.MatrixLinear.MatrixLinearNs1840SumLeCard
import Proofs.MatrixLinear.MatrixLinearNs1840MatrixLinearEq
import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalyticEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs2394ExpLe462
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 MatrixLinearNs2678 CoreArithmeticNs908 MatrixLinearNs42 ConvexMeasureNs1988 ConvexMeasureNs104 Eqv complexAnalyticDef_72)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108.G

def CoreArithmeticNs170 (γ : IsMultiplicativeSpectrumPoint (g + r)) (γ₀ : IsMultiplicativeSpectrumPoint g) : Prop := MatrixLinearNs1276 γ ∧ γ₀.1 = artin_galois_mem_lem_1100 γ.1
section
variable (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) {γ δ : IsMultiplicativeSpectrumPoint (g + r)} {γ₀ δ₀ : IsMultiplicativeSpectrumPoint g}
include log_sum_prod_exists_lem
theorem CoreArithmeticNs170.matrix_linear_exists_lem_22 (h : CoreArithmeticNs170 γ γ₀) : ∃ b c, c.IsSymm ∧ combinatoricsGraphDef_32 γ.1 = combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ₀.1) b c := by
  obtain ⟨γ', h1, b, c, hc, e⟩ := (((log_sum_prod_exists_lem g r).1 ℚ).1 _).1 ((log_sum_prod_exists_lem g r).2.2.1 γ h.1).1
  have e1 : combinatoricsGraphDef_32 γ₀.1 = γ' := by
    rw [h.2, ← (((log_sum_prod_exists_lem g r).1 ℚ).2.2 γ' h1 b c).1, ← e]
    rfl
  exact ⟨b, c, hc, e1 ▸ e⟩
theorem combinatorics_graph_exists_lem_82 (h : MatrixLinearNs1276 γ) : ∃ γ₀, CoreArithmeticNs170 γ γ₀ :=
  let ⟨_, γ₀, _, _, e, _⟩ := (log_sum_prod_exists_lem g r).2.2.1 γ h
  ⟨γ₀, h, e⟩
include sqrtNormIntegralDef
theorem CoreArithmeticNs170.mul (h : CoreArithmeticNs170 γ γ₀) (h' : CoreArithmeticNs170 δ δ₀) : CoreArithmeticNs170 (γ * δ) (γ₀ * δ₀) := by
  obtain ⟨P, hP⟩ := (log_sum_prod_exists_lem g r).2.1
  refine ⟨(hP _).1 (P.mul_mem ((hP _).2 h.1) ((hP _).2 h'.1)), Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_⟩
  obtain ⟨b, c, -, e⟩ := h.matrix_linear_exists_lem_22 log_sum_prod_exists_lem
  obtain ⟨b', c', -, e'⟩ := h'.matrix_linear_exists_lem_22 log_sum_prod_exists_lem
  change combinatoricsGraphDef_32 (γ₀ * δ₀).1 = artin_galois_mem_lem_1100 (combinatoricsGraphDef_32 (γ * δ).1)
  rw [OptimalSubvarieties.matrix_eq_lem_772, OptimalSubvarieties.matrix_eq_lem_772, e, e', (((log_sum_prod_exists_lem g r).1 ℚ).2.2 _ ((sqrtNormIntegralDef g).2.1 γ₀).1 b c).2.1,
    (((log_sum_prod_exists_lem g r).1 ℚ).2.2 _ (mul_mem ((sqrtNormIntegralDef g).2.1 γ₀).1 ((sqrtNormIntegralDef g).2.1 δ₀).1) _ _).1]
theorem CoreArithmeticNs170.core_arithmetic_eq_lem_90 (h : CoreArithmeticNs170 γ γ₀) : CoreArithmeticNs170 γ⁻¹ γ₀⁻¹ := by
  obtain ⟨P, hP⟩ := (log_sum_prod_exists_lem g r).2.1
  obtain ⟨γ', h'⟩ := combinatorics_graph_exists_lem_82 log_sum_prod_exists_lem ((hP _).1 (P.inv_mem ((hP _).2 h.1)))
  have e := (h'.mul sqrtNormIntegralDef log_sum_prod_exists_lem h).2
  rw [inv_mul_cancel] at e
  have e1 : γ' * γ₀ = 1 := Subtype.ext (e.trans
    (Matrix.submatrix_one _ ((Fin.castAdd_injective g r).sumMap (Fin.castAdd_injective g r))))
  rwa [← eq_inv_of_mul_eq_one_left e1]
theorem CoreArithmeticNs170.tau_2 (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (h : CoreArithmeticNs170 γ γ₀) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    OptimalSubvarieties.tau_2 (arithmeticAction γ.1 T) = arithmeticAction γ₀.1 (OptimalSubvarieties.tau_2 T) := by
  obtain ⟨b, c, hc, e⟩ := h.matrix_linear_exists_lem_22 log_sum_prod_exists_lem
  obtain ⟨z0, IsSchemesCurvesNeZeroPred10, -⟩ := (abelian_heights_eq_lem_2914 g r).1 T hT
  have e1 := ((abelian_heights_eq_lem_2914 g r).2.1 (OptimalSubvarieties.tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T) _ IsSchemesCurvesNeZeroPred10).2.2.2.2 _ ((sqrtNormIntegralDef g).2.1 γ₀).1 b c hc
  rw [z0, ← e, ← (sqrtNormIntegralDef (g + r)).1, ← (sqrtNormIntegralDef g).1] at e1
  rw [e1]
  ext i j
  simp [OptimalSubvarieties.tau_2, IsConvexMeasureExistsPred2]
theorem matrix_linear_eq_lem_5134 (val_fld_1812 : IsDetIffPred6) (h : MatrixLinearNs1276 γ) (h' : MatrixLinearNs1276 δ) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    arithmeticAction δ.1 T ∈ absDef_574 g r ∧ arithmeticAction (γ * δ).1 T = arithmeticAction γ.1 (arithmeticAction δ.1 T) := by
  obtain ⟨a, -, b⟩ := (val_fld_1812 g r T hT).2.2.2 _ ((log_sum_prod_exists_lem g r).2.2.1 δ h').1
  rw [(sqrtNormIntegralDef (g + r)).1, (sqrtNormIntegralDef (g + r)).1, (sqrtNormIntegralDef (g + r)).1, OptimalSubvarieties.matrix_eq_lem_772]
  exact ⟨a, b _ ((log_sum_prod_exists_lem g r).2.2.1 γ h).1⟩
theorem combinatorics_graph_prop_lem_628 (val_fld_2816 : IsMatrixLinearMemPred62) (h : MatrixLinearNs1276 γ) {𝔩 h_step_hyp_27536 : Lie (g + r)} (c : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536) {T : ArtinGaloisNs1088 (g + r)} (a : OptimalSubvarieties.ConvexMeasureNs1540 𝔩 T) :
    OptimalSubvarieties.ConvexMeasureNs1540 h_step_hyp_27536 (arithmeticAction γ.1 T) := by
  rw [(sqrtNormIntegralDef (g + r)).1]
  exact (((val_fld_2816 g r _ ((log_sum_prod_exists_lem g r).2.2.1 γ h).1).2.2.2 _ _ c).2.2 T a.1).2.1 a
end

theorem exp_le_lem_580 (C n W Y : ℝ) (c k N : ℕ) (hC : 1 ≤ C) (hn : 0 ≤ n) (hW : 0 ≤ W) (hY : 2 ≤ Y)
    (hk : (2 : ℝ) ^ k ≤ Real.exp ((2 * c + 3) * Y)) (hN : (N : ℝ) ≤ Real.exp W) {B : ℝ}
    (hB : B = Real.exp (2 * (W + (C + n + 2 * c + 8) * Y))) :
    2 ≤ B ∧ C ≤ B ∧ Real.exp Y ≤ B ∧ N ≤ B ∧ 3 * 2 ^ k * (n * (n * (N * Real.exp Y) * N)) ≤ B := by
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have a1 : 0 ≤ c * Y := by positivity
  have a2 : C ≤ C * Y := by nlinarith
  have a3 : n ≤ n * Y := by nlinarith
  subst hB
  refine ⟨(ComplexAnalyticNs108.CoreArithmeticNs2394.exp_le_lem_462 2).trans (Real.exp_le_exp.2 (by linarith)), (ComplexAnalyticNs108.CoreArithmeticNs2394.exp_le_lem_462 C).trans (Real.exp_le_exp.2 (by linarith)),
    Real.exp_le_exp.2 (by linarith), hN.trans (Real.exp_le_exp.2 (by linarith)), ?_⟩
  calc _ ≤ Real.exp 3 * Real.exp ((2 * c + 3) * Y) * (Real.exp n * (Real.exp n * (Real.exp W * Real.exp Y) * Real.exp W)) := by
        gcongr <;> exact ComplexAnalyticNs108.CoreArithmeticNs2394.exp_le_lem_462 _
    _ ≤ _ := by
        simp only [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)

theorem combinatorics_graph_prop_lem_1428 (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (matrix_linear_le_lem_506 : ComplexAnalyticNs108.IsComplexAnalyticExistsPred14) (ch : ComplexAnalyticNs108.PolynomialRingsMapsNs) (prop : ComplexAnalyticNs108.IsDiffCardNormEqZeroPred) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138)
    (val_fld_1812 : IsDetIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (matrix_linear_eq_lem_2898 : IsMatrixLinearMemPred68) (core_arithmetic_lt_lem_330 : MvpolyPolyTotDegStruct32) (fix : ArtinGaloisStruct484) (adm : IsMatrixLinearIffPred118) (c1 : SchemesCurvesNs34) (c2 : ArtinGaloisNs674) (matrix_linear_prop_lem_1626 : IsSubmoduleAbsExistsPred46) (matrix_linear_eq_lem_3406 : coreArithmeticDef_2390) :
    ZmodStruct6 := by
  intro g r c₀
  obtain ⟨C, hC, hE⟩ := matrix_linear_le_lem_506 g
  obtain ⟨_, -, h_exp_le_hyp_114⟩ := matrix_linear_le_lem_506 (g + r)
  obtain ⟨artinGaloisDef_92, hB⟩ := core_arithmetic_lt_lem_330 g r
  obtain ⟨c₁, h₁⟩ := c1 g r
  obtain ⟨c₂, h₂⟩ := c2 g r
  obtain ⟨coreArithmeticDef_2748, hA⟩ := matrix_linear_prop_lem_1626 g r c₀
  obtain ⟨c, hc⟩ := ComplexAnalyticNs108.CoreArithmeticNs2394.exp_le_lem_386 (((c₁ + c₂) * (artinGaloisDef_92 + 1) * 2 : ℕ) : ℝ) (C + Fintype.card (artinGaloisDef_1040 (g + r)) + 2 * c₁ + 8)
    (2 * c₁ + 3) (Nat.cast_nonneg _) (by positivity) (by positivity) coreArithmeticDef_2748
  refine ⟨c * coreArithmeticDef_2748, fun Γ _ ρ π 𝒯 A a lam Y δ D hδ hb => ?_⟩
  have hY := D.two
  obtain ⟨h_step_hyp_5020, hnum⟩ := hc Y hY
  obtain ⟨𝔮, P, hP, core_arithmetic_eq_lem_7230⟩ := hA Γ ρ π 𝒯 A a lam Y (Y ^ c) δ D hδ hb h_step_hyp_5020
  obtain ⟨t₀, ht₀⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos _).trans_le hP))
  obtain ⟨hball, hT₀, h_step_hyp_50548, N, N', γ, hN, hN', h_step_hyp_45532, hSp, hγ, g1, g2, q, v₀, s₀, 𝔥, U, L, hG⟩ := core_arithmetic_eq_lem_7230 t₀ ht₀
  refine ⟨_, hT₀, N, N', by rwa [pow_mul], by rwa [pow_mul], h_step_hyp_45532, h_step_hyp_50548 ▸ hSp,
    matrix_linear_eq_lem_3406 g r c₀ Γ ρ π 𝒯 A a lam Y D _ hT₀ ?_⟩
  obtain ⟨h_step_hyp_7150, hc0, -⟩ := D.base
  obtain ⟨k, hk, hch⟩ := D.ch
  obtain ⟨k', hk'⟩ : ∃ k', k' = (c₁ + 1) * (k + 1) + 1 := ⟨_, rfl⟩
  have h_le_hyp_2840 : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₁ + 3) * Y) := (ComplexAnalyticNs108.CoreArithmeticNs2394.exp_exists_lem_6 k').trans (Real.exp_le_exp.2 (by
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    rw [hk']; push_cast; nlinarith))
  have hW : 0 ≤ (Y ^ c) ^ coreArithmeticDef_2748 := by positivity
  obtain ⟨B, eB⟩ : ∃ B, B = Real.exp (2 * ((Y ^ c) ^ coreArithmeticDef_2748 + (C + Fintype.card (artinGaloisDef_1040 (g + r)) + 2 * c₁ + 8) * Y)) := ⟨_, rfl⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := exp_le_lem_580 C _ _ Y c₁ k' N' hC (Nat.cast_nonneg _) hW hY h_le_hyp_2840 hN' eB
  obtain ⟨n, n1, polynomial_rings_not_lem_24⟩ : ∃ n : ℕ, n * 2 ^ k' ≤ P.card ∧ (1 / 4) ^ n * (B ^ (artinGaloisDef_92 + 1)) ^ (c₁ + c₂) ≤ 1 := by
    have hU : 0 ≤ (Y ^ c) ^ coreArithmeticDef_2748 + (C + Fintype.card (artinGaloisDef_1040 (g + r)) + 2 * c₁ + 8) * Y := by positivity
    generalize (Y ^ c) ^ coreArithmeticDef_2748 + (C + Fintype.card (artinGaloisDef_1040 (g + r)) + 2 * c₁ + 8) * Y = V at hU eB hnum
    refine ⟨⌈(((c₁ + c₂) * (artinGaloisDef_92 + 1) * 2 : ℕ) : ℝ) * V⌉₊, ?_, ?_⟩
    · have := (mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le h_le_hyp_2840 (by positivity) (by positivity)).trans
        (hnum.trans hP)
      exact_mod_cast this
    · have h1 := Nat.le_ceil ((((c₁ + c₂) * (artinGaloisDef_92 + 1) * 2 : ℕ) : ℝ) * V)
      generalize ⌈(((c₁ + c₂) * (artinGaloisDef_92 + 1) * 2 : ℕ) : ℝ) * V⌉₊ = n at h1 ⊢
      have h2 : (B ^ (artinGaloisDef_92 + 1)) ^ (c₁ + c₂) ≤ 4 ^ n := by
        rw [eB, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (le_trans (le_of_eq (by push_cast; ring)) h1)).trans ?_
        rw [← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ ≤ (1 / 4 : ℝ) ^ n * 4 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
  clear eB hnum h_le_hyp_2840 hN' hW hP
  have x1 : B ≤ B ^ (artinGaloisDef_92 + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have core_arithmetic_le_lem_5742 : C * B ^ artinGaloisDef_92 * 1 ≤ B ^ (artinGaloisDef_92 + 1) := by
    rw [mul_one, pow_succ']; exact mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_4406 (by positivity)
  have core_arithmetic_le_lem_5916 : B ^ artinGaloisDef_92 ≤ B ^ (artinGaloisDef_92 + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have matrix_linear_le_lem_2338 : ∀ e ≤ c₁ + c₂, (1 / 4) ^ n * (B ^ (artinGaloisDef_92 + 1)) ^ e ≤ 1 := fun e he =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) he) (by positivity)).trans polynomial_rings_not_lem_24
  obtain ⟨γ₀, p0⟩ := combinatorics_graph_exists_lem_82 log_sum_prod_exists_lem hγ
  obtain ⟨δ₀, p1⟩ := combinatorics_graph_exists_lem_82 log_sum_prod_exists_lem hδ
  have pp := p0.mul sqrtNormIntegralDef log_sum_prod_exists_lem p1
  have complex_analytic_eq_lem_442 : ∀ t ∈ closedBall a.c (a.R / 18), a.β t ∈ ArtinGaloisNs2080 (g + r) := fun t ht =>
    h_step_hyp_7150.2.2 (closedBall_subset_ball (by linarith [h_step_hyp_7150.1]) ht)
  have polynomial_rings_lt_lem_158 := h_step_hyp_7150.2.2 (mem_ball_self h_step_hyp_7150.1)
  have matrix_eq_zero_lem_168 : AbelianHeightsNs314 (Fintype.card (artinGaloisDef_1040 (g + r)) * (Fintype.card (artinGaloisDef_1040 (g + r)) * (N' * Real.exp Y) * N'))
      (IsAbsExistsPred380 (complexAnalyticDef_36 (γ * δ) (a.β a.c))) := by
    rw [((core_arithmetic_eq_lem_9840 _).2.2.2 δ _ polynomial_rings_lt_lem_158).2.2.2 γ, ((prop_fld_68 _).2.2 γ).2 _ ((core_arithmetic_eq_lem_9840 _).2.2.2 δ _ polynomial_rings_lt_lem_158).2.1, hc0]
    exact norm_le_lem_362 (norm_le_lem_362 (matrix_iff_lem_2.2 g1) hb) (matrix_iff_lem_2.2 g2)
  have z0 : ∀ t ∈ P, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction (γ * δ).1 (sum_mem_lem_1990 lam (a.β t₀)))) (arithmeticAction (γ * δ).1 (sum_mem_lem_1990 lam (a.β t))) := fun t ht => by
    obtain ⟨-, a1, a2, -⟩ := core_arithmetic_eq_lem_7230 t ht
    obtain ⟨a3, polynomial_rings_le_lem_1128⟩ := matrix_linear_eq_lem_5134 sqrtNormIntegralDef log_sum_prod_exists_lem val_fld_1812 hγ hδ (D.mem a1)
    obtain ⟨polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := matrix_linear_eq_lem_5134 sqrtNormIntegralDef log_sum_prod_exists_lem val_fld_1812 hγ hδ (D.mem hT₀)
    rw [polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_148]
    exact combinatorics_graph_prop_lem_628 sqrtNormIntegralDef log_sum_prod_exists_lem val_fld_2816 hγ ((matrix_linear_eq_lem_2898 g r _ polynomial_rings_le_lem_1056).2.2.2 γ hγ) (by rw [h_step_hyp_50548, ← a2]; exact (matrix_linear_eq_lem_2898 g r _ a3).1)
  rw [← (matrix_linear_eq_lem_5134 sqrtNormIntegralDef log_sum_prod_exists_lem val_fld_1812 hγ hδ (D.mem hT₀)).2] at hG
  generalize γ * δ = κ at pp matrix_eq_zero_lem_168 z0 hG
  generalize γ₀ * δ₀ = inf_place_fld_8 at pp
  have pc : ∀ ω, CoreArithmeticNs170 (complexAnalyticDef_72 κ ρ ω) (complexAnalyticDef_72 inf_place_fld_8 π ω) := fun ω => (pp.mul sqrtNormIntegralDef log_sum_prod_exists_lem (D.prop_fld_1120 ω)).mul sqrtNormIntegralDef log_sum_prod_exists_lem (pp.core_arithmetic_eq_lem_90 sqrtNormIntegralDef log_sum_prod_exists_lem)
  have matrix_linear_eq_lem_13958 : ∀ ω, arithmeticAction (complexAnalyticDef_72 κ ρ ω).1 (arithmeticAction κ.1 (sum_mem_lem_1990 lam (a.β t₀))) = arithmeticAction κ.1 (arithmeticAction (ρ ω).1 (sum_mem_lem_1990 lam (a.β t₀))) := fun ω => by
    rw [← (matrix_linear_eq_lem_5134 sqrtNormIntegralDef log_sum_prod_exists_lem val_fld_1812 (pc ω).1 pp.1 (D.mem hT₀)).2, ← (matrix_linear_eq_lem_5134 sqrtNormIntegralDef log_sum_prod_exists_lem val_fld_1812 pp.1 (D.prop_fld_1120 ω).1 (D.mem hT₀)).2,
      ComplexAnalyticNs108.complex_analytic_mem_lem_38, inv_mul_cancel_right]
  have val_fld_3474 : ∀ w ∈ ArtinGaloisNs2080 (g + r), Eqv (3 * 2 ^ k') (sym (complexAnalyticDef_36 κ (a.β a.c))) (sym w) → ArtinGaloisNs1758 (B ^ artinGaloisDef_92) (sum_mem_lem_1990 lam w) := by
    intro w hw he
    have h1 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ one_le_two
    exact ⟨(hB lam w hw).1, (hB lam w hw).2.2 B mvpoly_poly_eq_lem_1986 (D.sz.trans polynomial_rings_eq_lem_3516) (artin_galois_le_lem_50
      ((((h_exp_le_hyp_114 _ ((core_arithmetic_eq_lem_9840 _).2.2.2 κ _ polynomial_rings_lt_lem_158).2.1).2.2.2 _ hw).2 _ (by linarith) he).2.2.2.2.1 _ matrix_eq_zero_lem_168) core_arithmetic_le_lem_4402)⟩
  have up : ∀ T : ArtinGaloisNs1088 (g + r), ArtinGaloisNs1758 (B ^ artinGaloisDef_92) T → ArtinGaloisNs1758 (B ^ (artinGaloisDef_92 + 1)) T := fun T h =>
    ⟨h.1, artin_galois_le_lem_50 h.2.1 core_arithmetic_le_lem_5916, artin_galois_le_lem_50 h.2.2.1 core_arithmetic_le_lem_5916, artin_galois_le_lem_50 h.2.2.2.1 core_arithmetic_le_lem_5916, artin_galois_le_lem_50 h.2.2.2.2 core_arithmetic_le_lem_5916⟩
  have h_diff_hyp_2 : ∀ i j, Differentiable ℂ fun w : complexAnalyticDef_90 (g + r) => sum_mem_lem_1990 lam w i j := fun i j => by
    have : Differentiable ℂ fun w : complexAnalyticDef_90 (g + r) => sym w i j := by
      simp only [sym, Matrix.of_apply]
      split_ifs <;> exact differentiable_apply _
    exact this.add_const _
  have matrix_det_eq_lem_252 : ∀ ω, ConvexMeasureNs104 A (c₁ + 1) ω → ArtinGaloisNs1758 (B ^ artinGaloisDef_92) (arithmeticAction (complexAnalyticDef_72 κ ρ ω).1 (arithmeticAction κ.1 (sum_mem_lem_1990 lam (a.β t₀)))) ∧
      PolynomialRingsNs2168 (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction κ.1 (sum_mem_lem_1990 lam (a.β t₀)))) (B ^ (artinGaloisDef_92 + 1)) ((1 / 4) ^ n)
        (arithmeticAction (complexAnalyticDef_72 κ ρ ω).1 (arithmeticAction κ.1 (sum_mem_lem_1990 lam (a.β t₀)))) := fun ω hω => by
    have s1 := (ch _ k a h_step_hyp_7150).2.2 Γ ρ A _ ω hch hω
    rw [← hk'] at s1
    obtain ⟨s2, witt_subspace_eq_lem_2272⟩ := ((ch _ k' a h_step_hyp_7150).1 _ s1).2.2 _ _ ((prop_fld_68 _).2.2 κ).1 fun v core_arithmetic_eq_lem_15176 => ((core_arithmetic_eq_lem_9840 _).2.2.2 κ v core_arithmetic_eq_lem_15176).2.1
    have abelianHeightsDef_260 := ((core_arithmetic_eq_lem_9840 _).2.2.2 (ρ ω) _ (complex_analytic_eq_lem_442 t₀ hball)).2.1
    rw [matrix_linear_eq_lem_13958, ← (hB lam _ (complex_analytic_eq_lem_442 t₀ hball)).2.1 _ (D.prop_fld_1120 ω).1, ← (hB lam _ abelianHeightsDef_260).2.1 κ pp.1]
    have witt_subspace_eq_lem_3180 := val_fld_3474 _ ((core_arithmetic_eq_lem_9840 _).2.2.2 κ _ abelianHeightsDef_260).2.1 (prop _ k' 0 _ _ (fun _ => 0) 0 ∅ s2 (differentiable_const _) witt_subspace_eq_lem_2272
      (fun _ _ _ => norm_zero.le) (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₀ hball).2
    exact ⟨witt_subspace_eq_lem_3180, up _ witt_subspace_eq_lem_3180, fun F M hF hM h0 => (prop _ k' n _ _ (fun w => F (sum_mem_lem_1990 lam w)) M P s2 (hF _ h_diff_hyp_2) witt_subspace_eq_lem_2272
      (fun w hw he => hM _ (up _ (val_fld_3474 w hw he))) (fun t ht => ⟨(core_arithmetic_eq_lem_7230 t ht).1, h0 _ (by
        rw [ComplexAnalyticNs108.complex_analytic_eq_lem_306, (hB lam _ (complex_analytic_eq_lem_442 t (core_arithmetic_eq_lem_7230 t ht).1)).2.1 κ pp.1]; exact z0 t ht)⟩) n1 t₀ hball).1⟩
  have wd : ∀ ω ∈ A, ConvexMeasureNs104 A (c₁ + 1) ω := fun ω hω => ⟨[ω], by simp, by simpa using hω, by simp⟩
  have v1 := (matrix_det_eq_lem_252 1 ⟨[], by simp, by simp, rfl⟩).1
  rw [map_one, core_arithmetic_eq_lem_248] at v1
  have s0 : OptimalSubvarieties.tau_2 (arithmeticAction κ.1 (sum_mem_lem_1990 lam (a.β t₀))) ∈ absDef_314 g := v1.1.right
  have F := ComplexAnalyticNs108.complex_analytic_eq_lem_234 sqrtNormIntegralDef D.pure fun _ => inf_place_fld_8
  have hm : ∀ T ∈ 𝒯, (fun _ => OptimalSubvarieties.tau_2 (arithmeticAction κ.1 T)) ∈ ComplexAnalyticNs108.matrix_linear_eq_lem_120 (fun _ => inf_place_fld_8) '' ((fun T _ => OptimalSubvarieties.tau_2 T) '' 𝒯) := fun T hT =>
    ⟨_, ⟨T, hT, rfl⟩, funext fun _ => (pp.tau_2 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 (D.mem hT)).symm⟩
  have ad := adm g r _ _ 𝔥 U L _ ((hG.2.2.1.map _).smul _) hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1
  have pu := h₁ Γ (complexAnalyticDef_72 κ ρ) (complexAnalyticDef_72 inf_place_fld_8 π) _ A _ _ N' 𝔥 _ _ F D.gen (mvpoly_poly_eq_lem_1986.trans x1) (polynomial_rings_exists_lem_690.trans x1) (fun ω hω => by
      obtain ⟨a1, -, a2, -⟩ := (matrix_det_eq_lem_252 ω (wd ω hω)).1
      have a3 : OptimalSubvarieties.tau_2 _ ∈ absDef_314 g := a1.2
      rw [(pc ω).tau_2 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 v1.1] at a2 a3
      have polynomial_rings_le_lem_1128 := (hE _ s0).1 (complexAnalyticDef_72 inf_place_fld_8 π ω)
      exact ⟨matrix_iff_lem_2.1 (artin_galois_le_lem_50 (((hE _ s0).2.2.2 _ a3).1 _ 1 _ zero_le_one v1.2.2.1 a2 fun x => by
          rw [one_pow, one_mul]; exact (polynomial_rings_le_lem_1128 x).le) core_arithmetic_le_lem_5742),
        matrix_iff_lem_2.1 (artin_galois_le_lem_50 (((hE _ a3).2.2.2 _ s0).1 _ 1 (complexAnalyticDef_30 ℝ (complexAnalyticDef_72 inf_place_fld_8 π ω)⁻¹) zero_le_one a2 v1.2.2.1 fun x => by
          rw [one_pow, one_mul, ← polynomial_rings_le_lem_1128, Matrix.mulVec_mulVec, core_arithmetic_eq_lem_23010, Matrix.one_mulVec]) core_arithmetic_le_lem_5742)⟩)
    hG.2.2.2.2.2.2.2.1 (fun T hT => ((ad T hT.1).1 hT).1) (z0 t₀ ht₀) (hm _ hT₀) (up _ v1)
    (fun ω => (pc ω).tau_2 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 v1.1) (fun ω ⟨L, a1, a2⟩ => (matrix_det_eq_lem_252 ω ⟨L, a1.trans (Nat.le_succ _), a2⟩).2)
    (by positivity) (matrix_linear_le_lem_2338 _ (Nat.le_add_right _ _))
  intro ω hω
  have a1 := h₂ _ _ N' q v₀ s₀ 𝔥 U L _ _ _ (mvpoly_poly_eq_lem_1986.trans x1) (polynomial_rings_exists_lem_690.trans x1) hG (z0 t₀ ht₀) (pc ω).1 (matrix_det_eq_lem_252 ω (wd ω hω)).2
    (by rw [matrix_linear_eq_lem_13958]; exact pu _ (hm _ (D.artin_galois_exists_of_submodule_lem ω _ hT₀))) (fun x hx => by
      rw [← (pc ω).2]
      refine fix g ((fun τ => τ false) '' _) _ x ⟨_, _, hm _ hT₀, rfl⟩ ?_ (F.four false ω) ?_ ?_
      · rintro _ ⟨τ, hτ, rfl⟩
        exact F.mem τ hτ false
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ⟨_, F.artin_galois_exists_of_submodule_lem ω⁻¹ τ hτ, by rw [← map_inv]⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        exact matrix_linear_eq_lem_8956 hx (pu τ hτ).2.2) (by positivity) (matrix_linear_le_lem_2338 _ (Nat.le_add_left _ _))
  have a2 := combinatorics_graph_prop_lem_628 sqrtNormIntegralDef log_sum_prod_exists_lem val_fld_2816 (pp.core_arithmetic_eq_lem_90 sqrtNormIntegralDef log_sum_prod_exists_lem).1 (artin_galois_eq_lem_822 κ ((matrix_linear_eq_lem_2898 g r _ (D.mem hT₀)).2.2.2 κ pp.1)) a1
  rwa [matrix_linear_eq_lem_13958, ← (matrix_linear_eq_lem_5134 sqrtNormIntegralDef log_sum_prod_exists_lem val_fld_1812 (pp.core_arithmetic_eq_lem_90 sqrtNormIntegralDef log_sum_prod_exists_lem).1 pp.1 (D.mem (D.artin_galois_exists_of_submodule_lem ω _ hT₀))).2, inv_mul_cancel, core_arithmetic_eq_lem_248] at a2

end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
