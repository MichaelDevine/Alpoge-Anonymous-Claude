import Proofs.CoreArithmetic.CoreArithmeticNs2402PolynomialRingsSurj
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.XCoreArithmeticNs2774
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open Matrix X MvPowerSeries
open MatrixLinearNs1452.CoreArithmeticNs1874 (combinatorics_graph_mem_lem_60)
set_option maxHeartbeats 1000000 in
theorem core_arithmetic_eq_lem_25054 (linear_recurrence_eq_lem_320 : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 10)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e => IsInjAbsLePred4 e → CoreArithmeticNs2774 e) (core_arithmetic_eq_lem_15832 : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 3)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) IdealStruct8) (core_arithmetic_eq_lem_10620 : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 5)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) ArtinGaloisNs1148) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticExistsPred36) (mvpoly_poly_tot_deg_exists_lem_44 : IsCoprimeEqPred) (core_arithmetic_eq_lem_3202 : IsIdealExistsPred72) : IsCoprimeExistsPred := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2820.up (
  (linear_recurrence_eq_lem_320.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_15832.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_10620.core_arithmetic_eq_lem_264 (CoreArithmeticNs1752.core_arithmetic_eq_lem_264 core_arithmetic_eq_lem_1400 (core_arithmetic_exists_lem_680 core_arithmetic_eq_lem_3202))))).mono fun {_ _ p _} e ⟨J, core_arithmetic_eq_lem_15832, core_arithmetic_eq_lem_10620, core_arithmetic_eq_lem_1400, _, core_arithmetic_eq_lem_3202⟩ r ok N 𝔞 P sum_le_lem_864 m M c a ha x E₀ o => by
  replace J := J ok
  obtain ⟨pr, w, -⟩ := J.IsMvpolyPolyIdealExistsPred70 r N 𝔞
  obtain ⟨x₀, k₀, e0, O, F₀⟩ := J.core_arithmetic_exists_of_coprime_lem_6 sum_le_lem_864 w m c ha o
  obtain rfl := core_arithmetic_eq_lem_12256 e0
  obtain ⟨⟨f, k⟩, ⟨F, rfl, rfl⟩, -⟩ := J.monoAbsDef ha (r := r) pr.wn.1 F₀
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, G₁, ⟨φ₀, l₀, b⟩, q⟩ := matrix_linear_iff_lem_1092.1 F
  obtain ⟨_, _, _, -, -, -, -, -, n, n'⟩ := 𝔞.ok
  have a0 := polynomial_rings_prop_lem_392 linear_recurrence_eq_lem_486 constantCoeff
  have matrixLinearDef_936 : k.map constantCoeff ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ := core_arithmetic_eq_lem_10620 _ a0.1 (by
    obtain ⟨k₁, -, -, log_height_discr_finrank_exists_lem, c₃, z, t, -⟩ := sum_le_lem_864
    obtain ⟨E₁, o₁, e₁⟩ := matrix_linear_exists_lem_968 J.core_arithmetic_eq_lem_106 t m
    obtain ⟨E₂, o₂, e₂⟩ := O
    obtain ⟨g, coreArithmeticDef_2634, rfl⟩ := e.val_fld_2590.sum_eq_lem_2258 _ _ a ha c₃ t.1 _ _ _ _ _ _ o₂ o₁
    refine J.core_arithmetic_mem_lem_816 (e.w.V.subtype.comp e.ι) (combinatorics_graph_mem_lem_60 e.K.subtype IsCoreArithmeticEqPred2 (fun _ _ => trivial) w.1) ?_
    exact (nat_deg_eq_lem _ _ _).symm.trans (matrix_linear_eq_of_ideal_lem o₂ (e₂.symm.trans (e₁.trans (Matrix.mul_assoc _ _ _).symm))) ▸
      mul_mem (combinatorics_graph_mem_lem_60 e.K.subtype IsCoreArithmeticEqPred2 (fun _ _ => trivial) log_height_discr_finrank_exists_lem) coreArithmeticDef_2634)
  have g1 : k ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ := by
    rw [← nonsing_inv_mul_cancel_right _ k (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 a0 C))]
    refine mul_mem (core_arithmetic_eq_lem_15832 _ C _ (linear_recurrence_eq_lem_954 linear_recurrence_eq_lem_486 (linear_recurrence_eq_lem_872 (polynomial_rings_prop_lem_392 a0 C))) fun i j u => ?_) (combinatorics_graph_mem_lem_60 (A' := ⊤) (C : e.W →+* MatrixLinearNs1250 1 e.W) (J.absDef_436 (.id _)) (fun _ _ => trivial) matrixLinearDef_936)
    have : (k * ((k.map constantCoeff).map C)⁻¹ - 1).map constantCoeff = 0 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, ← sum_iff_lem_76 (det_eq_of_matrix_lem_126 a0), Matrix.map_one _ (map_zero _) (map_one _), sub_eq_zero]
      exact mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a0)
    exact not_isUnit_zero ((congrArg IsUnit (congrFun₂ this i j)).mp (u.map constantCoeff))
  have := (J.coeff_nat_deg_sum_iff_lem.2 p e.toLoc).2.2.2.2.2.1
  have IsCoreArithmeticLePred324 : MatrixLinearNs1196 e a r.φ _ _ := ⟨φ₀, l₀, matrix_linear_eq_lem_7702 b r.ι r.tensorPower.2.1⟩
  obtain ⟨a', ha', κ, h_eq_hyp_7416, x', g, G₂, tensorLiouvilleDef_126, complex_analytic_eq_lem_432, s, ⟨φ₁, l₁, b'⟩, q'⟩ := ok.PolynomialRingsStruct354 _ (c.pow_left 2) a ha _ _ _ (core_arithmetic_dvd_lem_44 r) _ r.ρ N _ _ (𝔞.G'.map r.ι)
    ((𝔞.Γ * k).map r.ι) r.res.1 r.res.2.1 (J.card_abs_prod_le_lem ha o (J.matrix_eq_lem_36 r.core_arithmetic_dvd_lem_44.1) witt_subspace_eq_lem_886) (fun v => (r.res.2.2.2 _).2 ⟨f v, by simp⟩) IsCoreArithmeticLePred324
    (core_arithmetic_prop_of_det_abs_lem (polynomial_rings_le_lem_1686 _) r.core_arithmetic_dvd_lem_44.1 (wittSubspaceDef_846 q r.ι r.tensorPower.2.1) (J.ideal_eq_lem_368 ha r.core_arithmetic_dvd_lem_44.1 r.core_arithmetic_dvd_lem_44.2.1 IsCoreArithmeticLePred324) (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 linear_recurrence_eq_lem_486 _)) (IsCoreArithmeticEqPred1214 linear_recurrence_eq_lem_500 _)
      (by rw [polynomial_rings_eq_lem_3870]; exact matrixLinearDef_1018 n)) (prime_eventually_lem_4 pr.wn.2 _) (by rw [polynomial_rings_eq_lem_3870]; exact matrixLinearDef_1018 n')
    (core_arithmetic_mem_lem_738 (core_arithmetic_eq_lem_17118 (J.core_arithmetic_eq_lem_6600 core_arithmetic_eq_lem_15832 (J.core_arithmetic_mem_lem_1290 core_arithmetic_eq_lem_1400 sum_le_lem_864)).1 (core_arithmetic_eq_lem_2114 (J.absDef_436 C) g1)) _) (wittSubspaceDef_846 (matrix_det_eq_zero_lem_2 q pr.polynomialRingsDef_124) r.ι r.tensorPower.2.1)
  rw [← abelianHeightsDef_598, ← core_arithmetic_eq_lem_22916 r.tensorPower.2.1, ideal_matrix_ne_zero_lem_2 q] at s
  rw [← matrix_abs_eq_lem_36 r.tensorPower.2.1] at q'
  obtain ⟨al, h_step_hyp_47316⟩ := ok.alg _ (c.pow_left 2) a ha _ _ _ (core_arithmetic_dvd_lem_44 r) N a' ha' κ _ _ _ (polynomial_rings_eq_lem_5472 r.core_arithmetic_dvd_lem_44.1 s)
  have := ArtinGaloisNs2232.matrix_linear_prop_of_mvpoly_poly_lem_2 r
  have le : (r.ι.comp f).range ⊔ (r.ι.comp C).range ≤ r.ι.range := sup_le (fun _ ⟨_, e⟩ => ⟨_, e⟩) fun _ ⟨_, e⟩ => ⟨_, e⟩
  have up : ∀ v, IsAlgebraic ↥((r.ι.comp f).range ⊔ (r.ι.comp C).range) v → IsAlgebraic r.ι.range v := fun v h =>
    h.ringHom_of_comp_eq (Subring.inclusion le) (RingHom.id r.O)
      (Subring.inclusion_injective _) rfl
  obtain ⟨Γ', hΓ⟩ := (schemes_curves_eq_lem_1120 ((J.tac_step_4 J.pS).core_arithmetic_eq_lem_3572 pr).up (core_arithmetic_eq_lem_7518 linear_recurrence_eq_lem_486)).2.1
  obtain ⟨f', k', F', t⟩ := core_arithmetic_eq_lem_3202 r _ _ _ x' G₂ _ g (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha' l₁) (mvpoly_poly_tot_deg_exists_lem_44 p _ _ a'.t ⟨a'.matrix_linear_eq_zero_of_norm_lem_2, a'.tendsto_eq_lem_400⟩ a'.measurableDef_2) tensorLiouvilleDef_126 (fun i => up _ (al i))
    (fun i j => IsAlgebraic.of_smul (y := (p : r.ι.range) ^ (2 * (2 * N + 0))) (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ fun z =>
      r.core_arithmetic_dvd_lem_44.1.1.ne_zero (congrArg Subtype.val z))) (by
      have e1 : (g * (abelianHeightsDef_598 r.φ₁ 𝔞.G 𝔞.Γ N * k).map r.ι * Γ'.map r.ι) i j = (p : r.O) ^ (2 * (2 * N + 0)) * g i j := by
        rw [mul_assoc, ← Matrix.map_mul, hΓ]
        simp [mul_apply, one_apply, apply_ite r.ι, mul_comm]
      exact (congrArg (IsAlgebraic r.ι.range) e1).mp (sum_mem fun l _ => mul_mem (up _ (h_step_hyp_47316 i l)) (isAlgebraic_algebraMap (⟨_, Γ' l j, rfl⟩ : r.ι.range)) :
        ∑ l, _ * r.ι (Γ' l j) ∈ Subalgebra.algebraicClosure r.ι.range r.O))) complex_analytic_eq_lem_432
    (prime_eventually_lem_4 pr.wn.2 _) b' q'
  have abs_exists_lem_148 : IsCoreArithmeticEqPred2976 a a' r N κ f f' (k'⁻¹ * abelianHeightsDef_598 r.φ₁ 𝔞.G 𝔞.Γ N * k) := ⟨x', _, ideal_le_lem_14 t, by
    rwa [mul_assoc, ← Matrix.map_mul, mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 F'.1)]⟩
  obtain ⟨d, i, I, π, R⟩ := J.matrix_linear_exists_lem_470 r N 𝔞
  obtain ⟨z, Y, witt_subspace_eq_lem_2366, -, -, tr⟩ := R.ArtinGaloisNs2444 _ (c.pow_left 2) a ha a' ha' κ f f' k k' _ _ abs_exists_lem_148 F ⟨φ₁, l₁, F'⟩
  obtain ⟨t₀, ev, core_arithmetic_eq_lem_15176⟩ := R.ex
  obtain ⟨α, y, -, -, _, E', -, o', -⟩ := tr t₀ ev core_arithmetic_eq_lem_15176
  obtain ⟨y', E'', h_step_hyp_44458⟩ := a'.ex _ (e.ι.comp (constantCoeff.comp f')) _ _ o' fun v h =>
    (DFunLike.congr_fun (R.ev t₀ ev core_arithmetic_eq_lem_15176).2.1 _).symm.trans (congrArg ev ((congrArg i (J.convexMeasureDef_278 ha' h).symm).trans (J.IsAbelianHeightsLePred24 ha' R.pd witt_subspace_eq_lem_2366 h)))
  exact ⟨a', _, ⟨y', κ * P.a, _⟩, ha, ha', m, K.matrix_mem_lem_130 h_eq_hyp_7416 m, f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨⟨φ₁, l₁, F'⟩, E'', h_step_hyp_44458, rfl⟩, by
    rwa [mul_assoc, K.core_arithmetic_mem_lem_406 J.core_arithmetic_eq_lem_106 m.1, mul_one]⟩)
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
