import Mathlib
import Proofs.CombinatoricsGraph.PMatrixLinearNs1222

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.P

open Filter Topology

noncomputable section

namespace ComplexAnalyticNs142

def coreArithmeticDef_1240 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : CoreArithmeticNs16 := ⟨((g : ℂ → ℂ) : MatrixLinearNs1222), g, hg, rfl⟩

theorem core_arithmetic_eq_lem_16760 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : polynomial_rings_eq_lem_74 (coreArithmeticDef_1240 g hg) =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (combinatorics_graph_exists_lem_274 (coreArithmeticDef_1240 g hg))

theorem core_arithmetic_eq_lem_8304 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : ev (coreArithmeticDef_1240 g hg) = g 0 := rfl

theorem core_arithmetic_exists_lem_1244 (f : CoreArithmeticNs16) : ev f = polynomial_rings_eq_lem_74 f 0 := by
  show Germ.valueRingHom (f : MatrixLinearNs1222) = polynomial_rings_eq_lem_74 f 0
  rw [← combinatorics_graph_exists_lem_274 f]
  rfl

theorem core_arithmetic_exists_of_abs_lem (f : CoreArithmeticNs16) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ polynomial_rings_eq_lem_74 f =ᶠ[𝓝 0] g ∧ g 0 = ev f := by
  obtain ⟨g, hg, h⟩ := combinatorics_graph_eq_lem_4398 f
  exact ⟨g, hg, h, by rw [core_arithmetic_exists_lem_1244]; exact h.eq_of_nhds.symm⟩

theorem core_arithmetic_eventually_lem_118 (f : CoreArithmeticNs16) (h : polynomial_rings_eq_lem_74 f =ᶠ[𝓝 0] 0) : f = 0 := by
  apply Subtype.ext
  rw [← combinatorics_graph_exists_lem_274 f]
  exact Germ.coe_eq.mpr h

theorem core_arithmetic_eventually_lem_100 (f : CoreArithmeticNs16) (hf : f ≠ 0) (g : ℂ → ℂ) (hg : polynomial_rings_eq_lem_74 f =ᶠ[𝓝 0] g) :
    ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0 := by
  intro hz
  apply hf
  apply core_arithmetic_eventually_lem_118
  filter_upwards [hg, hz] with s a b
  rw [Pi.zero_apply, a, b]

theorem tendsto_ne_zero_lem_12 (e : ℕ+) (y : CoreArithmeticNs16) : polynomial_rings_eq_lem_74 (matrix_linear_ne_zero_lem_412 e y) =ᶠ[𝓝 0] fun s => polynomial_rings_eq_lem_74 y (s ^ (e : ℕ)) := by
  apply Germ.coe_eq.mp
  rw [combinatorics_graph_exists_lem_274]
  show combinatoricsGraphDef_324 e (y : MatrixLinearNs1222) = _
  rw [← combinatorics_graph_exists_lem_274 y]
  rfl

theorem tendsto_eq_lem_64 (N : ℕ) (hN : N ≠ 0) : Tendsto (fun s : ℂ => s ^ N) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℂ => s ^ N) (𝓝 0) (𝓝 ((0 : ℂ) ^ N)) := (continuous_pow N).tendsto 0
  rwa [zero_pow hN] at h

theorem core_arithmetic_eq_lem_23764 (w : ℂ → ℂ) (hw : AnalyticAt ℂ w 0) (k : ℕ) (hk : k ≠ 0) :
    AnalyticAt ℂ (fun s => w (s ^ k)) 0 :=
  hw.comp_of_eq (analyticAt_id.pow k) (by simp [hk])

theorem polynomial_rings_ne_zero_lem_2 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0) (k : ℕ) (hk : k ≠ 0) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ w 0 ≠ 0 ∧ ∀ s, w s ^ k = g s := by
  have key : ∀ s, (g 0 ^ ((k : ℂ)⁻¹) * (g s / g 0) ^ ((k : ℂ)⁻¹)) ^ k = g s := by
    intro s
    rw [mul_pow, Complex.cpow_nat_inv_pow _ hk, Complex.cpow_nat_inv_pow _ hk]
    field_simp
  refine ⟨fun s => g 0 ^ ((k : ℂ)⁻¹) * (g s / g 0) ^ ((k : ℂ)⁻¹), ?_, ?_, key⟩
  · apply analyticAt_const.mul
    apply AnalyticAt.cpow (hg.div analyticAt_const h0) analyticAt_const
    show g 0 / g 0 ∈ Complex.slitPlane
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  · intro hz
    apply h0
    rw [← key 0]
    simp only at hz
    rw [hz, zero_pow hk]

theorem core_arithmetic_eventually_lem_64 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) (k : ℕ)
    (hk : k ≠ 0) :
    ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧ ∀ᶠ s in 𝓝 0, y s ^ k = g (s ^ k) := by
  have hT := tendsto_eq_lem_64 k hk
  by_cases hz : ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0
  · refine ⟨fun _ => 0, analyticAt_const, rfl, ?_⟩
    filter_upwards [hT.eventually hz] with s hs
    rw [hs, zero_pow hk]
  · obtain ⟨j, w, hw, hw0, h_step_hyp_46626⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    have hj : j ≠ 0 := by
      rintro rfl
      have h1 := h_step_hyp_46626.self_of_nhds
      rw [h0, sub_zero, pow_zero, one_smul] at h1
      exact hw0 h1.symm
    obtain ⟨r, hr, -, hrk⟩ := polynomial_rings_ne_zero_lem_2 _ (core_arithmetic_eq_lem_23764 w hw k hk)
      (by simpa [zero_pow hk] using hw0) k hk
    refine ⟨fun s => s ^ j * r s, (analyticAt_id.pow j).mul hr, by simp [hj], ?_⟩
    filter_upwards [hT.eventually h_step_hyp_46626] with s hs
    rw [hs, mul_pow, hrk s]
    simp only [sub_zero, smul_eq_mul]
    ring

theorem deriv_eventually_lem_2 (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0)
    (coeff_ne_zero_of_val_lem : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = 0 ∧ deriv H 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, h s = H s ^ n := by
  obtain ⟨n, u, hu, hu0, h_log_height_hyp_38⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr coeff_ne_zero_of_val_lem
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := h_log_height_hyp_38.self_of_nhds
    rw [h0, sub_zero, pow_zero, one_smul] at h1
    exact hu0 h1.symm
  obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, h_eq_hyp_8526⟩ := polynomial_rings_ne_zero_lem_2 u hu hu0 n hn
  refine ⟨n, hn, fun s => s * v s, analyticAt_id.mul core_arithmetic_eq_lem_15176, by simp, ?_, ?_⟩
  · have hd : HasDerivAt (fun s => s * v s) (1 * v 0 + 0 * deriv v 0) 0 :=
      (hasDerivAt_id' (0 : ℂ)).mul core_arithmetic_eq_lem_15176.differentiableAt.hasDerivAt
    rw [hd.deriv]
    simpa using abs_sum_le_lem_246
  · filter_upwards [h_log_height_hyp_38] with s hs
    rw [hs, mul_pow, h_eq_hyp_8526 s]
    simp only [sub_zero, smul_eq_mul]

theorem matrix_eq_lem_16 (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0) (h0 : H 0 = 0) (hd : deriv H 0 ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧ ∀ᶠ s in 𝓝 0, H (G s) = s := by
  have hA := hH.analyticAt_localInverse hd
  have hI : hH.hasStrictDerivAt.localInverse H (deriv H 0) 0 hd (H 0) = 0 :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hR := hH.hasStrictDerivAt.eventually_right_inverse hd
  rw [h0] at hA hI hR
  exact ⟨_, hA, hI, hR⟩

theorem core_arithmetic_eventually_lem_50 (h g : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (hg : AnalyticAt ℂ g 0) (h0 : h 0 = 0)
    (matrixLinearDef_936 : g 0 = 0) (coeff_ne_zero_of_val_lem : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ m : ℕ+, ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
      ∀ᶠ s in 𝓝 0, h (ψ s) = g (s ^ (m : ℕ)) := by
  obtain ⟨n, hn, H, hH, h_ne_zero_hyp_280, h_step_hyp_52890, discrLogAbsDef_4⟩ := deriv_eventually_lem_2 h hh h0 coeff_ne_zero_of_val_lem
  obtain ⟨G, hG, h_ne_zero_hyp_1506, hHG⟩ := matrix_eq_lem_16 H hH h_ne_zero_hyp_280 h_step_hyp_52890
  obtain ⟨y, hy, hy0, h_step_hyp_18182⟩ := core_arithmetic_eventually_lem_64 g hg matrixLinearDef_936 n hn
  have h_tendsto_hyp_40 : AnalyticAt ℂ (fun s => G (y s)) 0 := hG.comp_of_eq hy hy0
  have h_step_hyp_56316 : G (y 0) = 0 := by rw [hy0, h_ne_zero_hyp_1506]
  refine ⟨⟨n, Nat.pos_of_ne_zero hn⟩, fun s => G (y s), h_tendsto_hyp_40, h_step_hyp_56316, ?_⟩
  have hyT : Tendsto y (𝓝 0) (𝓝 0) := by
    have h1 := hy.continuousAt.tendsto
    rwa [hy0] at h1
  have h_step_hyp_14776 : Tendsto (fun s => G (y s)) (𝓝 0) (𝓝 0) := by
    have h1 := h_tendsto_hyp_40.continuousAt.tendsto
    rwa [h_step_hyp_56316] at h1
  filter_upwards [h_step_hyp_14776.eventually discrLogAbsDef_4, hyT.eventually hHG, h_step_hyp_18182] with s h1 h2 h3
  show h (G (y s)) = g (s ^ n)
  rw [h1, h2, h3]

end ComplexAnalyticNs142

theorem core_arithmetic_eq_lem_9808 : IsCombinatoricsGraphExistsPred30 := by
  intro h y coeff_ne_zero_of_val_lem matrix_linear_eq_of_mvpoly_poly_lem_12 h_step_hyp_33614
  obtain ⟨h', hh', hfh, infPlaceFinPlaceDiscrDef⟩ := ComplexAnalyticNs142.core_arithmetic_exists_of_abs_lem h
  obtain ⟨y', hy', hfy, hy0⟩ := ComplexAnalyticNs142.core_arithmetic_exists_of_abs_lem y
  obtain ⟨m, ψ, hψ, h_ne_zero_hyp_1598, hcomp⟩ := ComplexAnalyticNs142.core_arithmetic_eventually_lem_50 h' y' hh' hy' (infPlaceFinPlaceDiscrDef.trans matrix_linear_eq_of_mvpoly_poly_lem_12)
    (hy0.trans h_step_hyp_33614) (ComplexAnalyticNs142.core_arithmetic_eventually_lem_100 h coeff_ne_zero_of_val_lem h' hfh)
  refine ⟨m, ComplexAnalyticNs142.coreArithmeticDef_1240 ψ hψ, (ComplexAnalyticNs142.core_arithmetic_eq_lem_8304 ψ hψ).trans h_ne_zero_hyp_1598, ?_⟩
  have h_step_hyp_33618 := ComplexAnalyticNs142.core_arithmetic_eq_lem_16760 ψ hψ
  have hT : Tendsto (polynomial_rings_eq_lem_74 (ComplexAnalyticNs142.coreArithmeticDef_1240 ψ hψ)) (𝓝 0) (𝓝 0) := by
    have h1 := Tendsto.congr' h_step_hyp_33618.symm hψ.continuousAt.tendsto
    rwa [h_ne_zero_hyp_1598] at h1
  filter_upwards [hT.eventually hfh, h_step_hyp_33618, hcomp, ComplexAnalyticNs142.tendsto_ne_zero_lem_12 m y,
    (ComplexAnalyticNs142.tendsto_eq_lem_64 (m : ℕ) (PNat.ne_zero m)).eventually hfy] with s a b c d e
  rw [a, b, c, d, e]

end

end PolynomialRingsNs360.P
