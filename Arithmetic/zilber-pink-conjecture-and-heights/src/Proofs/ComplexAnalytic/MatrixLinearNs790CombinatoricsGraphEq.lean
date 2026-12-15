import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs790CombinatoricsGraphNs6
set_option autoImplicit false

namespace MatrixLinearNs790

open Complex Filter Topology

theorem combinatorics_graph_eq_lem_1618 : ArtinGaloisNs1548 := by
  intro ι _ _ E J f g hf hg hfg
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨core_arithmetic_eq_zero_lem_46, hg0⟩ := not_or.mp coeff_ne_zero_of_val_lem
  obtain ⟨q, hq⟩ : ∃ q, f q ≠ 0 := by simpa using Function.ne_iff.mp core_arithmetic_eq_zero_lem_46
  obtain ⟨q', hq'⟩ : ∃ q', g q' ≠ 0 := by simpa using Function.ne_iff.mp hg0
  set w := q' - q with hw
  set e : ℂ → ℂ := fun t => exp ((Real.pi * ‖t‖ ^ 2 * matrixNormSumDef E J w / 2 : ℝ) : ℂ) with he
  set F : ℂ → ℂ := fun t => SchemesCurvesNs116 E q f (core_arithmetic_le_lem J t w) * e t with hF
  set G : ℂ → ℂ := fun t => SchemesCurvesNs116 E q g (core_arithmetic_le_lem J t w) * e t with hG
  have h_diff_hyp_104 : Differentiable ℂ F := hf.artinGaloisDef_934 q w
  have h_eq_hyp_7670 : Differentiable ℂ G := hg.artinGaloisDef_934 q w
  have hFG : ∀ t, F t * G t = 0 := by
    intro t
    have h := hfg (core_arithmetic_le_lem J t w + q)
    calc F t * G t
        = (f (core_arithmetic_le_lem J t w + q) * g (core_arithmetic_le_lem J t w + q)) * (complexAnalyticDef_42 (artinGaloisDef_26 E q (core_arithmetic_le_lem J t w) / 2) * e t) ^ 2 := by
          simp only [hF, hG, SchemesCurvesNs116]
          ring
      _ = 0 := by rw [h, zero_mul]
  have hF0 : F 0 ≠ 0 := by
    have hcs : core_arithmetic_le_lem J 0 w = 0 := by simp [core_arithmetic_le_lem]
    simp only [hF, he, SchemesCurvesNs116, hcs, zero_add]
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) hq) (exp_ne_zero _)
  have val_fld_2938 : G 1 ≠ 0 := by
    have hcs : core_arithmetic_le_lem J 1 w = w := by simp [core_arithmetic_le_lem]
    have hq'' : w + q = q' := by simp [hw]
    simp only [hG, he, SchemesCurvesNs116, hcs, hq'']
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) hq') (exp_ne_zero _)
  have h_step_hyp_51324 : G =ᶠ[𝓝 0] 0 := by
    filter_upwards [h_diff_hyp_104.continuous.continuousAt.eventually_ne hF0] with t ht
    exact (mul_eq_zero.mp (hFG t)).resolve_left ht
  have h_mem_hyp_530 : AnalyticOnNhd ℂ G Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr h_eq_hyp_7670
  exact val_fld_2938 (h_mem_hyp_530.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) h_step_hyp_51324 (Set.mem_univ 1))

end MatrixLinearNs790
