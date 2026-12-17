import Mathlib
import Proofs.Galois.GaloisIntermediateFieldMatrix
set_option autoImplicit false

namespace aux_sym_2859

open Complex Filter Topology

theorem aux_lem_9121 : aux_sym_5345 := by
  intro ι _ _ E J f g hf hg hfg
  by_contra aux_sym_8036
  obtain ⟨aux_sym_706, hg0⟩ := not_or.mp aux_sym_8036
  obtain ⟨q, hq⟩ : ∃ q, f q ≠ 0 := by simpa using Function.ne_iff.mp aux_sym_706
  obtain ⟨q', hq'⟩ : ∃ q', g q' ≠ 0 := by simpa using Function.ne_iff.mp hg0
  set w := q' - q with hw
  set e : ℂ → ℂ := fun t => exp ((Real.pi * ‖t‖ ^ 2 * aux_sym_1914 E J w / 2 : ℝ) : ℂ) with he
  set F : ℂ → ℂ := fun t => aux_sym_1065 E q f (aux_sym_13 J t w) * e t with hF
  set G : ℂ → ℂ := fun t => aux_sym_1065 E q g (aux_sym_13 J t w) * e t with hG
  have h_step_55963 : Differentiable ℂ F := hf.aux_sym_6188 q w
  have h_step_43943 : Differentiable ℂ G := hg.aux_sym_6188 q w
  have hFG : ∀ t, F t * G t = 0 := by
    intro t
    have h := hfg (aux_sym_13 J t w + q)
    calc F t * G t
        = (f (aux_sym_13 J t w + q) * g (aux_sym_13 J t w + q)) * (aux_sym_2758 (aux_sym_165 E q (aux_sym_13 J t w) / 2) * e t) ^ 2 := by
          simp only [hF, hG, aux_sym_1065]
          ring
      _ = 0 := by rw [h, zero_mul]
  have hF0 : F 0 ≠ 0 := by
    have hcs : aux_sym_13 J 0 w = 0 := by simp [aux_sym_13]
    simp only [hF, he, aux_sym_1065, hcs, zero_add]
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) hq) (exp_ne_zero _)
  have aux_sym_4939 : G 1 ≠ 0 := by
    have hcs : aux_sym_13 J 1 w = w := by simp [aux_sym_13]
    have hq'' : w + q = q' := by simp [hw]
    simp only [hG, he, aux_sym_1065, hcs, hq'']
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) hq') (exp_ne_zero _)
  have h_step_45444 : G =ᶠ[𝓝 0] 0 := by
    filter_upwards [h_step_55963.continuous.continuousAt.eventually_ne hF0] with t ht
    exact (mul_eq_zero.mp (hFG t)).resolve_left ht
  have h_step_6545 : AnalyticOnNhd ℂ G Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr h_step_43943
  exact aux_sym_4939 (h_step_6545.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) h_step_45444 (Set.mem_univ 1))

end aux_sym_2859
