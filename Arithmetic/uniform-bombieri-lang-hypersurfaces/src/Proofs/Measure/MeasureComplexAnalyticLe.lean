import Proofs.Measure.MeasureMvpolyComplexLe4

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs5026

private theorem norm_sum_le_of_complex_lem_32 {r : ℕ} (f : Fin r → ℂ → ℂ) (z s : ℂ) :
    ‖∑ i, f i z * (starRingEnd ℂ) (f i s)‖ ^ 2 ≤ aux_sym_273 f s * aux_sym_273 f z := by
  rw [mul_comm]
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖f i z‖) fun i => ‖f i s‖)
  gcongr
  simpa using norm_sum_le Finset.univ fun i => f i z * (starRingEnd ℂ) (f i s)

private theorem complex_norm_eq_lem_21 {r : ℕ} (f : Fin r → ℂ → ℂ) (s : ℂ) :
    ‖∑ i, f i s * (starRingEnd ℂ) (f i s)‖ = aux_sym_273 f s := by
  have h : ∑ i, f i s * (starRingEnd ℂ) (f i s) = (aux_sym_273 f s : ℝ) := by
    simp [aux_sym_273, aux_sym_1914, Complex.mul_conj']
  rw [h, Complex.norm_real]
  exact Real.norm_of_nonneg (aux_sym_6697 _)

theorem eventually_nhds_eq_of_complex_lem_14 {r k : ℕ} {f : Fin r → ℂ → ℂ} {g : ℂ → ℂ} {v : ℂ → ℝ} {s : ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) s) (hg : AnalyticAt ℂ g s) (aux_sym_6589 : ∀ᶠ z in 𝓝 s, v z = aux_sym_273 f z ^ k * ‖g z‖ ^ 2)
    (hpos : 0 < v s) (hmax : IsLocalMax v s) : ∀ᶠ z in 𝓝 s, v z = v s := by
  set G : ℂ → ℂ := fun z => (∑ i, f i z * (starRingEnd ℂ) (f i s)) ^ k * g z with hG
  have hs := aux_sym_6589.self_of_nhds
  have hA : 0 < aux_sym_273 f s ^ k := pos_of_mul_pos_left (hs ▸ hpos) (sq_nonneg _)
  have hle : ∀ᶠ z in 𝓝 s, ‖G z‖ ^ 2 ≤ aux_sym_273 f s ^ k * v z := by
    filter_upwards [aux_sym_6589] with z hz
    rw [hz, hG, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm k, pow_mul, ← mul_assoc, ← mul_pow]
    gcongr
    exact norm_sum_le_of_complex_lem_32 f z s
  have heq : ‖G s‖ ^ 2 = aux_sym_273 f s ^ k * v s := by
    rw [hs, hG, norm_mul, norm_pow, complex_norm_eq_lem_21]
    ring
  have h_step_16401 : AnalyticAt ℂ G s :=
    ((Finset.analyticAt_fun_sum _ fun i _ => (hf i).mul analyticAt_const).pow k).mul hg
  have h_step_40784 : IsLocalMax (norm ∘ G) s := by
    filter_upwards [hle, hmax] with z h1 h2
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    exact h1.trans (heq ▸ mul_le_mul_of_nonneg_left h2 hA.le)
  filter_upwards [Complex.norm_eventually_eq_of_isLocalMax
    (h_step_16401.eventually_analyticAt.mono fun z hz => hz.differentiableAt) h_step_40784, hle, hmax] with z h1 h2 h3
  rw [h1, heq] at h2
  exact le_antisymm h3 (le_of_mul_le_mul_left h2 hA)

end AuxNs5026

end aux_sym_5167.aux_sym_7962.AuxNs362
