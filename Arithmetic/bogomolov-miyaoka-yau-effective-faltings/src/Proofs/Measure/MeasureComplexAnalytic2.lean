import Proofs.Measure.MeasureComplexTendstoLe2
import Proofs.Measure.MeasureComplexAnalyticLe
import Proofs.Measure.MeasureComplexAnalytic3

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs5026

variable {T : Finset ℂ} {u : ℂ → ℝ}

private theorem continuous_of_complex_analytic_lem {k : ℕ} {f : Fin k → ℂ → ℂ} {s : ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) s) :
    ContinuousAt (aux_sym_273 f) s :=
  tendsto_finsetSum Finset.univ fun i _ => ((hf i).continuousAt.norm).tendsto.pow 2

private theorem norm_prod_le_of_complex_lem_13 {N : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖complexFinsetCardDef_9 T N z‖ ^ 2 ≤ (∏ t ∈ T, (1 + ‖t‖)) ^ 2 := by
  rw [complexFinsetCardDef_9, norm_div, norm_pow, hz, one_pow, div_one, norm_prod]
  gcongr with t ht
  exact (norm_sub_le _ _).trans (by rw [hz])

private theorem norm_prod_le_of_complex_lem_12 {m : ℕ} {b C : ℝ} (hT : ∀ s ∈ T, 1 < ‖s‖)
    (hloc : ∀ s ∉ T, ∃ (k : ℕ) (f : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (f i) s) ∧ ∀ᶠ z in 𝓝 s, u z = aux_sym_273 f z)
    (hnn : ∀ s ∉ T, 0 ≤ u s) (hC : ∀ s ∉ T, u s ≤ C * (1 + ‖s‖ ^ 2) ^ m) (aux_sym_989 : 0 ≤ b)
    (hb : ∀ s, ‖s‖ = 1 → u s ≤ b) (k : ℕ) {s : ℂ} (hs : 1 ≤ ‖s‖) :
    u s ^ k * ‖complexFinsetCardDef_9 T (m * k) s‖ ^ 2 ≤ b ^ k * (∏ t ∈ T, (1 + ‖t‖)) ^ 2 := by
  have hcont : ∀ z ∉ T, ContinuousAt (fun z => u z ^ k) z := fun z hz => by
    obtain ⟨r, f, hf, he⟩ := hloc z hz
    exact ((continuous_of_complex_analytic_lem hf).congr (he.mono fun _ h => h.symm)).pow k
  have aux_sym_7917 : ∀ z ∉ T, |u z ^ k| ≤ C ^ k * (1 + ‖z‖ ^ 2) ^ (m * k) := fun z hz => by
    rw [abs_of_nonneg (pow_nonneg (hnn z hz) k), pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (hnn z hz) (hC z hz) k
  refine le_of_complex_tendsto_lem (v := fun z => u z ^ k * ‖complexFinsetCardDef_9 T (m * k) z‖ ^ 2) (by positivity)
    (continuous_norm_le_lem hcont aux_sym_7917) (complex_tendsto_lem_12 aux_sym_7917) ?_ ?_ hs
  · intro z hz hpos hmax
    have h_step_36618 : z ∉ T := fun h => by
      simp [complexFinsetCardDef_9, Finset.prod_eq_zero h (sub_self z)] at hpos
    obtain ⟨r, f, hf, he⟩ := hloc z h_step_36618
    have h_step_18726 : z ≠ 0 := fun h => by
      rw [h, norm_zero] at hz
      exact absurd hz (by norm_num)
    exact eventually_nhds_eq_of_complex_lem_14 (k := k) hf (complex_analytic_lem_20 h_step_18726) (he.mono fun y hy => by rw [hy]) hpos hmax
  · intro z hz
    have h_step_36618 : z ∉ T := fun h => (hT z h).ne' hz
    exact mul_le_mul (pow_le_pow_left₀ (hnn z h_step_36618) (hb z hz) k) (norm_prod_le_of_complex_lem_13 hz) (by positivity)
      (by positivity)

end AuxNs5026

open AuxNs5026 in
theorem aux_lem_22348 : complexAnalyticEventuallyDef_5 := by
  intro T u m b C hT hloc hC hb s hs h1
  have hnn : ∀ z ∉ T, 0 ≤ u z := fun z hz => by
    obtain ⟨r, f, -, he⟩ := hloc z hz
    rw [he.self_of_nhds]
    exact aux_sym_6697 _
  have aux_sym_989 : 0 ≤ b := (hnn 1 fun h => by simpa using hT 1 h).trans (hb 1 norm_one)
  have hP : 0 < ‖∏ t ∈ T, (s - t)‖ :=
    norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun t ht => sub_ne_zero.2 fun h => hs (h ▸ ht))
  have hs0 : 0 < ‖s‖ := one_pos.trans_le h1
  refine aux_le_lem_4074 (K := (∏ t ∈ T, (1 + ‖t‖)) ^ 2 * (‖s‖ ^ (T.card + 1)) ^ 2 / ‖∏ t ∈ T, (s - t)‖ ^ 2)
    (by positivity) fun k => ?_
  have h := norm_prod_le_of_complex_lem_12 hT hloc hnn hC aux_sym_989 hb k h1
  rw [complexFinsetCardDef_9, norm_div, norm_pow, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine h.trans_eq ?_
  ring

end aux_sym_5167.aux_sym_7962.AuxNs362
