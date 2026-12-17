module

public import Proofs.Measure.MeasureIntegralPoly3
import Proofs.Measure.MeasureIntegrableIntegralLe25

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

private theorem tendsto_nhds_lem_252 (ξ η : AuxNs4528 Λ M) :
    Tendsto (fun s => aux_sym_6129 (ξ.aux_sym_347 s) (η.aux_sym_347 s)) cofinite (𝓝 (aux_sym_6129 ξ η)) :=
  aux_sym_6440.tendsto_nhds_lem_89 (L' := M.Sub Unit) (l := cofinite) aux_sym_8690.ev aux_sym_8690.aux_sym_4922 aux_sym_8690.aux_eq_lem_975
    (fun x y => aux_sym_8690.tendsto_nhds_lem_5 x y) ξ η

namespace AuxStruct209
variable (c c' : AuxStruct209 M) (f : ℕ)
theorem aux_eq_lem_3806 (s : OnePoint K) : (c.auxDef_782 Λ f).aux_sym_347 s = c.aux_sym_347 (aux_sym_283 (Λ.aux_sym_196 f s)) := rfl
theorem aux_eq_lem_862 : aux_sym_6129 (c.auxDef_782 Λ f) (c'.auxDef_782 Λ f) = c.auxDef_7978 c' :=
  tendsto_nhds_unique (tendsto_nhds_lem_252 _ _)
    ((c.tendsto_nhds_lem_288 c').comp (Function.LeftInverse.injective (Λ.aux_eq_lem_7907 f)).tendsto_cofinite)
theorem aux_eq_lem_4000 (s : OnePoint K) (z : M.F) :
    AuxNs4528.aux_sym_281 s z (c.auxDef_782 Λ f) = c.aux_sym_281 (aux_sym_439 (Λ.aux_sym_196 f s)) (Λ.Q f • z) / Λ.Q f := by
  have const : ∀ S, (AuxNs4727.const S).auxDef_6051 Λ f s z = aux_sym_8690.aux_sym_281 s z (aux_sym_8690.aux_sym_2745 Λ S) := fun S => by
    rw [← aux_sym_8690.aux_eq_lem_3269 s z f _ (AuxNs4727.aux_eq_zero_lem_212 S).1, AuxNs6356.aux_eq_lem_15147 rfl]
  have top : aux_sym_8690.aux_sym_281 s z (⊤ : aux_sym_8690 Λ M) = z.aux_sym_181 := by rw [← aux_sym_8690.aux_eq_lem_1504, aux_sym_8690.aux_eq_lem_1582, aux_sym_6440.aux_eq_lem_4633]
  have step : ∀ a, aux_sym_8690.aux_sym_281 s z ((c.auxDef_782 Λ f).step a) = (c.step a).auxDef_6051 Λ f s z := fun a =>
    aux_sym_8690.aux_eq_lem_3269 s z f _ (c.deg a)
  have int := AuxNs6356.integrable_lem_91 c (·.auxDef_6051 Λ f s z) (by rw [const, aux_sym_8690.aux_eq_lem_1582, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076])
  rw [const, aux_sym_8690.aux_eq_lem_1504] at int
  rw [AuxNs4528.aux_sym_281, aux_sym_6440.integral_le_of_integrable_lem_4 (by simpa only [step] using int), AuxStruct209.aux_sym_281, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  have hQ : (Λ.Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (Λ.aux_lt_lem_1298 f).ne'
  simp only [step, top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false, aux_sym_6440.aux_sym_1080, sub_div, ite_div, zero_div,
    mul_div_cancel_left₀ _ hQ, AuxNs4727.auxDef_6051]
theorem aux_le_lem_6552 : (c.auxDef_782 Λ f).AuxNs1207 ∧ (c.auxDef_782 Λ f).aux_sym_92 ≤ c.aux_sym_92 / Λ.Q f := by
  have le : (c.auxDef_782 Λ f).aux_sym_235 ≤ ENNReal.ofReal (c.aux_sym_92 / Λ.Q f) := by
    rw [AuxStruct209.aux_sym_92, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((AuxNs6356.integrable_lem_10 c).div_const _)
      (.of_forall fun a => div_nonneg (c.step a).aux_le_lem_6648 (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => aux_sym_8690.ennreal_le_lem_5 f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le,
    ENNReal.toReal_le_of_le_ofReal (div_nonneg c.aux_le_lem_6648 (Λ.Q f).coe_nonneg) le⟩
end AuxStruct209
namespace AuxNs4528
variable (ξ η : AuxNs4528 Λ M) (s : OnePoint K) (z z' : M.F)
theorem aux_lem_32638 {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : AuxStruct209 M, dist ξ (c.auxDef_782 Λ f) ≤ ε ∧ dist η (c'.auxDef_782 Λ f) ≤ ε := by
  obtain ⟨f, hf, ⟨c, hc⟩, c', hc'⟩ := ((eventually_ge_atTop f₀).and
    ((AuxNs6356.eventually_filter_le_lem_68 ξ hε).and (AuxNs6356.eventually_filter_le_lem_68 η hε))).exists
  exact ⟨f, hf, c, c', hc, hc'⟩
theorem dist_le_lem_9 (h : ξ.AuxNs1207) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : AuxStruct209 M, dist ξ (c.auxDef_782 Λ f) ≤ ε ∧ c.aux_sym_92 / Λ.Q f ≤ ξ.aux_sym_92 + ε :=
  ((eventually_ge_atTop f₀).and (AuxNs6356.eventually_filter_le_lem_123 h hε)).exists
theorem filter_le_of_tendsto_nhds_lem_2 (x : ℕ → AuxNs4528 Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.aux_sym_235 ≤ liminf (fun n => (x n).aux_sym_235) atTop :=
  le_of_forall_lt_imp_le_of_dense fun c hc => le_liminf_of_le (by isBoundedDefault)
    ((h.eventually (AuxNs6356.ennreal_nnreal_lem ξ c hc)).mono fun _ => le_of_lt)
theorem aux_lem_27678 : (ξ.aux_sym_347 s).aux_decl_3 = ξ.aux_decl_3 := aux_sym_6440.aux_eq_lem_5424 ..
theorem aux_eq_lem_8989 : aux_sym_2804 (ξ.aux_sym_347 s) = aux_sym_2804 ξ := (aux_sym_6440.aux_le_lem_396 _ _ _ ξ ξ).2
theorem aux_eq_lem_6979 (a : ℝ≥0) : (a • ξ).aux_sym_347 s = a • ξ.aux_sym_347 s := aux_sym_6440.eq_of_nnreal_lem_495 ..
theorem aux_le_lem_412 : aux_sym_6129 ξ η ≤ aux_sym_6129 (ξ.aux_sym_347 s) (η.aux_sym_347 s) := (aux_sym_6440.aux_le_lem_396 _ _ _ ξ η).1
theorem dist_le_lem_139 : dist (ξ.aux_sym_347 s) (η.aux_sym_347 s) ≤ dist ξ η :=
  ((aux_sym_6440.aux_lem_22837 (aux_sym_8690.ev s) (aux_sym_8690.aux_sym_4922 s) (aux_sym_8690.aux_eq_lem_975 s)).dist_le_mul ξ η).trans_eq (by simp)
theorem tendsto_nhds_lem_252 : Tendsto (fun s => aux_sym_6129 (ξ.aux_sym_347 s) (η.aux_sym_347 s)) cofinite (𝓝 (aux_sym_6129 ξ η)) :=
  aux_sym_10033.tendsto_nhds_lem_252 ξ η
theorem aux_eq_lem_11007 (h : aux_sym_6129 (ξ.aux_sym_347 s) (η.aux_sym_347 s) ≤ aux_sym_6129 ξ η) : aux_sym_347 (ξ ⊞₂ η) s = ξ.aux_sym_347 s ⊞₂ η.aux_sym_347 s :=
  aux_sym_6440.aux_eq_lem_12610 _ _ _ ξ η (h.antisymm (aux_le_lem_412 ξ η s))
theorem aux_eq_lem_763 (h : ∀ s, ξ.aux_sym_347 s = η.aux_sym_347 s) : ξ = η :=
  aux_sym_6440.ext (funext fun a => aux_sym_8690.ext fun s => congrArg (·.step a) (h s))
theorem aux_eq_lem_12057 : (aux_sym_2745 Λ z).aux_sym_347 s = z := rfl
theorem aux_eq_lem_8995 : aux_sym_6129 (aux_sym_2745 Λ z) (aux_sym_2745 Λ z') = aux_sym_6129 z z' := aux_sym_6440.aux_eq_lem_433 _ _ _ aux_sym_8690.aux_eq_lem_15572 z z'
theorem eq_of_nnreal_lem_331 (a : ℝ≥0) : aux_sym_2745 Λ (a • z) = a • aux_sym_2745 Λ z := aux_sym_6440.eq_of_nnreal_lem_495 ..
theorem aux_eq_zero_lem_167 : (aux_sym_2745 Λ z).aux_sym_235 = 0 := (lintegral_congr fun a => aux_sym_8690.aux_sym_6204 (z.step a)).trans lintegral_zero
end AuxNs4528
end aux_sym_10033
end aux_sym_4249
