module

public import Proofs.Scheme.MeasurableMeasureScheme

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4545.Spec
open aux_sym_10020 AuxNs355 AuxNs112 MeasurableMeasureNs103
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : AuxNs112 a} {lo : ℝ} (S : Spec X lo) (hlo : 0 < lo)
instance : IsFiniteMeasure S.n := S.fin
include hlo

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] S in
theorem aux_lem_99 : lo ≤ p * lo := le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)
theorem aux_lem_4628 : aux_sym_7570 S.n fun x => x⁻¹ :=
  .aux_lem_216 measurable_inv lo⁻¹ (S.supp.mono fun _ hx =>
    ⟨inv_nonneg.2 (hlo.le.trans hx.1), inv_anti₀ hlo hx.1⟩)

theorem integral_le_lem_43 {δ t : ℝ} (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : aux_sym_7570 S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    aux_sym_2739 X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (aux_sym_1324 X (S.J.I ψ) - aux_sym_1324 (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2 ≤
      (lo ^ 2)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have aux_sym_9449 : 0 < t := hlo.trans_le ht.1
  have hz := S.aux_lem_4628 hlo
  let c : ℝ≥0 := (p * t).toNNReal⁻¹
  have hc : (c : ℝ) = (p * t)⁻¹ := by simp only [c, NNReal.coe_inv, Real.coe_toNNReal _ (mul_pos hp aux_sym_9449).le]
  have hr := (of_measure_lem_7 (n := S.n) (p := p) t).smul c
  have h_step_28515 : (fun x => c * aux_sym_302 p t x) ≤ᵐ[S.n] fun x => x⁻¹ := S.supp.mono fun x hx => by
    have hx0 := hlo.trans_le hx.1
    simp only [aux_sym_302, hc]
    split_ifs with h
    · rw [mul_inv_rev, inv_mul_cancel_right₀ hp.ne']
      exact inv_anti₀ hx0 h
    · rw [mul_one]
      exact inv_anti₀ hx0 (hx.2.trans (mul_le_mul_of_nonneg_left ht.1 hp.le))
  have hle := (S.upper t ht.1).smul c
  rw [AuxNs112.eq_of_nnreal_lem_3, inv_mul_cancel₀ (Real.toNNReal_pos.2 (mul_pos hp aux_sym_9449)).ne', AuxNs112.nnreal_eq_lem] at hle
  obtain ⟨D, hD⟩ := hle.congr (aux_lem_5075 (S.J.of_nnreal_lem_157 c (of_measure_lem_7 t) hr (.of_forall fun _ => rfl))) (aux_lem_25646 X)
  have hC := S.J.aux_lem_30756 hr (hz.aux_sym_60 hr h_step_28515) hz (.of_forall fun x => by ring)
  have h := aux_le_lem_1282 hD hC (S.base hz).symm (S.J.compat hr hψ) (S.base hψ).symm (S.J.compat hz hψ)
  rw [S.J.aux_sym_6129 (hz.aux_sym_60 hr h_step_28515) hψ] at h
  refine (sub_le_iff_le_add'.2 h).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ((hz.aux_sym_60 hr h_step_28515).aux_sym_75 hψ) (hψ.integrable_lem.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [aux_sym_302, ite_eq_left h₅, hc, mul_inv_rev, inv_mul_cancel_right₀ hp.ne', inv_sub_inv hx0.ne' aux_sym_9449.ne',
    inv_mul_eq_div]
  refine div_le_div₀ (by linarith) (by linarith) (by positivity) ?_
  rw [sq]
  exact mul_le_mul h₂.1 ht.1 hlo.le hx0.le

theorem aux_lem_438 : Le (S.J.I fun x => x⁻¹) X := by
  have hz := S.aux_lem_4628 hlo
  refine aux_lem_21104 (S.base hz) (sub_nonpos.1 (le_of_integral_lem (aux_lem_99 hlo) one_pos S.supp
    (fun ψ => aux_sym_2739 X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (aux_sym_1324 X (S.J.I ψ) - aux_sym_1324 (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2)
    (fun φ ψ χ hφ hψ hχ h => ?_) (fun δ _ t ht ψ hψ hs => S.integral_le_lem_43 hlo ht hψ hs) hz))
  have hs := S.J.aux_lem_30756 hφ hψ hχ (.of_forall h)
  have h₁ := aux_le_lem_9825 hs X (S.J.I fun x => x⁻¹)
  have h₂ := aux_eq_lem_4069 hs (S.base hφ) (S.base hψ)
  have h₃ := aux_eq_lem_4069 hs (S.J.compat hφ hz) (S.J.compat hψ hz)
  linarith

omit hlo in
theorem aux_le_lem_305 {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ p * lo) {W} (hX : AuxNs415 X W) (h : AuxNs415 (S.J.I (aux_sym_302 p s)) W) :
    s * aux_sym_1324 X W ≤ aux_sym_1324 (S.J.I (aux_sym_302 p s)) W := by
  have := (S.lower s hs).aux_le_lem_823 (of_nnreal_lem_451 hX _) h
  rwa [eq_of_nnreal_lem_153, Real.coe_toNNReal _ h0] at this

theorem integral_le_lem_50 {δ t : ℝ} (hδ : δ ∈ Ioo 0 (lo / 2)) (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : aux_sym_7570 S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    aux_sym_1324 X (S.J.I ψ) - aux_sym_1324 (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo / 2 * lo)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hz := S.aux_lem_4628 hlo
  have hs0 : lo / 2 < t - δ := by linarith [hδ.2, ht.1]
  have hs1 : 0 < t - δ := by linarith
  have h₁ := S.aux_le_lem_305 hs1.le (by linarith [hδ.1, ht.2]) (S.base hψ).symm (S.J.compat (of_measure_lem_7 _) hψ)
  rw [← le_inv_mul_iff₀ hs1, S.J.aux_sym_6129 (of_measure_lem_7 _) hψ, ← integral_const_mul] at h₁
  have i₁ := ((of_measure_lem_7 (n := S.n) (p := p) (t - δ)).aux_sym_75 hψ).const_mul (t - δ)⁻¹
  refine (sub_le_sub_right h₁ _).trans ?_
  rw [S.J.aux_sym_6129 hz hψ, ← integral_sub i₁ (hz.aux_sym_75 hψ), ← integral_const_mul]
  refine integral_mono_ae (i₁.sub (hz.aux_sym_75 hψ)) (hψ.integrable_lem.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [aux_sym_302, ite_eq_right h₄.not_ge, one_mul, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  rw [inv_sub_inv hs1.ne' hx0.ne', inv_mul_eq_div]
  exact div_le_div₀ hδ.1.le (by linarith) (by positivity) (mul_le_mul hs0.le h₂.1 hlo.le hs1.le)

theorem aux_lem_11743 : Eqv (S.J.I fun x => x⁻¹) X := by
  have hz := S.aux_lem_4628 hlo
  have a₁ : aux_sym_7570 S.n fun _ => 1 := .const zero_le_one
  have h₁ := le_of_integral_lem (aux_lem_99 hlo) (half_pos hlo) S.supp
    (fun ψ => aux_sym_1324 X (S.J.I ψ) - aux_sym_1324 (S.J.I fun x => x⁻¹) (S.J.I ψ)) (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.aux_lem_30756 hφ hψ hχ (.of_forall h)
      have h₂ := aux_eq_lem_4069 hs (S.base hφ) (S.base hψ)
      have h₃ := aux_eq_lem_4069 hs (S.J.compat hφ hz) (S.J.compat hψ hz)
      linarith) (fun δ hδ t ht ψ hψ hs => S.integral_le_lem_50 hlo hδ ht hψ hs) a₁
  obtain ⟨O, hO⟩ := S.aux_lem_438 hlo
  have h_step_54569 : ∀ {ψ}, aux_sym_7570 S.n ψ → AuxNs415 O (S.J.I ψ) := fun hψ => hO.aux_lem_25335 (S.J.compat hz hψ) (S.base hψ).symm
  have h₂ := hO.aux_sym_1324 (S.J.compat hz a₁) (h_step_54569 a₁)
  have h₃ := S.aux_le_lem_305 (half_pos hlo).le ((half_le_self hlo.le).trans (aux_lem_99 hlo)) (aux_lem_23503 hO)
    (h_step_54569 (of_measure_lem_7 _)).symm
  have h₄ : Eqv (S.J.I (aux_sym_302 p (lo / 2))) (S.J.I fun _ => 1) := S.J.aux_decl_23 a₁ (of_measure_lem_7 _) (S.supp.mono fun x hx => by
    rw [aux_sym_302, ite_eq_right ((half_lt_self hlo).trans_le hx.1).not_ge])
  rw [aux_eq_lem_14813 h₄ (aux_lem_25646 O), aux_eq_lem_15095 (S.J.I _) O] at h₃
  have h₅ : aux_sym_1324 X O ≤ 0 := by
    by_contra h
    linarith [mul_pos (half_pos hlo) (not_le.1 h)]
  have h₆ := hO.aux_sym_1324 hO.1 (aux_sym_9629 O)
  have h₇ := nnreal_lem_30 (h_step_54569 hz) (by linarith [hO.1.aux_le_lem_2133])
  exact aux_lem_74 (nnreal_lem_39 (aux_sym_9629 _)) (aux_lem_2535 hO (aux_lem_25646 _) h₇ (aux_lem_25646 _))

end aux_sym_4249.aux_sym_1256.AuxNs4545.Spec
