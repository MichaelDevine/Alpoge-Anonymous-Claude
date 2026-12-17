module

public import Proofs.Scheme.MeasurableMeasureScheme2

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
theorem aux_lem_99 : lo ≤ p * lo :=
  le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)

theorem aux_lem_4628 : aux_sym_7570 S.n fun x => x⁻¹ := by
  refine .aux_lem_216 measurable_inv lo⁻¹ ?_
  filter_upwards [S.supp] with x hx
  exact ⟨inv_nonneg.2 (hlo.trans_le hx.1).le, inv_anti₀ hlo hx.1⟩

theorem integral_le_lem_43 {δ t : ℝ} (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : aux_sym_7570 S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    aux_sym_2739 X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (aux_sym_1324 X (S.J.I ψ) - aux_sym_1324 (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2
      ≤ (lo ^ 2)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have aux_sym_9449 := hlo.trans_le ht.1
  set c : ℝ≥0 := (p * t).toNNReal⁻¹
  have hc : (c : ℝ) = (p * t)⁻¹ := by simp [c, (mul_pos hp aux_sym_9449).le]
  have aux_sym_2202 : (p * t)⁻¹ * p = t⁻¹ := by field_simp
  have aux_sym_6180 := (of_measure_lem_7 (n := S.n) (p := p) t).smul c
  have aux_sym_7132 := aux_lem_4628 S hlo
  have aux_sym_905 := aux_sym_7132.aux_sym_60 aux_sym_6180 (by
    filter_upwards [S.supp] with x hx
    have hx0 := hlo.trans_le hx.1
    simp only [hc, aux_sym_302]
    split_ifs with h
    · rw [aux_sym_2202]; exact inv_anti₀ hx0 h
    · rw [mul_one]; exact inv_anti₀ hx0 (hx.2.trans (by nlinarith [ht.1])))
  obtain ⟨D, hD⟩ : Le (S.J.I fun x => c * aux_sym_302 p t x) X := by
    refine ((S.upper t ht.1).smul c).congr
      (aux_lem_5075 (S.J.of_nnreal_lem_157 c (of_measure_lem_7 t) aux_sym_6180 (.of_forall fun _ => rfl))) ?_
    simpa only [AuxNs112.eq_of_nnreal_lem_3, c, AuxNs112.nnreal_eq_lem,
      inv_mul_cancel₀ (by simp [mul_pos hp aux_sym_9449] : (p * t).toNNReal ≠ 0)] using aux_lem_25646 X
  have key := aux_le_lem_1282 hD (S.J.aux_lem_30756 aux_sym_6180 aux_sym_905 aux_sym_7132 (.of_forall fun x => by ring)) (S.base aux_sym_7132).symm
    (S.J.compat aux_sym_6180 hψ) (S.base hψ).symm (S.J.compat aux_sym_7132 hψ)
  rw [S.J.aux_sym_6129 aux_sym_905 hψ] at key
  have hI := integral_mono_ae (aux_sym_905.aux_sym_75 hψ) (hψ.integrable_lem.const_mul ((lo ^ 2)⁻¹ * δ)) (by
    filter_upwards [S.supp, hs, hψ.2] with x hx hxs hx0
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    obtain ⟨h1, h2⟩ := hxs h
    have hx' := hlo.trans_le hx.1
    refine mul_le_mul_of_nonneg_right ?_ hx0
    simp only [hc, aux_sym_302, h2, ↓reduceIte]
    rw [aux_sym_2202, inv_sub_inv hx'.ne' aux_sym_9449.ne', div_le_iff₀ (by positivity)]
    have h4 : 1 ≤ (lo ^ 2)⁻¹ * (x * t) := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith [hx.1, ht.1]
    nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ δ by linarith)])
  rw [integral_const_mul] at hI
  linarith

theorem aux_lem_438 : Le (S.J.I fun x => x⁻¹) X := by
  have aux_sym_7132 := aux_lem_4628 S hlo
  have hF := le_of_integral_lem (aux_lem_99 hlo) one_pos S.supp
    (fun φ => aux_sym_2739 X (S.J.I fun x => x⁻¹) (S.J.I φ) -
      (aux_sym_1324 X (S.J.I φ) - aux_sym_1324 (S.J.I fun x => x⁻¹) (S.J.I φ)) / 2)
    (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.aux_lem_30756 hφ hψ hχ (.of_forall h)
      linarith [aux_le_lem_9825 hs X (S.J.I fun x => x⁻¹), aux_eq_lem_4069 hs (S.base hφ) (S.base hψ),
        aux_eq_lem_4069 hs (S.J.compat hφ aux_sym_7132) (S.J.compat hψ aux_sym_7132)])
    (fun δ _ t ht φ hφ hs => integral_le_lem_43 S hlo ht hφ hs) aux_sym_7132
  beta_reduce at hF
  exact aux_lem_21104 (S.base aux_sym_7132) (by linarith)

omit hlo in
theorem aux_le_lem_305 {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ p * lo) {W} (hX : AuxNs415 X W)
    (h : AuxNs415 (S.J.I (aux_sym_302 p s)) W) :
    s * aux_sym_1324 X W ≤ aux_sym_1324 (S.J.I (aux_sym_302 p s)) W := by
  have := (S.lower s hs).aux_le_lem_823 (of_nnreal_lem_451 hX _) h
  rwa [eq_of_nnreal_lem_153, Real.coe_toNNReal _ h0] at this

theorem integral_le_lem_50 {δ t : ℝ} (hδ : δ ∈ Ioo 0 (lo / 2)) (ht : t ∈ Icc lo (p * lo)) {ψ}
    (hψ : aux_sym_7570 S.n ψ) (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    aux_sym_1324 X (S.J.I ψ) - aux_sym_1324 (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo / 2 * lo)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hs0 : lo / 2 < t - δ := by linarith [ht.1, hδ.2]
  have aux_sym_6180 := of_measure_lem_7 (n := S.n) (p := p) (t - δ)
  have aux_sym_7132 := aux_lem_4628 S hlo
  have h1 := aux_le_lem_305 S (by linarith) (by linarith [ht.2, hδ.1])
    (S.base hψ).symm (S.J.compat aux_sym_6180 hψ)
  have e1 : ∫ x, aux_sym_302 p (t - δ) x * ψ x ∂S.n = ∫ x, ψ x ∂S.n := integral_congr_ae (by
    filter_upwards [hs] with x hx
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    · simp [aux_sym_302, not_le.2 (hx h).1])
  rw [S.J.aux_sym_6129 aux_sym_6180 hψ, e1] at h1
  have h2 := (le_inv_mul_iff₀ (by linarith)).2 h1
  have hI := integral_mono_ae ((hψ.integrable_lem.const_mul (t - δ)⁻¹).sub (aux_sym_7132.aux_sym_75 hψ))
    (hψ.integrable_lem.const_mul ((lo / 2 * lo)⁻¹ * δ)) (by
    filter_upwards [S.supp, hs, hψ.2] with x hx hxs hx0
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    obtain ⟨h3, h4⟩ := hxs h
    have hx' := hlo.trans_le hx.1
    rw [Pi.sub_apply, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ hx0
    rw [inv_sub_inv (by linarith) hx'.ne', div_le_iff₀ (by nlinarith)]
    have h5 : 1 ≤ (lo / 2 * lo)⁻¹ * ((t - δ) * x) := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith [hx.1]
    nlinarith [mul_le_mul_of_nonneg_left h5 hδ.1.le])
  simp only [Pi.sub_apply] at hI
  rw [integral_sub (hψ.integrable_lem.const_mul _) (aux_sym_7132.aux_sym_75 hψ), integral_const_mul,
    integral_const_mul] at hI
  rw [S.J.aux_sym_6129 aux_sym_7132 hψ]
  linarith

theorem aux_lem_11743 : Eqv (S.J.I fun x => x⁻¹) X := by
  have aux_sym_7132 := aux_lem_4628 S hlo
  have h2 : (0 : ℝ) < lo / 2 := by linarith
  have aux_sym_6180 := of_measure_lem_7 (n := S.n) (p := p) (lo / 2)
  obtain ⟨O, hO⟩ := aux_lem_438 S hlo
  have hF := le_of_integral_lem (aux_lem_99 hlo) h2 S.supp
    (fun φ => aux_sym_1324 X (S.J.I φ) - aux_sym_1324 (S.J.I fun x => x⁻¹) (S.J.I φ))
    (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.aux_lem_30756 hφ hψ hχ (.of_forall h)
      linarith [aux_eq_lem_4069 hs (S.base hφ) (S.base hψ),
        aux_eq_lem_4069 hs (S.J.compat hφ aux_sym_7132) (S.J.compat hψ aux_sym_7132)])
    (fun δ hδ t ht φ hφ hs => integral_le_lem_50 S hlo hδ ht hφ hs) aux_sym_6180
  beta_reduce at hF
  have h_step_18094 := S.J.compat aux_sym_7132 aux_sym_6180
  have h_step_27215 := hO.aux_lem_25335 h_step_18094 (S.base aux_sym_6180).symm
  have h_step_7735 := aux_lem_23503 hO
  have h1 := aux_le_lem_305 S h2.le (by linarith [aux_lem_99 (p := p) hlo]) h_step_7735 h_step_27215.symm
  have h4 : aux_sym_1324 X O ≤ 0 := by nlinarith [hO.aux_sym_1324 h_step_18094 h_step_27215, aux_eq_lem_15095 (S.J.I (aux_sym_302 p (lo / 2))) O]
  refine aux_lem_32579 (S.base aux_sym_7132) ?_
  linarith [hO.aux_sym_1324 (S.base aux_sym_7132) h_step_7735.symm, hO.aux_sym_1324 (aux_sym_9629 (S.J.I fun x => x⁻¹)) hO.1.symm,
    hO.aux_sym_1324 hO.1 (aux_sym_9629 O),
    hO.1.aux_le_lem_2133, aux_eq_lem_15095 (S.J.I fun x => x⁻¹) X, aux_eq_lem_15095 O (S.J.I fun x => x⁻¹), aux_eq_lem_15095 O X]

end aux_sym_4249.aux_sym_1256.AuxNs4545.Spec
