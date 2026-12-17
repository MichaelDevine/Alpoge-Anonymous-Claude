module
public import Proofs.Measure.MeasurePolyPrime4

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem aux_sym_5421 (s : OnePoint K) (θ ε : ℝ≥0) (h_step_54337 : 0 < θ) (h_step_37396 : θ < 1) (hε : 0 < ε) {m o aux_sym_2174 : ℝ}
    {z₀ y : M.F} {ζ : aux_sym_3096 p M}
    (h1 : m / θ - o ≤ AuxNs4528.aux_sym_281 s (θ⁻¹ • z₀) ζ)
    (h2 : (ε / (1 - θ) : ℝ≥0) * aux_sym_2804 y ^ 2 - o ≤ AuxNs4528.aux_sym_281 s ((ε / (1 - θ)) • y) ζ)
    (h3 : aux_sym_6129 z₀ y ≤ m) (h4 : dist (ζ.aux_sym_347 s) y ≤ aux_sym_2174) :
    ε * aux_sym_2804 y ^ 2 - o - aux_sym_2804 z₀ * aux_sym_2174 ≤ AuxNs4528.aux_sym_281 s (z₀ ⊞₂ ε • y) ζ - AuxNs4528.aux_sym_281 s z₀ ζ := by
  have h_step_19380 : (θ : ℝ) < 1 := by exact_mod_cast h_step_37396
  have h_step_43010 : (0 : ℝ) < θ := by exact_mod_cast h_step_54337
  have hsub : ((1 - θ : ℝ≥0) : ℝ) = 1 - θ := NNReal.coe_sub h_step_37396.le
  have aux_sym_8036 : (1 - θ : ℝ≥0) ≠ 0 := by
    intro h
    have := congrArg (fun a : ℝ≥0 => (a : ℝ)) h
    simp only [hsub, NNReal.coe_zero] at this
    linarith
  have ht : (1 - (θ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hA : (1 - (1 - (θ : ℝ))).toNNReal = θ := by
    rw [sub_sub_cancel]; exact Real.toNNReal_coe
  have hB : (1 - (θ : ℝ)).toNNReal = 1 - θ := by
    rw [← hsub]; exact Real.toNNReal_coe
  have h_step_39632 : AuxNs355.aux_sym_3431 (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) = z₀ ⊞₂ ε • y := by
    rw [aux_sym_10020.aux_eq_lem_15348 _ _ ht, hA, hB, smul_smul, smul_smul, mul_inv_cancel₀ h_step_54337.ne',
      mul_div_cancel₀ _ aux_sym_8036, one_smul]
  have hcon := AuxNs4528.aux_lem_17396 (ξ := ζ) (s := s) (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) ht
  simp only [sub_sub_cancel] at hcon
  rw [h_step_39632] at hcon
  have h_step_23817 := AuxNs4528.aux_le_lem_9326 (ξ := ζ) (s := s) (z := z₀)
  have hlip := aux_sym_10020.dist_le_lem_5 z₀ (ζ.aux_sym_347 s) y
  have h_step_42919 : aux_sym_2804 z₀ * dist (ζ.aux_sym_347 s) y ≤ aux_sym_2804 z₀ * aux_sym_2174 :=
    mul_le_mul_of_nonneg_left h4 (aux_sym_10020.aux_sym_6881 z₀)
  have hc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = (ε : ℝ) / (1 - θ) := by
    rw [NNReal.coe_div, hsub]
  rw [hc] at h2
  have e1 : (θ : ℝ) * (m / θ - o) = m - θ * o := by
    field_simp
  have e2 : (1 - (θ : ℝ)) * ((ε : ℝ) / (1 - θ) * aux_sym_2804 y ^ 2 - o) = ε * aux_sym_2804 y ^ 2 - (1 - θ) * o := by
    have : (1 - (θ : ℝ)) ≠ 0 := by linarith
    field_simp
  have aux_sym_5336 := mul_le_mul_of_nonneg_left h1 h_step_43010.le
  have aux_sym_5555 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - θ)
  rw [e1] at aux_sym_5336
  rw [e2] at aux_sym_5555
  linarith

end aux_sym_9833.Field.AuxNs6869
