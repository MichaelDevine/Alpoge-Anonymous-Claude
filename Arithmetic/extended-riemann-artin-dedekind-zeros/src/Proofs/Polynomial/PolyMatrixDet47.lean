module

public import Proofs.Polynomial.PolyMatrixFinset15
public import Proofs.Measure.MeasureIntegralPolyLe
public import Proofs.Measure.MeasurePolyMatrix13
public import Proofs.Measure.MeasurableMeasurePolyEq2
public import Proofs.Polynomial.PolyMatrixFinsetLe
public import Proofs.Measure.MeasureIntegrableIntegralEq46

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K}

def auxDef_5093 (c : AuxStruct209 M) (κ : ℝ) (aux_sym_7579 : ℕ) (θ : ℝ) : ℕ → AuxNs4727 M :=
  fun i => c.step (κ * ((i : ℝ) - aux_sym_7579 - θ))

def matrixDistDef (c : AuxStruct209 M) (g : Matrix (Fin 2) (Fin 2) K) (κ : ℝ) (b : ℕ) (z a' : M.F) : ℝ :=
  dist z a' + √(aux_sym_2804 a' ^ 2 + c.auxDef_7978 c / κ ^ 2 - 2 * c.aux_sym_281 g a' / κ) + b

theorem le_of_matrix_det_lem_31 (hM : M.aux_sym_127 = 1) (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b aux_sym_7579 : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * aux_sym_7579) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_28844 : θ < b)
    (htop : ∀ x ≤ -κ * ((aux_sym_7579 : ℝ) - b), c.step x = AuxNs4727.const ⊤)
    (hbot : ∀ x > κ * ((aux_sym_7579 : ℝ) - b), c.step x = AuxNs4727.const ⊥) {z : M.F} (hz : AuxNs2652 z aux_sym_7579) (a' : M.F) :
    matrixDef_188 g aux_sym_7579 b (auxDef_5093 c κ aux_sym_7579 θ) z ≤ matrixDistDef c g κ b z a' ∧
      aux_sym_2804 (z.aux_sym_366 aux_sym_7579) ^ 2 - sumDef_67 aux_sym_7579 b (auxDef_5093 c κ aux_sym_7579 θ) ≤
        2 * (2 * aux_sym_7579 : ℕ) * matrixDistDef c g κ b z a' := by
  set D := matrixDistDef c g κ b z a' with h_step_7547
  set δ := matrixDef_188 g aux_sym_7579 b (auxDef_5093 c κ aux_sym_7579 θ) z with hδ
  set N := sumDef_67 aux_sym_7579 b (auxDef_5093 c κ aux_sym_7579 θ) with hN
  set aux_sym_6930 : ℝ := ((2 * aux_sym_7579 : ℕ) : ℝ) with h_step_33797
  obtain ⟨h_step_49238, aux_sym_3785, hD⟩ := AuxNs359.aux_le_lem_87 hM c hg hκ hb h_step_25814 hθ h_step_28844 htop hbot hz a'
  obtain ⟨h_step_35845, hε2, h_step_48168⟩ := AuxNs359.aux_lem_491 hM c hg hκ hb h_step_25814 hθ h_step_28844 htop hbot
  have hD0 : 0 ≤ D := by
    rw [h_step_7547]; unfold matrixDistDef; positivity
  have h_step_12366 : ∀ q : ℕ, 1 ≤ q →
      dist (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q) (AuxNs359.aux_sym_158 c g hg hκ b aux_sym_7579 θ q) ≤ √(q : ℝ) * (D + h_step_49238 q) := by
    intro q hq
    have := hD q hq
    rw [h_step_7547]; unfold matrixDistDef
    exact this
  constructor
  ·
    have hlim : Filter.Tendsto (fun q : ℕ => D + h_step_49238 q + aux_sym_6930 * δ / q) Filter.atTop (nhds (D + 0 + 0)) :=
      (tendsto_const_nhds.add aux_sym_3785).add (tendsto_const_div_atTop_nhds_zero_nat (aux_sym_6930 * δ))
    rw [add_zero, add_zero] at hlim
    refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨2 * aux_sym_7579 + 1, fun q hq => ?_⟩)
    have aux_sym_1386 : 1 ≤ q := by omega
    have hq' : (0 : ℝ) < q := by exact_mod_cast aux_sym_1386
    have hS : ((q : ℝ) - aux_sym_6930) * δ ≤ √(q : ℝ) * dist (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q) (AuxNs359.aux_sym_158 c g hg hκ b aux_sym_7579 θ q) :=
      AuxNs359.dist_le_of_matrix_det_lem_2 hM c hg hκ hb h_step_25814 hθ h_step_28844 htop hbot hz (by omega)
    have hsq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq'.le
    have h1 : ((q : ℝ) - aux_sym_6930) * δ ≤ q * (D + h_step_49238 q) := by
      calc ((q : ℝ) - aux_sym_6930) * δ ≤ √(q : ℝ) * (√(q : ℝ) * (D + h_step_49238 q)) :=
            hS.trans (mul_le_mul_of_nonneg_left (h_step_12366 q aux_sym_1386) (Real.sqrt_nonneg _))
        _ = q * (D + h_step_49238 q) := by rw [← mul_assoc, hsq]
    rw [show D + h_step_49238 q + aux_sym_6930 * δ / q = ((D + h_step_49238 q) * q + aux_sym_6930 * δ) / q by field_simp, le_div_iff₀ hq']
    nlinarith
  ·
    have aux_sym_1930 : 0 ≤ aux_sym_2804 (z.aux_sym_366 aux_sym_7579) := dist_nonneg
    have hnR : aux_sym_2804 (z.aux_sym_366 aux_sym_7579) ≤ aux_sym_6930 := AuxNs359.aux_le_lem_4125 hM hz
    have aux_sym_6804 : 0 ≤ N := AuxNs359.aux_le_lem_8162 _
    have hlim : Filter.Tendsto (fun q : ℕ => D + √N + (h_step_49238 q + h_step_35845 q)) Filter.atTop (nhds (D + √N + (0 + 0))) :=
      tendsto_const_nhds.add (aux_sym_3785.add hε2)
    rw [add_zero, add_zero] at hlim
    have hn : aux_sym_2804 (z.aux_sym_366 aux_sym_7579) ≤ D + √N := by
      refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun q hq => ?_⟩)
      have hq' : (0 : ℝ) < √(q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
      have h_step_32768 : dist (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q) (auxDef_6773 (0 : M.F) q) = √(q : ℝ) * aux_sym_2804 (z.aux_sym_366 aux_sym_7579) :=
        dist_eq_lem_117 _ _ q
      have h_step_35581 := dist_triangle (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q) (AuxNs359.aux_sym_158 c g hg hκ b aux_sym_7579 θ q) (auxDef_6773 (0 : M.F) q)
      have h2 : √(q : ℝ) * aux_sym_2804 (z.aux_sym_366 aux_sym_7579) ≤ √(q : ℝ) * (D + √N + (h_step_49238 q + h_step_35845 q)) := by
        have := h_step_48168 q hq
        rw [← h_step_32768]
        calc _ ≤ _ := h_step_35581
          _ ≤ √(q : ℝ) * (D + h_step_49238 q) + √(q : ℝ) * (√N + h_step_35845 q) := add_le_add (h_step_12366 q hq) this
          _ = _ := by ring
      exact le_of_mul_le_mul_left h2 hq'
    have hsN : √N ^ 2 = N := Real.sq_sqrt aux_sym_6804
    have hs0 : 0 ≤ √N := Real.sqrt_nonneg N
    rcases le_or_gt (aux_sym_2804 (z.aux_sym_366 aux_sym_7579)) (√N) with hle | hlt
    · have : aux_sym_2804 (z.aux_sym_366 aux_sym_7579) ^ 2 ≤ N := by rw [← hsN]; exact pow_le_pow_left₀ aux_sym_1930 hle 2
      have : 0 ≤ 2 * aux_sym_6930 * D := by positivity
      push_cast at this ⊢
      nlinarith
    · have hsum : aux_sym_2804 (z.aux_sym_366 aux_sym_7579) + √N ≤ 2 * aux_sym_6930 := by linarith
      have hdiff : aux_sym_2804 (z.aux_sym_366 aux_sym_7579) - √N ≤ D := by linarith
      have hfac : aux_sym_2804 (z.aux_sym_366 aux_sym_7579) ^ 2 - N = (aux_sym_2804 (z.aux_sym_366 aux_sym_7579) - √N) * (aux_sym_2804 (z.aux_sym_366 aux_sym_7579) + √N) := by
        linear_combination hsN
      have : (aux_sym_2804 (z.aux_sym_366 aux_sym_7579) - √N) * (aux_sym_2804 (z.aux_sym_366   aux_sym_7579) + √N) ≤ D * (2 * aux_sym_6930) :=
        mul_le_mul hdiff hsum (by linarith) hD0
      have hR : (2 : ℝ) * ((2 * aux_sym_7579 : ℕ) : ℝ) * D = D * (2 *        aux_sym_6930) := by rw [h_step_33797]; ring
      rw [hR, hfac]
      exact this

end aux_sym_10207.aux_sym_4778
