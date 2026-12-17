module

public import Proofs.Polynomial.PolyMatrixDet54
import Proofs.Measure.MeasurePolyMatrixEq20
import Proofs.Measure.MeasureIntegrableIntegralLe55
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasurableMeasureIntegrableLe66
import Proofs.Measure.MeasurableMeasureIntegral71
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs359

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020
open scoped NNReal

theorem of_nnreal_lem_435 (t : ℝ≥0) (s : ℝ) : aux_sym_6440.AuxNs1460 fun a : ℝ => (t : ℝ) * a + s := by
  refine ⟨fun x y hxy => ?_, ⟨t + |s|, fun a => ?_⟩⟩
  · have : (t : ℝ) * x ≤ t * y := mul_le_mul_of_nonneg_left hxy t.2
    linarith
  · have h1 : |(t : ℝ) * a + s| ≤ t * |a| + |s| := by
      calc |(t : ℝ) * a + s| ≤ |(t : ℝ) * a| + |s| := abs_add_le _ _
        _ = t * |a| + |s| := by rw [abs_mul, NNReal.abs_eq]
    nlinarith [abs_nonneg a, abs_nonneg s, t.2, mul_nonneg (abs_nonneg s) (abs_nonneg a)]

theorem of_nnreal_lem_211 (t : ℝ≥0) : aux_sym_6440.AuxNs1460 fun a : ℝ => (t : ℝ) * a := by
  simpa using of_nnreal_lem_435 t 0

theorem eq_of_nnreal_lem_534 {L : Type*} [aux_sym_7861 L] (t : ℝ≥0) (s : ℝ) (x : aux_sym_6440 L) :
    aux_sym_6440.comp (fun a => (t : ℝ) * a + s) (of_nnreal_lem_435 t s) x = (t • x).aux_sym_366 s := by
  rw [aux_sym_6440.eq_of_nnreal_lem_81 t (of_nnreal_lem_211 t) x]
  apply aux_sym_6440.ext
  funext a
  rw [aux_sym_6440.aux_sym_9987, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_9987]
  refine iSup_congr fun y => ?_
  have e : (a ≤ (t : ℝ) * y + s) ↔ (a - s ≤ (t : ℝ) * y) := by
    constructor <;> intro h <;> linarith
  simp only [Set.mem_setOf_eq, e]

theorem dist_le_lem_116 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (W O V : X) :
    dist W (O ⊞₂ V) ^ 2 ≤ dist W O ^ 2 + aux_sym_2804 V ^ 2 - 2 * (aux_sym_6129 W V - aux_sym_6129 O V) := by
  have h1 := aux_sym_10020.aux_lem_27896 W O V
  have h2 := aux_sym_10020.aux_eq_lem_15214 O V
  have e1 : aux_sym_6129 W (O ⊞₂ V) = (aux_sym_2804 W ^ 2 + aux_sym_2804 (O ⊞₂ V) ^ 2 - dist W (O ⊞₂ V) ^ 2) / 2 := rfl
  have e2 : aux_sym_6129 W O = (aux_sym_2804 W ^ 2 + aux_sym_2804 O ^ 2 - dist W O ^ 2) / 2 := rfl
  linarith

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K}

theorem dist_le_of_matrix_det_lem_4 (hM : M.aux_sym_127 = 1) (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b aux_sym_7579 : ℕ} (hb : 1 ≤ b) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_28844 : θ < b) (t : ℝ≥0)
    (ht : (t : ℝ) = κ⁻¹) (q : ℕ) :
    dist ((t • c.aux_sym_3864 g hg q).aux_sym_366 (aux_sym_7579 : ℝ)) (aux_sym_6817 c g hg hκ b aux_sym_7579 θ q) ≤ b * √(q : ℝ) := by
  rw [← eq_of_nnreal_lem_534 t (aux_sym_7579 : ℝ) (c.aux_sym_3864 g hg q)]
  unfold aux_sym_6817
  have hd := aux_sym_6440.integral_dist_eq_lem_7 (fun a => (t : ℝ) * a + aux_sym_7579) (auxDef_10973 κ b aux_sym_7579 θ) (of_nnreal_lem_435 t aux_sym_7579)
    (aux_lem_11778 hκ b aux_sym_7579 θ) (c.aux_sym_3864 g hg q)
  have h_step_41952 : (0 : ℝ) < b := by exact_mod_cast hb
  have key := aux_sym_6440.AuxNs6457.le_of_measurable_measure_lem (μ := (c.aux_sym_3864 g hg q).aux_decl_3)
    (f := fun a => (t : ℝ) * a + aux_sym_7579 - auxDef_10973 κ b aux_sym_7579 θ a) h_step_41952.le hd
    (MeasureTheory.ae_of_all _ fun a => ?_)
  · rw [aux_sym_6440.aux_eq_lem_8542, aux_sym_3844.aux_eq_lem_7075, Fintype.card_fin, hM, mul_one] at key
    exact key
  · simp only [auxDef_10973]
    set y : ℝ := a / κ + aux_sym_7579 + θ with hy
    have h1 := Int.floor_le (y / b)
    have h2 := Int.lt_floor_add_one (y / b)
    have e : (b : ℝ) * (y / b) = y := by field_simp
    have h_step_48525 : (b : ℝ) * ⌊y / b⌋ ≤ y := by
      have := mul_le_mul_of_nonneg_left h1 h_step_41952.le
      linarith
    have h2' : y - b < (b : ℝ) * ⌊y / b⌋ := by
      have := mul_lt_mul_of_pos_left h2 h_step_41952
      rw [mul_add, e, mul_one] at this
      linarith
    have aux_sym_10896 : (t : ℝ) * a = a / κ := by rw [ht]; ring
    rw [aux_sym_10896, abs_le]
    constructor <;> linarith

theorem aux_le_lem_87 (hM : M.aux_sym_127 = 1) (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b aux_sym_7579 : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * aux_sym_7579) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_28844 : θ < b)
    (htop : ∀ x ≤ -κ * ((aux_sym_7579 : ℝ) - b), c.step x = AuxNs4727.const ⊤)
    (hbot : ∀ x > κ * ((aux_sym_7579 : ℝ) - b), c.step x = AuxNs4727.const ⊥) {z : M.F} (hz : AuxNs2652 z aux_sym_7579) (a' : M.F) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q) (aux_sym_158 c g hg hκ b aux_sym_7579 θ q) ≤
        √(q : ℝ) * (dist z a' + √(aux_sym_2804 a' ^ 2 + c.auxDef_7978 c / κ ^ 2 - 2 * c.aux_sym_281 g a' / κ) + b + ε q) := by
  set t : ℝ≥0 := ⟨κ⁻¹, (inv_pos.2 hκ).le⟩ with ht
  have aux_sym_6778 : (t : ℝ) = κ⁻¹ := rfl
  set T : ℝ := aux_sym_2804 a' ^ 2 + c.auxDef_7978 c / κ ^ 2 - 2 * c.aux_sym_281 g a' / κ with hT
  set F : ℕ → ℝ := fun q => aux_sym_2804 a' ^ 2 + (t : ℝ) ^ 2 * c.auxDef_7978 c -
    2 * (t : ℝ) * ((aux_sym_6129 (auxDef_6773 a' q) (c.aux_sym_3864 g hg q) - aux_sym_6129 (auxDef_6773 (0 : M.F) q) (c.aux_sym_3864 g hg q)) / q) with hF
  have h_step_33908 : Filter.Tendsto F Filter.atTop (nhds T) := by
    have e1 : T = (aux_sym_2804 a' ^ 2 + (t : ℝ) ^ 2 * c.auxDef_7978 c) - 2 * (t : ℝ) * c.aux_sym_281 g a' := by
      rw [hT, aux_sym_6778]; ring
    rw [e1]
    refine (((AuxStruct209.tendsto_nhds_lem_195 hg c a').const_mul (2 * (t : ℝ))).const_sub _).congr (fun q => ?_)
    simp only [hF]
  refine ⟨fun q => √(F q) - √T, ?_, fun q hq => ?_⟩
  · have h2 := ((Real.continuous_sqrt.tendsto T).comp h_step_33908).sub_const (√T)
    rw [sub_self] at h2
    exact h2
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : aux_sym_2804 a' = dist a' 0 := rfl
  have d1 : dist (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q) (auxDef_6773 (a'.aux_sym_366 aux_sym_7579) q) = √(q : ℝ) * dist z a' := by
    rw [dist_eq_lem_117, aux_sym_6440.dist_eq_lem_94]
  have d2 : dist (auxDef_6773 (a'.aux_sym_366 aux_sym_7579) q) (auxDef_6773 (0 : M.F) q ⊞₂ (t • c.aux_sym_3864 g hg q).aux_sym_366 (aux_sym_7579 : ℝ)) ≤
      √(q : ℝ) * √(F q) := by
    rw [aux_sym_4249.aux_sym_10033.aux_eq_lem_12097, aux_sym_10020.aux_sym_7494 (auxDef_6773 (0 : M.F) q), aux_sym_6440.aux_eq_lem_14433, aux_sym_6440.dist_eq_lem_94,
      aux_sym_10020.aux_sym_7494]
    have hsq := dist_le_lem_116 (auxDef_6773 a' q) (auxDef_6773 (0 : M.F) q) (t • c.aux_sym_3864 g hg q)
    rw [dist_eq_lem_10 a' 0 q, aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.eq_of_nnreal_lem_359, aux_sym_10020.eq_of_nnreal_lem_359, mul_pow,
      AuxStruct209.aux_eq_lem_5304 hg c q] at hsq
    have h_step_37999 : (q : ℝ) * F q = q * dist a' 0 ^ 2 + (t : ℝ) ^ 2 * (q * c.auxDef_7978 c) -
        2 * ((t : ℝ) * aux_sym_6129 (auxDef_6773 a' q) (c.aux_sym_3864 g hg q) - t * aux_sym_6129 (auxDef_6773 (0 : M.F) q) (c.aux_sym_3864 g hg q)) := by
      simp only [hF, hn]
      field_simp
    rw [← Real.sqrt_mul aux_sym_2439.le, ← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (by rw [h_step_37999]; exact hsq)
  have d3 : dist (auxDef_6773 (0 : M.F) q ⊞₂ (t • c.aux_sym_3864 g hg q).aux_sym_366 (aux_sym_7579 : ℝ)) (aux_sym_158 c g hg hκ b aux_sym_7579 θ q) ≤
      b * √(q : ℝ) := by
    unfold aux_sym_158
    calc _ ≤ dist (auxDef_6773 (0 : M.F) q) (auxDef_6773 (0 : M.F) q) +
          dist ((t • c.aux_sym_3864 g hg q).aux_sym_366 (aux_sym_7579 : ℝ)) (aux_sym_6817 c g hg hκ b aux_sym_7579 θ q) := aux_sym_10020.dist_lem_19 _ _ _ _
      _ ≤ b * √(q : ℝ) := by
        rw [dist_self, zero_add]
        exact dist_le_of_matrix_det_lem_4 hM c hg hκ hb hθ h_step_28844 t aux_sym_6778 q
  have aux_sym_9805 := dist_triangle4 (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q) (auxDef_6773 (a'.aux_sym_366 aux_sym_7579) q)
    (auxDef_6773 (0 : M.F) q ⊞₂ (t • c.aux_sym_3864 g hg q).aux_sym_366 (aux_sym_7579 : ℝ)) (aux_sym_158 c g hg hκ b aux_sym_7579 θ q)
  have e : √(q : ℝ) * (dist z a' + √T + b + (√(F q) - √T)) =
      √(q : ℝ) * dist z a' + √(q : ℝ) * √(F q) + b * √(q : ℝ) := by ring
  show _ ≤ √(q : ℝ) * (dist z a' + √T + b + (√(F q) - √T))
  rw [e]
  linarith

end aux_sym_10207.aux_sym_4778.AuxNs359
