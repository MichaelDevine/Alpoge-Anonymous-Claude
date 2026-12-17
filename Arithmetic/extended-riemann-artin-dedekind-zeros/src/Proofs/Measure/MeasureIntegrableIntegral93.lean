module

public import Proofs.Polynomial.PolyMatrixDet36
public import Proofs.Polynomial.PolyMatrixDet47
import Proofs.Measure.MeasurePolyMatrixEq20
import Proofs.Measure.MeasureIntegrableIntegralLe55
import Proofs.Measure.MeasurePolyMatrixEq15
import Proofs.Measure.MeasurePolySubmoduleLe
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasurableMeasureIntegrableLe66
import Proofs.Measure.MeasurableMeasureIntegral71
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureIntegrableIntegral97
import Proofs.Measure.MeasurableMeasureIntegrableEq37
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureMatrixTendsto17

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs942

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020 MeasureTheory
open scoped NNReal

namespace MeasureIntegrableNs17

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

theorem of_nnreal_lem_87 (t : ℝ≥0) (s L : ℝ) (hL : 0 ≤ L) :
    aux_sym_6440.AuxNs1460 fun a : ℝ => min (max ((t : ℝ) * a + s) 0) L := by
  refine ⟨fun x y hxy => ?_, ⟨L, fun a => ?_⟩⟩
  · have : (t : ℝ) * x + s ≤ t * y + s := by
      have h : (t : ℝ) * x ≤ t * y := mul_le_mul_of_nonneg_left hxy t.2
      linarith
    exact min_le_min_right _ (max_le_max_right _ this)
  · have h0 : 0 ≤ min (max ((t : ℝ) * a + s) 0) L := le_min (le_max_right _ _) hL
    have h1 : min (max ((t : ℝ) * a + s) 0) L ≤ L := min_le_right _ _
    rw [abs_of_nonneg h0]
    nlinarith [mul_nonneg hL (abs_nonneg a)]

theorem aux_le_lem_2799 {u v L : ℝ} (aux_sym_10642 : 0 ≤ v) (h_step_14786 : v ≤ L) :
    (u - min (max u 0) L) ^ 2 ≤ (u - v) ^ 2 := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, min_eq_left (aux_sym_10642.trans h_step_14786), sub_zero]
    nlinarith [mul_nonneg aux_sym_10642 (by linarith : (0 : ℝ) ≤ v - 2 * u)]
  · rw [max_eq_left hu]
    rcases le_total u L with h_step_35218 | h_step_35218
    · rw [min_eq_left h_step_35218, sub_self]
      nlinarith [sq_nonneg (u - v)]
    · rw [min_eq_right h_step_35218]
      nlinarith [mul_nonneg (sub_nonneg.2 h_step_14786) (by linarith : (0 : ℝ) ≤ 2 * u - v - L)]

theorem aux_le_lem_716 {y θ L : ℝ} {b : ℕ} (hb : 1 ≤ b) (hθ : 0 ≤ θ) (h_step_28844 : θ < b) :
    |min (max y 0) L - b * ⌊min (max (y + θ) 0) L / b⌋| ≤ b := by
  have h_step_41952 : (0 : ℝ) < b := by exact_mod_cast hb
  have hvu : min (max (y + θ) 0) L ≤ min (max y 0) L + θ := by
    simp only [min_def, max_def]
    split_ifs <;> linarith
  have huv : min (max y 0) L ≤ min (max (y + θ) 0) L :=
    min_le_min_right _ (max_le_max_right _ (by linarith))
  set v := min (max (y + θ) 0) L with aux_sym_6589
  have h1 := Int.floor_le (v / b)
  have h2 := Int.lt_floor_add_one (v / b)
  have e : (b : ℝ) * (v / b) = v := by field_simp
  have h_step_48525 : (b : ℝ) * ⌊v / b⌋ ≤ v := by
    have := mul_le_mul_of_nonneg_left h1 h_step_41952.le
    linarith
  have h2' : v - b < (b : ℝ) * ⌊v / b⌋ := by
    have := mul_lt_mul_of_pos_left h2 h_step_41952
    rw [mul_add, e, mul_one] at this
    linarith
  rw [abs_le]
  constructor <;> linarith

end MeasureIntegrableNs17

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K}

theorem ne_zero_of_matrix_det_lem_5 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) : aux_sym_1536 g ≠ 0 := by
  intro h
  simp only [aux_sym_1536, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h
  apply hg
  rw [Matrix.det_fin_two, h.1, h.2]
  ring

theorem nnreal_eq_of_matrix_det_lem (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0) (q : ℕ) :
    (c.aux_sym_3864 g hg q).aux_decl_3 = (q : ℝ≥0) • (c.aux_sym_347 p).aux_decl_3 := by
  refine aux_sym_6440.aux_eq_lem_9475 _ fun a => ?_
  have e : ((q : ℝ≥0) • (c.aux_sym_347 p).aux_decl_3).real (Set.Ici a) = (q : ℝ) * (c.aux_sym_347 p).aux_decl_3.real (Set.Ici a) := by
    simp [Measure.real, ENNReal.toReal_mul]
  rw [e, aux_sym_6440.aux_eq_lem_3850, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150]
  change (q : ℝ) * aux_sym_3844.aux_sym_6360 ((c.step a).aux_sym_347 p) = aux_sym_3844.aux_sym_6360 ((c.step a).aux_sym_3864 g q)
  rw [AuxNs4727.aux_sym_5305 _ hp, AuxNs4727.aux_eq_lem_8157 (hg := hg)]

theorem aux_le_lem_87 (hM : M.aux_sym_127 = 1) (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b aux_sym_7579 : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * aux_sym_7579) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_28844 : θ < b)
    {z : M.F} (hz : AuxNs2652 z aux_sym_7579) (a' : M.F) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q) (matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q) ≤
        √(q : ℝ) * (2 * (dist z a' + √(aux_sym_2804 a' ^ 2 + c.auxDef_7978 c / κ ^ 2 - 2 * c.aux_sym_281 g a' / κ)) + b + ε q) := by
  set t : ℝ≥0 := ⟨κ⁻¹, (inv_pos.2 hκ).le⟩ with ht
  have aux_sym_6778 : (t : ℝ) = κ⁻¹ := rfl
  have h_step_41952 : (0 : ℝ) < b := by exact_mod_cast hb
  set T : ℝ := aux_sym_2804 a' ^ 2 + c.auxDef_7978 c / κ ^ 2 - 2 * c.aux_sym_281 g a' / κ with hT
  set F : ℕ → ℝ := fun q => aux_sym_2804 a' ^ 2 + (t : ℝ) ^ 2 * c.auxDef_7978 c -
    2 * (t : ℝ) * ((aux_sym_6129 (auxDef_6773 a' q) (c.aux_sym_3864 g hg q) - aux_sym_6129 (auxDef_6773 (0 : M.F) q) (c.aux_sym_3864 g hg q)) / q) with hF
  have h_step_33908 : Filter.Tendsto F Filter.atTop (nhds T) := by
    have e1 : T = (aux_sym_2804 a' ^ 2 + (t : ℝ) ^ 2 * c.auxDef_7978 c) - 2 * (t : ℝ) * c.aux_sym_281 g a' := by
      rw [hT, aux_sym_6778]; ring
    rw [e1]
    refine (((AuxStruct209.tendsto_nhds_lem_195 hg c a').const_mul (2 * (t : ℝ))).const_sub _).congr (fun q => ?_)
    simp only [hF]
  have hp := ne_zero_of_matrix_det_lem_5 hg
  set f : M.F := c.aux_sym_347 (aux_sym_1536 g) with hf
  have aux_sym_8343 : dist (t • f) a' ≤ √T := by
    have h_step_26860 : c.auxDef_7978 c = aux_sym_2804 f ^ 2 := AuxStruct209.aux_eq_lem_7502 c hp
    have hcon : c.aux_sym_281 g a' ≤ aux_sym_6129 a' f := AuxStruct209.aux_le_lem_9326 hg c a'
    have e1 : aux_sym_6129 a' (t • f) = (aux_sym_2804 a' ^ 2 + aux_sym_2804 (t • f) ^ 2 - dist a' (t • f) ^ 2) / 2 := rfl
    rw [aux_sym_10020.eq_of_nnreal_lem_359, aux_sym_10020.aux_eq_lem_14871, aux_sym_6778] at e1
    have hk : 0 ≤ κ⁻¹ := (inv_pos.2 hκ).le
    have h3 : κ⁻¹ * c.aux_sym_281 g a' ≤ κ⁻¹ * aux_sym_6129 a' f := mul_le_mul_of_nonneg_left hcon hk
    have e2 : c.auxDef_7978 c / κ ^ 2 = (κ⁻¹ * aux_sym_2804 f) ^ 2 := by rw [h_step_26860]; field_simp
    have aux_sym_7858 : 2 * c.aux_sym_281 g a' / κ = 2 * (κ⁻¹ * c.aux_sym_281 g a') := by field_simp
    have hsq : dist (t • f) a' ^ 2 ≤ T := by
      rw [dist_comm, hT, e2, aux_sym_7858]
      nlinarith
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (t • f) a')]
    exact Real.sqrt_le_sqrt hsq
  have hzf : dist (t • f) z ≤ dist z a' + √T := by
    have := dist_triangle (t • f) a' z
    rw [dist_comm a' z] at this
    linarith
  have hzr : ∀ᵐ p ∂(aux_sym_6440.aux_decl_825 f z), p.2 ∈ Set.Icc (-(aux_sym_7579 : ℝ)) aux_sym_7579 := by
    have h1 : z.step (-(aux_sym_7579 : ℝ)) = ⊤ := hz.2.1
    have h2 : ∀ a > (aux_sym_7579 : ℝ), z.step a = ⊥ := by
      intro a ha
      rw [hz.1 a]
      have hc : (aux_sym_7579 : ℤ) + 1 ≤ ⌈a⌉ := by
        rw [Int.add_one_le_iff, Int.lt_ceil]
        exact_mod_cast ha
      have hc' : (aux_sym_7579 : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast hc
      have := z.anti hc'
      rw [hz.2.2] at this
      exact le_bot_iff.1 this
    have := aux_sym_6440.aux_mem_lem_935 h1 h2
    rw [← aux_sym_6440.aux_eq_lem_6242 f z] at this
    exact ae_of_ae_map measurable_snd.aemeasurable this
  have h_step_7740 := MeasureIntegrableNs17.of_nnreal_lem_435 t (aux_sym_7579 : ℝ)
  have h_step_8071 := MeasureIntegrableNs17.of_nnreal_lem_87 t (aux_sym_7579 : ℝ) (2 * (aux_sym_7579 : ℝ)) (by positivity)
  have h_step_24935 : dist (t • f) z ^ 2 = ∫ p, ((t : ℝ) * p.1 - p.2) ^ 2 ∂(aux_sym_6440.aux_decl_825 f z) := by
    have e := aux_sym_6440.integral_eq_lem_76 (aux_sym_6440.aux_sym_226 t f) (aux_sym_6440.aux_sym_226 1 z)
    rw [aux_sym_6440.eq_of_nnreal_lem_490, integral_map (by fun_prop) (by fun_prop)] at e
    rw [aux_sym_6440.aux_eq_lem_22]
    conv_lhs => rw [← aux_sym_6440.aux_eq_lem_15952 z]
    simp only [NNReal.coe_one, one_mul] at e
    exact e
  have hint : Integrable (fun p : ℝ × ℝ => ((t : ℝ) * p.1 - p.2) ^ 2) (aux_sym_6440.aux_decl_825 f z) := by
    have h := (((aux_sym_6440.aux_lem_11108 f z).integrable_sq.const_mul ((t : ℝ) ^ 2)).sub
      ((aux_sym_6440.integrable_lem_9 f z).const_mul (2 * (t : ℝ)))).add (aux_sym_6440.aux_lem_1879 f z).integrable_sq
    refine h.congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have key : ∀ q : ℕ, dist (aux_sym_6440.comp _ h_step_7740 (c.aux_sym_3864 g hg q)) (aux_sym_6440.comp _ h_step_8071 (c.aux_sym_3864 g hg q)) ≤
      √(q : ℝ) * dist (t • f) z := by
    intro q
    have hd := aux_sym_6440.AuxNs6457.integral_dist_eq_lem_7 _ _ h_step_7740 h_step_8071 (c.aux_sym_3864 g hg q)
    rw [nnreal_eq_of_matrix_det_lem c hg hp q, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_natCast] at hd
    have hI : ∫ a, ((t : ℝ) * a + aux_sym_7579 - min (max ((t : ℝ) * a + aux_sym_7579) 0) (2 * (aux_sym_7579 : ℝ))) ^ 2 ∂f.aux_decl_3 ≤
        dist (t • f) z ^ 2 := by
      rw [h_step_24935, ← aux_sym_6440.aux_eq_lem_11641 f z, integral_map measurable_fst.aemeasurable (by fun_prop)]
      refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) hint (hzr.mono fun p hp2 => ?_)
      have h := MeasureIntegrableNs17.aux_le_lem_2799 (u := (t : ℝ) * p.1 + aux_sym_7579) (v := p.2 + aux_sym_7579) (L := 2 * (aux_sym_7579 : ℝ))
        (by linarith [hp2.1]) (by linarith [hp2.2])
      refine le_of_le_of_eq h ?_
      ring
    have hsq : dist (aux_sym_6440.comp _ h_step_7740 (c.aux_sym_3864 g hg q)) (aux_sym_6440.comp _ h_step_8071 (c.aux_sym_3864 g hg q)) ^ 2 ≤
        (√(q : ℝ) * dist (t • f) z) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), hd]
      exact mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg q)
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (by positivity : 0 ≤ √(q : ℝ) * dist (t • f) z)]
    exact Real.sqrt_le_sqrt hsq
  have h_step_43166 : ∀ q : ℕ, dist (aux_sym_6440.comp _ h_step_8071 (c.aux_sym_3864 g hg q)) (aux_sym_2991 c g hg hκ b aux_sym_7579 θ q) ≤ b * √(q : ℝ) := by
    intro q
    unfold aux_sym_2991
    have hd := aux_sym_6440.AuxNs6457.integral_dist_eq_lem_7 _ _ h_step_8071 (aux_lem_20368 hκ b aux_sym_7579 θ) (c.aux_sym_3864 g hg q)
    have aux_sym_4295 := aux_sym_6440.AuxNs6457.le_of_measurable_measure_lem (μ := (c.aux_sym_3864 g hg q).aux_decl_3)
      (f := fun a => min (max ((t : ℝ) * a + aux_sym_7579) 0) (2 * (aux_sym_7579 : ℝ)) - auxDef_11551 κ b aux_sym_7579 θ a) h_step_41952.le hd
      (ae_of_all _ fun a => ?_)
    · rw [aux_sym_6440.aux_eq_lem_8542, aux_sym_3844.aux_eq_lem_7075, Fintype.card_fin, hM, mul_one] at aux_sym_4295
      exact aux_sym_4295
    · have aux_sym_10896 : (t : ℝ) * a + aux_sym_7579 = a / κ + aux_sym_7579 := by rw [aux_sym_6778]; ring
      simp only [auxDef_11551]
      rw [aux_sym_10896]
      exact MeasureIntegrableNs17.aux_le_lem_716 hb hθ h_step_28844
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
    have hsq := MeasureIntegrableNs17.dist_le_lem_116 (auxDef_6773 a' q) (auxDef_6773 (0 : M.F) q) (t • c.aux_sym_3864 g hg q)
    rw [dist_eq_lem_10 a' 0 q, aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.eq_of_nnreal_lem_359, aux_sym_10020.eq_of_nnreal_lem_359, mul_pow,
      AuxStruct209.aux_eq_lem_5304 hg c q] at hsq
    have h_step_37999 : (q : ℝ) * F q = q * dist a' 0 ^ 2 + (t : ℝ) ^ 2 * (q * c.auxDef_7978 c) -
        2 * ((t : ℝ) * aux_sym_6129 (auxDef_6773 a' q) (c.aux_sym_3864 g hg q) - t * aux_sym_6129 (auxDef_6773 (0 : M.F) q) (c.aux_sym_3864 g hg q)) := by
      simp only [hF, hn]
      field_simp
    rw [← Real.sqrt_mul aux_sym_2439.le, ← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (by rw [h_step_37999]; exact hsq)
  have d3 : dist (auxDef_6773 (0 : M.F) q ⊞₂ (t • c.aux_sym_3864 g hg q).aux_sym_366 (aux_sym_7579 : ℝ))
      (auxDef_6773 (0 : M.F) q ⊞₂ aux_sym_6440.comp _ h_step_8071 (c.aux_sym_3864 g hg q)) ≤ √(q : ℝ) * dist (t • f) z := by
    calc _ ≤ dist (auxDef_6773 (0 : M.F) q) (auxDef_6773 (0 : M.F) q) +
          dist ((t • c.aux_sym_3864 g hg q).aux_sym_366 (aux_sym_7579 : ℝ)) (aux_sym_6440.comp _ h_step_8071 (c.aux_sym_3864 g hg q)) := aux_sym_10020.dist_lem_19 _ _ _ _
      _ ≤ √(q : ℝ) * dist (t • f) z := by
        rw [dist_self, zero_add, ← MeasureIntegrableNs17.eq_of_nnreal_lem_534]
        exact key q
  have aux_sym_5663 : dist (auxDef_6773 (0 : M.F) q ⊞₂ aux_sym_6440.comp _ h_step_8071 (c.aux_sym_3864 g hg q)) (matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q) ≤
      b * √(q : ℝ) := by
    unfold matrixDetDef_5
    calc _ ≤ dist (auxDef_6773 (0 : M.F) q) (auxDef_6773 (0 : M.F) q) +
          dist (aux_sym_6440.comp _ h_step_8071 (c.aux_sym_3864 g hg q)) (aux_sym_2991 c g hg hκ b aux_sym_7579 θ q) := aux_sym_10020.dist_lem_19 _ _ _ _
      _ ≤ b * √(q : ℝ) := by
        rw [dist_self, zero_add]
        exact h_step_43166 q
  have t1 := dist_triangle4 (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q) (auxDef_6773 (a'.aux_sym_366 aux_sym_7579) q)
    (auxDef_6773 (0 : M.F) q ⊞₂ (t • c.aux_sym_3864 g hg q).aux_sym_366 (aux_sym_7579 : ℝ))
    (auxDef_6773 (0 : M.F) q ⊞₂ aux_sym_6440.comp _ h_step_8071 (c.aux_sym_3864 g hg q))
  have t2 := dist_triangle (auxDef_6773 (z.aux_sym_366 aux_sym_7579) q) (auxDef_6773 (0 : M.F) q ⊞₂ aux_sym_6440.comp _ h_step_8071 (c.aux_sym_3864 g hg q))
    (matrixDetDef_5 c g hg hκ b aux_sym_7579 θ q)
  have hs0 : 0 ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have h5 : √(q : ℝ) * dist (t • f) z ≤ √(q : ℝ) * (dist z a' + √T) := mul_le_mul_of_nonneg_left hzf hs0
  have e : √(q : ℝ) * (2 * (dist z a' + √T) + b + (√(F q) - √T)) =
      √(q : ℝ) * dist z a' + √(q : ℝ) * √(F q) + √(q : ℝ) * (dist z a' + √T) + b * √(q : ℝ) := by ring
  show _ ≤ √(q : ℝ) * (2 * (dist z a' + √T) + b + (√(F q) - √T))
  rw [e]
  linarith

end aux_sym_10207.aux_sym_4778.AuxNs942
