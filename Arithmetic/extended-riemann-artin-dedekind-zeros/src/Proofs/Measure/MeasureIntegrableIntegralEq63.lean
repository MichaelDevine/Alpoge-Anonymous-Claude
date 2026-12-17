module

public import Proofs.Measure.MeasurableMeasureIntegral97
public import Proofs.Measure.MeasurableMeasureIntegrableLe62

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1264

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : aux_sym_9784 E E}
  (h : AuxNs3507 r) {ρ : AuxNs2179 r} (W : AuxNs6111 ρ)
include h

theorem aux_eq_lem_11314 (e : E) {y : ℝ} (hy : 0 < y) (b : ℝ) :
    (aux_sym_217 h W (y • e)).step b = (aux_sym_217 h W e).step (b / y) := by
  rw [aux_lem_27008, aux_lem_27008, ← aux_eq_lem_685 _ e hy (b / y), mul_div_cancel₀ b hy.ne']

theorem aux_lem_1809 (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    aux_sym_6440.aux_decl_825 (aux_sym_217 h W (s • ξ)) (aux_sym_217 h W (t • η)) =
      (aux_sym_6440.aux_decl_825 (aux_sym_217 h W ξ) (aux_sym_217 h W η)).map fun p => (s * p.1, t * p.2) := by
  refine aux_sym_6440.eq_of_measure_lem_10 _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    aux_eq_lem_11314 h W ξ hs, aux_eq_lem_11314 h W η ht, ← aux_sym_6440.aux_eq_lem_1601]
  congr 1
  ext p
  simp [Prod.le_def, div_le_iff₀' hs, div_le_iff₀' ht]

theorem aux_eq_lem_8964 (e : E) {y : ℝ} (hy : 0 < y) :
    (aux_sym_217 h W (y • e)).aux_decl_3 = (aux_sym_217 h W e).aux_decl_3.map (y * ·) := by
  refine aux_sym_6440.aux_eq_lem_9475 _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, aux_eq_lem_11314 h W e hy,
    ← aux_sym_6440.aux_eq_lem_3850]
  congr 1
  ext x
  simp [div_le_iff₀' hy]

theorem aux_eq_lem_11596 (e : E) : (aux_sym_217 h W (-e)).aux_decl_3 = (aux_sym_217 h W e).aux_decl_3.map fun x => -x := by
  have low : ∀ b, (aux_sym_217 h W e).aux_decl_3.real (Iio b) = 1 - aux_decl_195 ρ e b := fun b => by
    rw [aux_sym_6440.aux_eq_lem_10225, aux_eq_lem_10694 h, aux_lem_27008, aux_eq_lem_4274]
  have pre : ∀ c, (fun x : ℝ => -x) ⁻¹' Ici c = Iic (-c) := fun c => by
    ext x
    simp
  apply eq_of_measure_lem_2 <;> intro c c' hc <;>
    rw [map_measureReal_apply measurable_neg measurableSet_Ici, pre, aux_eq_lem_7120]
  · calc aux_decl_195 ρ (-e) c' ≤ 1 - aux_decl_195 ρ e (-c) := by
          have := aux_le_lem_7923 h ρ e (neg_lt_neg hc)
          rw [neg_neg] at this
          linarith
      _ = _ := (low _).symm
      _ ≤ _ := measureReal_mono Iio_subset_Iic_self
  · calc _ ≤ (aux_sym_217 h W e).aux_decl_3.real (Iio (-c)) :=
          measureReal_mono (Iic_subset_Iio.2 (neg_lt_neg hc))
      _ ≤ aux_decl_195 ρ (-e) c := by
          have := aux_le_lem_10568 h ρ e (-c)
          rw [neg_neg] at this
          linarith [low (-c)]

theorem integral_norm_lem_3 (e : E) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(aux_sym_217 h W e).aux_decl_3 =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := by
  have pos : ∀ e : E, ∀ t > (0 : ℝ), ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(aux_sym_217 h W e).aux_decl_3 =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := fun e t ht => by
    have := integral_norm_lem h W (t • e)
    rwa [aux_eq_lem_8964 h W e ht, lintegral_map (by fun_prop) (by fun_prop), norm_smul,
      Real.norm_of_nonneg ht.le] at this
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := pos (-e) (-t) (neg_pos.2 ht)
    rw [aux_eq_lem_11596, lintegral_map (by fun_prop) (by fun_prop), norm_neg, neg_mul,
      neg_sq] at this
    simpa using this
  · simp
  · exact pos e t ht

theorem integrable_exp_lem_2 (e : E) (t : ℝ) :
    Integrable (fun x => Real.exp (t * x)) (aux_sym_217 h W e).aux_decl_3 :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (.of_forall fun _ => (Real.exp_pos _).le)).1 (by simp [integral_norm_lem_3])

theorem integral_norm_eq_lem_2 (e : E) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(aux_sym_217 h W e).aux_decl_3 = Real.exp ((t * ‖e‖) ^ 2 / 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop), integral_norm_lem_3, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem norm_eq_lem_31 (e : E) : (aux_sym_217 h W e).aux_decl_3 = (gaussianReal 0 1).map (‖e‖ * ·) := by
  have := eq_of_measurable_measure_lem (μ := (aux_sym_217 h W e).aux_decl_3) (μ' := gaussianReal 0 1) (X := id)
    (Y := (‖e‖ * ·)) measurable_id (by fun_prop) (integrable_exp_lem_2 h W e) (by
      ext t
      simp only [mgf, id, ← mul_assoc, integral_norm_eq_lem_2, integral_exp_eq_lem_4])
  rwa [Measure.map_id] at this

theorem aux_eq_zero_lem_1842 (e : E) : (aux_sym_217 h W e).aux_sym_181 = 0 := by
  rw [aux_sym_6440.aux_sym_181, norm_eq_lem_31, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem aux_lem_22237 (ξ η : E) (a b : ℝ) : (aux_sym_217 h W ξ).step a ⊓ (aux_sym_217 h W η).step b =
    W.read Unit (ρ.aux_decl_365 ξ a ⟨0, 0⟩ ⊓ ρ.aux_decl_365 η b ⟨0, 0⟩) := by
  rw [aux_lem_27008, aux_lem_27008, aux_sym_7258 W (aux_le_lem_459 _ _ _ _) (aux_le_lem_2530 _ _ _ _)
    (aux_le_lem_459 _ _ _ _) (aux_le_lem_2530 _ _ _ _)]

theorem aux_eq_lem_1611 (ξ η : E) :
    (aux_sym_217 h W (ξ + η)).aux_decl_3 = (aux_sym_6440.aux_decl_825 (aux_sym_217 h W ξ) (aux_sym_217 h W η)).map fun p => p.1 + p.2 :=
  aux_sym_6440.aux_eq_lem_15765 (fun a b => by
      rw [aux_lem_22237, aux_lem_27008]
      exact (W.read Unit).monotone (h.aux_lem_9594 ρ ξ η 0 a b))
    (by simp [aux_eq_zero_lem_1842])

theorem norm_exp_eq_lem_6 (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    measureIntegralExpDef (aux_sym_6440.aux_decl_825 (aux_sym_217 h W ξ) (aux_sym_217 h W η)) s t = Real.exp (‖s • ξ + t • η‖ ^ 2 / 2) := by
  have := integral_norm_eq_lem_2 h W (s • ξ + t • η) 1
  rw [aux_eq_lem_1611, aux_lem_1809 h W ξ η hs ht, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at this
  simpa [measureIntegralExpDef] using this

theorem aux_lem_10937 (ξ η : E) : AuxNs5472 (aux_sym_6440.aux_decl_825 (aux_sym_217 h W ξ) (aux_sym_217 h W η)) := by
  refine of_measure_integrable_lem (fun s => ?_) (fun t => ?_)
  · have := integrable_exp_lem_2 h W ξ s
    rwa [← aux_sym_6440.aux_eq_lem_11641 _ (aux_sym_217 h W η), integrable_map_measure (by fun_prop)
      (by fun_prop)] at this
  · have := integrable_exp_lem_2 h W η t
    rwa [← aux_sym_6440.aux_eq_lem_6242 (aux_sym_217 h W ξ), integrable_map_measure (by fun_prop)
      (by fun_prop)] at this

theorem eq_of_norm_lem (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) : aux_sym_6440.aux_decl_825 (aux_sym_217 h W ξ) (aux_sym_217 h W η) = measureProdDef p q s := by
  refine eq_of_measure_lem_9 (aux_lem_10937 h W ξ η) (aux_lem_24075 p q s) fun a ha b hb => ?_
  rw [norm_exp_eq_lem_6 h W ξ η ha hb, exp_eq_lem_104, norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  congr 2
  linear_combination (-a ^ 2) * hp - 2 * a * b * hq - b ^ 2 * hs

end aux_sym_4249.AuxNs65.AuxNs1264
