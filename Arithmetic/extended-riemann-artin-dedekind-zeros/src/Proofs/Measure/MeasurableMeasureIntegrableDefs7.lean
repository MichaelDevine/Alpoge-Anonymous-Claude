module

public import Proofs.Measure.MeasurableMeasureIntegralEq38

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 aux_sym_6440 AuxStruct315
variable {L : Type*} [aux_sym_7861 L]
structure AuxNs3394 (D : L → ℝ≥0∞) : Prop where
  bot : D ⊥ = 0
  top : D ⊤ = 0
  sub : ∀ x y, D (x ⊔ y) + D (x ⊓ y) ≤ D x + D y
  aux_sym_2982 : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => aux_decl_247 (x i) y) atTop (𝓝 0) →
    (∀ i, D (x i) ≤ c) → D y ≤ c
structure AuxNs830 (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  aux_sym_10973 : ∀ x y, f x - f y ≤ N * aux_decl_247 x y
namespace AuxNs830
variable {N : ℝ} {f : L → ℝ} {x y : aux_sym_6440 L} {R : ℝ}
private theorem aux_lem_23671 (hf : AuxNs830 N f) (x : aux_sym_6440 L) :
    Antitone fun a => f (x.step a) + N * val (x.step a) := fun a b h => by
  have := hf.aux_sym_10973 (x.step b) (x.step a)
  rw [aux_eq_lem_3923 (x.anti h)] at this
  linarith
theorem measurable_lem_62 (hf : AuxNs830 N f) (x : aux_sym_6440 L) : Measurable fun a => f (x.step a) := by
  convert (hf.aux_lem_23671 x).measurable.sub
    ((Antitone.measurable fun _ _ h => AuxStruct315.aux_sym_5520 (x.anti h)).const_mul N) using 1
  ext; simp
theorem measure_lem_14 (hf : AuxNs830 N f) (x : aux_sym_6440 L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  convert ((hf.aux_lem_23671 x).intervalIntegrable (a := a) (b := b)).sub
    ((measure_lem_20 x a b).const_mul N) using 1
  ext; simp
theorem aux_subset_lem_112 (hf : AuxNs830 N f) (hx : aux_sym_740 x R) :
    (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := fun a ha =>
  ⟨lt_of_not_ge fun h => ha (by simp [hx.aux_lem_27591 h, hf.top]),
    le_of_not_gt fun h => ha (by simp [hx.2 a h, hf.bot])⟩
theorem integrable_lem_91 (hf : AuxNs830 N f) (hx : aux_sym_740 x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.aux_subset_lem_112 hx)).1
    (hf.measure_lem_14 x (-R) R).1
private theorem integral_eq_lem_16 (hf : AuxNs830 N f) (hx : aux_sym_740 x R) :
    integralDef_6 (fun S => -f S) x = -∫ a, f (x.step a) := by
  have hi := hf.integrable_lem_91 hx
  rw [integralDef_6, ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn]
  simp [hf.top, integral_neg, add_comm]
private theorem integral_dist_le_lem_7 (hf : AuxNs830 N f) (hN : 0 ≤ N) (hm : aux_sym_127 L = 1)
    (hx : aux_sym_740 x R) (hy : aux_sym_740 y R) (h : ∀ a, x.step a ≤ y.step a) :
    |(∫ a, f (x.step a)) - ∫ a, f (y.step a)| ≤ N * dist y x := by
  have hR := hx.aux_sym_189 hm
  have e : ∀ z : aux_sym_6440 L, aux_sym_740 z R → ∫ a, f (z.step a) = ∫ a in -R..R, f (z.step a) := by
    intro z hz
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha =>
        Function.notMem_support.1 fun h' => ha (hf.aux_subset_lem_112 hz h')]
  rw [e x hx, e y hy, ← intervalIntegral.integral_sub (hf.measure_lem_14 x _ _)
    (hf.measure_lem_14 y _ _)]
  have hI := (hf.measure_lem_14 x (-R) R).sub (hf.measure_lem_14 y (-R) R)
  have hV := ((measure_lem_20 y (-R) R).sub
    (measure_lem_20 x _ _)).const_mul N
  calc _ ≤ ∫ a in -R..R, N * (val (y.step a) - val (x.step a)) := by
        refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans
          (intervalIntegral.integral_mono_on (by linarith) hI.abs hV fun a _ => ?_)
        have h₂ := hf.aux_sym_10973 (y.step a) (x.step a)
        rw [aux_eq_lem_10867] at h₂
        rw [← aux_eq_lem_3923 (h a), abs_le]
        constructor <;> linarith [hf.aux_sym_10973 (x.step a) (y.step a)]
    _ ≤ N * dist y x := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_dist_le_lem_5 hm hR hx hy) hN
theorem integral_le_lem_39 (hf : AuxNs830 N f) (hN : 0 ≤ N) (hm : aux_sym_127 L = 1) (hx : aux_sym_740 x R)
    (hy : aux_sym_740 y R) :
    ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.aux_sym_189 hm
  have key : ∀ δ (hδ : 0 < δ), ∫ a, f ((x ⊞₂ y).step a) ≤
      (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := fun δ hδ => by
    have aux_sym_4220 := hx.aux_decl_82 hδ; have aux_sym_10634 := hy.aux_decl_82 hδ
    have hc := aux_le_lem_9966 (fun S => -f S) (by simp [hf.bot])
      (fun a b => by linarith [hf.sub a b]) (hx.aux_lem_13000 hδ) (hy.aux_lem_13000 hδ)
    rw [integral_eq_lem_16 hf aux_sym_4220, integral_eq_lem_16 hf aux_sym_10634, integral_eq_lem_16 hf (aux_sym_4220.aux_lem_32987 aux_sym_10634)] at hc
    have d : ∀ z : aux_sym_6440 L, N * dist z (z.aux_decl_82 δ 0 hδ) ≤ N * δ := fun z =>
      mul_le_mul_of_nonneg_left (by simpa [hm] using dist_le_lem_299 hδ z) hN
    have e₁ := hf.integral_dist_le_lem_7 hN hm aux_sym_4220 (hx.aux_sym_1710 (by linarith)) (aux_le_lem_3295 hδ x)
    have e₂ := hf.integral_dist_le_lem_7 hN hm aux_sym_10634 (hy.aux_sym_1710 (by linarith)) (aux_le_lem_3295 hδ y)
    have e₃ := hf.integral_dist_le_lem_7 hN hm (aux_sym_4220.aux_lem_32987 aux_sym_10634) ((hx.aux_lem_32987 hy).aux_sym_1710 (by linarith))
      (aux_le_lem_9710 (aux_le_lem_3295 hδ x) (aux_le_lem_3295 hδ y))
    have d₃ := mul_le_mul_of_nonneg_left (dist_lem_19 x y (x.aux_decl_82 δ 0 hδ) (y.aux_decl_82 δ 0 hδ)) hN
    rw [abs_le] at e₁ e₂ e₃
    linarith [d x, d y]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt hε (4 * N)
  linarith [key δ hδ]
end AuxNs830
def ennrealNnrealIInfDef_2 (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * aux_decl_247 x y)
theorem le_of_ennreal_nnreal_lem_3 (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ennrealNnrealIInfDef_2 D N x ≤ D x :=
  (iInf_le (fun y => D y + ENNReal.ofReal (N * aux_decl_247 x y)) x).trans (by simp [aux_sym_5233])
theorem mono_of_ennreal_nnreal_lem (D : L → ℝ≥0∞) (x : L) : Monotone fun N => ennrealNnrealIInfDef_2 D N x := fun _ _ h =>
  iInf_mono fun y => add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (aux_le_lem_7355 x y)))
theorem ennreal_le_of_nnreal_lem (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    ennrealNnrealIInfDef_2 D N x ≤ ennrealNnrealIInfDef_2 D N x' + ENNReal.ofReal (N * aux_decl_247 x x') := by
  rw [ennrealNnrealIInfDef_2, ennrealNnrealIInfDef_2, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith [aux_le_lem_7107 x x' y]) N.cast_nonneg
namespace AuxNs3394
variable {D : L → ℝ≥0∞}
theorem aux_ne_lem_29 (hD : AuxNs3394 D) (N : ℕ) (x : L) : ennrealNnrealIInfDef_2 D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * aux_decl_247 x y)) ⊥)
private theorem aux_le_lem_4951 (hD : AuxNs3394 D) (N : ℕ) (x x' : L) :
    ennrealNnrealIInfDef_2 D N (x ⊔ x') + ennrealNnrealIInfDef_2 D N (x ⊓ x') ≤ ennrealNnrealIInfDef_2 D N x + ennrealNnrealIInfDef_2 D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' =>
    (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← ENNReal.ofReal_add
    (mul_nonneg N.cast_nonneg (aux_le_lem_7355 _ _)) (mul_nonneg N.cast_nonneg (aux_le_lem_7355 _ _)),
    ← mul_add]
  refine add_le_add (hD.sub y y') ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (aux_le_lem_4938 x y x' y') N.cast_nonneg)).trans ?_)
  rw [mul_add]; exact ENNReal.ofReal_add_le
theorem aux_lem_17774 (hD : AuxNs3394 D) (N : ℕ) : AuxNs830 N fun x => (ennrealNnrealIInfDef_2 D N x).toReal where
  bot := by simp only [le_zero_iff.1 ((le_of_ennreal_nnreal_lem_3 D N ⊥).trans_eq hD.bot), ENNReal.toReal_zero]
  top := by simp only [le_zero_iff.1 ((le_of_ennreal_nnreal_lem_3 D N ⊤).trans_eq hD.top), ENNReal.toReal_zero]
  sub a b := by
    have t := hD.aux_ne_lem_29 N
    rw [← ENNReal.toReal_add (t _) (t _)]
    exact ENNReal.toReal_le_add (hD.aux_le_lem_4951 N a b) (t _) (t _)
  aux_sym_10973 a b := by
    have h := ENNReal.toReal_le_add (ennreal_le_of_nnreal_lem D N a b) (hD.aux_ne_lem_29 N b)
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (mul_nonneg N.cast_nonneg (aux_le_lem_7355 a b))] at h
    linarith
theorem i_sup_eq_lem_23 (hD : AuxNs3394 D) (x : L) : ⨆ N, ennrealNnrealIInfDef_2 D N x = D x := by
  set c := ⨆ N, ennrealNnrealIInfDef_2 D N x
  refine le_antisymm (iSup_le fun N => le_of_ennreal_nnreal_lem_3 D N x)
    (ENNReal.le_of_forall_pos_le_add fun ε hε hc => ?_)
  have := fun N : ℕ => iInf_lt_iff.1 ((le_iSup (fun N => ennrealNnrealIInfDef_2 D N x) N).trans_lt
    (ENNReal.lt_add_right hc.ne (ENNReal.coe_ne_zero.2 hε.ne')))
  choose y hy using this
  refine hD.aux_sym_2982 y x _ ?_ fun N => le_self_add.trans (hy N).le
  refine squeeze_zero' (Eventually.of_forall fun N => aux_le_lem_7355 _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (c + ε).toReal)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h := (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg N.cast_nonneg (aux_le_lem_7355 _ _))
    (ENNReal.add_ne_top.2 ⟨hc.ne, ENNReal.coe_ne_top⟩)).1
    (le_add_self.trans_lt (hy N))
  rw [aux_eq_lem_10867, le_div_iff₀ (by positivity)]
  linarith
private theorem measurable_lem_63 (hD : AuxNs3394 D) (N : ℕ) (x : aux_sym_6440 L) :
    Measurable fun a => ennrealNnrealIInfDef_2 D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal, hD.aux_ne_lem_29] using
    ((hD.aux_lem_17774 N).measurable_lem_62 x).ennreal_ofReal
theorem measurable_lem_62 (hD : AuxNs3394 D) (x : aux_sym_6440 L) : Measurable fun a => D (x.step a) := by
  simpa only [hD.i_sup_eq_lem_23] using Measurable.iSup fun N => hD.measurable_lem_63 N x
private theorem integral_ennreal_eq_lem_4 (hD : AuxNs3394 D) (N : ℕ) {x : aux_sym_6440 L} {R : ℝ} (hx : aux_sym_740 x R) :
    ∫⁻ a, ennrealNnrealIInfDef_2 D N (x.step a) = ENNReal.ofReal (∫ a, (ennrealNnrealIInfDef_2 D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.aux_lem_17774 N).integrable_lem_91 hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp [ENNReal.ofReal_toReal, hD.aux_ne_lem_29]
theorem integral_le_lem_19 (hD : AuxNs3394 D) (hm : aux_sym_127 L = 1) {x y : aux_sym_6440 L} {R : ℝ}
    (hx : aux_sym_740 x R) (hy : aux_sym_740 y R) :
    ∫⁻ a, D ((x ⊞₂ y).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have e : ∀ z : aux_sym_6440 L, ∫⁻ a, D (z.step a) = ⨆ N, ∫⁻ a, ennrealNnrealIInfDef_2 D N (z.step a) := fun z => by
    simp_rw [← hD.i_sup_eq_lem_23]
    exact lintegral_iSup (fun N => hD.measurable_lem_63 N z) fun N M h a => mono_of_ennreal_nnreal_lem D _ h
  rw [e, e, e]
  refine iSup_le fun N => le_trans ?_ (add_le_add (le_iSup _ N) (le_iSup _ N))
  rw [hD.integral_ennreal_eq_lem_4 N (hx.aux_lem_32987 hy), hD.integral_ennreal_eq_lem_4 N hx, hD.integral_ennreal_eq_lem_4 N hy]
  exact (ENNReal.ofReal_le_ofReal
    ((hD.aux_lem_17774 N).integral_le_lem_39 (Nat.cast_nonneg N) hm hx hy)).trans ENNReal.ofReal_add_le
end AuxNs3394

end aux_sym_4249.aux_sym_1256
