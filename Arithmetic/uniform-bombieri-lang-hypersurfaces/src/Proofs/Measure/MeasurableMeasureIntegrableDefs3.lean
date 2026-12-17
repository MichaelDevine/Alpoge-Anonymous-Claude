module

public import Proofs.Measure.MeasureIntegralTendstoEq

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
  aux_sym_2982 : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => aux_decl_247 (x i) y) atTop (𝓝 0) → (∀ i, D (x i) ≤ c) → D y ≤ c

structure AuxNs830 (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  aux_sym_10973 : ∀ x y, f x - f y ≤ N * aux_decl_247 x y

namespace AuxNs830
variable {N : ℝ} {f : L → ℝ} {x y : aux_sym_6440 L} {R : ℝ}

private theorem aux_lem_23671 (hf : AuxNs830 N f) (x : aux_sym_6440 L) : Antitone fun a => f (x.step a) + N * val (x.step a) := by
  intro a b hab
  have h := hf.aux_sym_10973 (x.step b) (x.step a)
  rw [aux_eq_lem_3923 (x.anti hab)] at h
  dsimp only
  linarith

private theorem aux_lem_20239 (x : aux_sym_6440 L) : Antitone fun a => val (x.step a) := fun _ _ h =>
  AuxStruct315.aux_sym_5520 (x.anti h)

theorem measurable_lem_62 (hf : AuxNs830 N f) (x : aux_sym_6440 L) : Measurable fun a => f (x.step a) := by
  simpa using (hf.aux_lem_23671 x).measurable.fun_sub ((aux_lem_20239 x).measurable.const_mul N)

theorem measure_lem_14 (hf : AuxNs830 N f) (x : aux_sym_6440 L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  simpa using (hf.aux_lem_23671 x).intervalIntegrable.sub ((measure_lem_20 x a b).const_mul N)

theorem aux_subset_lem_112 (hf : AuxNs830 N f) (hx : aux_sym_740 x R) : (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hx.aux_lem_27591 h, hf.top]
  · simp only [hx.2 a h, hf.bot]

theorem integrable_lem_91 (hf : AuxNs830 N f) (hx : aux_sym_740 x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.aux_subset_lem_112 hx)).1 (hf.measure_lem_14 x (-R) R).1

private theorem integral_eq_lem_16 (hf : AuxNs830 N f) (hx : aux_sym_740 x R) :
    integralDef_6 (fun S => -f S) x = -∫ a, f (x.step a) := by
  simp only [integralDef_6, hf.top, neg_zero, sub_zero, integral_neg]
  rw [← neg_add, add_comm, intervalIntegral.integral_Iic_add_Ioi (hf.integrable_lem_91 hx).integrableOn
    (hf.integrable_lem_91 hx).integrableOn]

private theorem integral_dist_le_lem_7 (hf : AuxNs830 N f) (hN : 0 ≤ N) (hm : aux_sym_127 L = 1) (hx : aux_sym_740 x R)
    (hy : aux_sym_740 y R) (h : ∀ a, x.step a ≤ y.step a) :
    |(∫ a, f (x.step a)) - ∫ a, f (y.step a)| ≤ N * dist y x := by
  have hR : -R ≤ R := by linarith [hx.aux_sym_189 hm]
  have hi := (measure_lem_20 y (-R) R).sub (measure_lem_20 x (-R) R)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (hf.aux_subset_lem_112 hx),
    ← intervalIntegral.integral_eq_integral_of_support_subset (hf.aux_subset_lem_112 hy),
    ← intervalIntegral.integral_sub (hf.measure_lem_14 x _ _) (hf.measure_lem_14 y _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_dist_le_lem_5 hm (hx.aux_sym_189 hm) hx hy) hN)
  rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hR (ae_of_all _ fun a _ => ?_) (hi.const_mul N)
  have h₁ := hf.aux_sym_10973 (x.step a) (y.step a)
  have h₂ := hf.aux_sym_10973 (y.step a) (x.step a)
  rw [aux_eq_lem_10867] at h₂
  rw [aux_eq_lem_3923 (h a)] at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem integral_le_lem_39 (hf : AuxNs830 N f) (hN : 0 ≤ N) (hm : aux_sym_127 L = 1) (hx : aux_sym_740 x R) (hy : aux_sym_740 y R) :
    ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.aux_sym_189 hm
  have key : ∀ δ > 0, ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := by
    intro δ hδ
    have hx' := hx.aux_decl_82 hδ
    have hy' := hy.aux_decl_82 hδ
    have fin := aux_le_lem_9966 (fun S => -f S) (by simp [hf.bot]) (fun a b => by linarith [hf.sub a b])
      (hx.aux_lem_13000 hδ) (hy.aux_lem_13000 hδ)
    rw [hf.integral_eq_lem_16 hx', hf.integral_eq_lem_16 hy', hf.integral_eq_lem_16 (hx'.aux_lem_32987 hy')] at fin
    have aux_sym_3501 : dist x (x.aux_decl_82 δ 0 hδ) ≤ δ := by simpa [hm] using dist_le_lem_299 (θ := 0) hδ x
    have aux_sym_8322 : dist y (y.aux_decl_82 δ 0 hδ) ≤ δ := by simpa [hm] using dist_le_lem_299 (θ := 0) hδ y
    have aux_sym_3338 := (dist_lem_19 x y _ _).trans (add_le_add aux_sym_3501 aux_sym_8322)
    have ex := hf.integral_dist_le_lem_7 hN hm hx' (hx.aux_sym_1710 (by linarith)) (aux_le_lem_3295 hδ x)
    have aux_sym_5223 := hf.integral_dist_le_lem_7 hN hm hy' (hy.aux_sym_1710 (by linarith)) (aux_le_lem_3295 hδ y)
    have aux_sym_8738 := hf.integral_dist_le_lem_7 hN hm (hx'.aux_lem_32987 hy') ((hx.aux_lem_32987 hy).aux_sym_1710 (by linarith))
      (aux_le_lem_9710 (aux_le_lem_3295 hδ x) (aux_le_lem_3295 hδ y))
    linarith [(abs_le.1 ex).2, (abs_le.1 aux_sym_5223).2, (abs_le.1 aux_sym_8738).1, mul_le_mul_of_nonneg_left aux_sym_3501 hN,
      mul_le_mul_of_nonneg_left aux_sym_8322 hN, mul_le_mul_of_nonneg_left aux_sym_3338 hN]
  refine le_of_forall_pos_le_add fun ε hε => (key (ε / (4 * N + 1)) (by positivity)).trans ?_
  gcongr
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end AuxNs830

def ennrealNnrealIInfDef_2 (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * aux_decl_247 x y)

theorem le_of_ennreal_nnreal_lem_3 (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ennrealNnrealIInfDef_2 D N x ≤ D x :=
  iInf_le_of_le x (by simp [aux_sym_5233])

theorem mono_of_ennreal_nnreal_lem (D : L → ℝ≥0∞) (x : L) : Monotone fun N => ennrealNnrealIInfDef_2 D N x := fun _ _ h =>
  iInf_mono fun y => by gcongr; exact aux_le_lem_5217 x y

private theorem ennreal_lem (N : ℕ) (x y x' y' : L) : ENNReal.ofReal (N * aux_decl_247 x y + N * aux_decl_247 x' y') =
    ENNReal.ofReal (N * aux_decl_247 x y) + ENNReal.ofReal (N * aux_decl_247 x' y') :=
  ENNReal.ofReal_add (mul_nonneg N.cast_nonneg (aux_le_lem_5217 _ _)) (mul_nonneg N.cast_nonneg (aux_le_lem_5217 _ _))

theorem ennreal_le_of_nnreal_lem (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    ennrealNnrealIInfDef_2 D N x ≤ ennrealNnrealIInfDef_2 D N x' + ENNReal.ofReal (N * aux_decl_247 x x') := by
  rw [ennrealNnrealIInfDef_2, ennrealNnrealIInfDef_2, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc, ← ennreal_lem, ← mul_add, add_comm (aux_decl_247 x' y)]
  gcongr
  exact aux_le_lem_7107 x x' y

namespace AuxNs3394
variable {D : L → ℝ≥0∞}

theorem aux_ne_lem_29 (hD : AuxNs3394 D) (N : ℕ) (x : L) : ennrealNnrealIInfDef_2 D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * aux_decl_247 x y)) ⊥)

private theorem aux_le_lem_4951 (hD : AuxNs3394 D) (N : ℕ) (x x' : L) :
    ennrealNnrealIInfDef_2 D N (x ⊔ x') + ennrealNnrealIInfDef_2 D N (x ⊓ x') ≤ ennrealNnrealIInfDef_2 D N x + ennrealNnrealIInfDef_2 D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' => ?_
  refine (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← ennreal_lem, ← ennreal_lem, ← mul_add, ← mul_add]
  exact add_le_add (hD.sub y y') (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (aux_le_lem_4938 x y x' y') N.cast_nonneg))

theorem aux_lem_17774 (hD : AuxNs3394 D) (N : ℕ) : AuxNs830 N fun x => (ennrealNnrealIInfDef_2 D N x).toReal where
  bot := by rw [le_zero_iff.1 ((le_of_ennreal_nnreal_lem_3 D N ⊥).trans hD.bot.le), ENNReal.toReal_zero]
  top := by rw [le_zero_iff.1 ((le_of_ennreal_nnreal_lem_3 D N ⊤).trans hD.top.le), ENNReal.toReal_zero]
  sub x y := by
    rw [← ENNReal.toReal_add (hD.aux_ne_lem_29 N _) (hD.aux_ne_lem_29 N _),
      ← ENNReal.toReal_add (hD.aux_ne_lem_29 N _) (hD.aux_ne_lem_29 N _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.aux_ne_lem_29 N _, hD.aux_ne_lem_29 N _⟩) (hD.aux_le_lem_4951 N x y)
  aux_sym_10973 x y := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.aux_ne_lem_29 N _, ENNReal.ofReal_ne_top⟩)
      (ennreal_le_of_nnreal_lem D N x y)
    rw [ENNReal.toReal_add (hD.aux_ne_lem_29 N _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg N.cast_nonneg (aux_le_lem_5217 _ _))] at h
    linarith

theorem i_sup_eq_lem_23 (hD : AuxNs3394 D) (x : L) : ⨆ N, ennrealNnrealIInfDef_2 D N x = D x := by
  refine le_antisymm (iSup_le fun N => le_of_ennreal_nnreal_lem_3 D N x) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  choose y hy using fun N => iInf_lt_iff.1 ((le_iSup (fun N => ennrealNnrealIInfDef_2 D N x) N).trans_lt hc)
  refine hD.aux_sym_2982 y x c ?_ fun N => le_self_add.trans (hy N).le
  refine squeeze_zero' (Eventually.of_forall fun N => aux_le_lem_5217 _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat c.toReal)
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [le_div_iff₀ (Nat.cast_pos.2 hN), mul_comm, aux_eq_lem_10867]
  exact (ENNReal.ofReal_le_iff_le_toReal hc').1 (le_add_self.trans (hy N).le)

private theorem measurable_lem_63 (hD : AuxNs3394 D) (N : ℕ) (x : aux_sym_6440 L) :
    Measurable fun a => ennrealNnrealIInfDef_2 D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal (hD.aux_ne_lem_29 N _)] using ((hD.aux_lem_17774 N).measurable_lem_62 x).ennreal_ofReal

theorem measurable_lem_62 (hD : AuxNs3394 D) (x : aux_sym_6440 L) : Measurable fun a => D (x.step a) := by
  simpa [hD.i_sup_eq_lem_23] using Measurable.iSup fun N => hD.measurable_lem_63 N x

private theorem integral_ennreal_eq_lem_4 (hD : AuxNs3394 D) (N : ℕ) {x : aux_sym_6440 L} {R : ℝ} (hx : aux_sym_740 x R) :
    ∫⁻ a, ennrealNnrealIInfDef_2 D N (x.step a) = ENNReal.ofReal (∫ a, (ennrealNnrealIInfDef_2 D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.aux_lem_17774 N).integrable_lem_91 hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (hD.aux_ne_lem_29 N _)]

theorem integral_le_lem_19 (hD : AuxNs3394 D) (hm : aux_sym_127 L = 1) {x y : aux_sym_6440 L} {R : ℝ} (hx : aux_sym_740 x R)
    (hy : aux_sym_740 y R) : ∫⁻ a, D ((x ⊞₂ y).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have sup : ∫⁻ a, D ((x ⊞₂ y).step a) = ⨆ N, ∫⁻ a, ennrealNnrealIInfDef_2 D N ((x ⊞₂ y).step a) := by
    rw [← lintegral_iSup (fun N => hD.measurable_lem_63 N _) fun _ _ h a => mono_of_ennreal_nnreal_lem D _ h]
    simp only [hD.i_sup_eq_lem_23]
  rw [sup]
  refine iSup_le fun N => le_trans ?_
    (add_le_add (lintegral_mono fun a => le_of_ennreal_nnreal_lem_3 D N _) (lintegral_mono fun a => le_of_ennreal_nnreal_lem_3 D N _))
  rw [hD.integral_ennreal_eq_lem_4 N hx, hD.integral_ennreal_eq_lem_4 N hy, hD.integral_ennreal_eq_lem_4 N (hx.aux_lem_32987 hy)]
  exact (ENNReal.ofReal_le_ofReal ((hD.aux_lem_17774 N).integral_le_lem_39 N.cast_nonneg hm hx hy)).trans
    ENNReal.ofReal_add_le

end AuxNs3394

end aux_sym_4249.aux_sym_1256
