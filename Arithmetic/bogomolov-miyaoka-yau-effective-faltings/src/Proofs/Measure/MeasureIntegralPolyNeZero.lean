module

public import Proofs.Measure.MeasurePolyFilterEq2
public import Proofs.General.AuxModule56
public import Proofs.Measure.MeasureIntegralFilterEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
namespace AuxNs3080
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ}

theorem det_ne_zero_lem (v : OnePoint K) : (aux_sym_439 v).det ≠ 0 := by
  rw [det_eq_lem_43]
  exact one_ne_zero

theorem aux_ne_lem_89 {v w : OnePoint K} (h : v ≠ w) :
    aux_sym_439 v 0 0 * aux_sym_439 w 0 1 ≠ aux_sym_439 v 0 1 * aux_sym_439 w 0 0 := by
  induction v using OnePoint.rec <;> induction w using OnePoint.rec
  · exact absurd rfl h
  · simp [aux_sym_439]
  · simp [aux_sym_439]
  · simpa [aux_sym_439] using fun e => h (congrArg _ e.symm)

structure AuxNs170 (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem card_of_finset_lem_7 (N : Finset (OnePoint K)) : AuxNs170 N fun i : Fin N.card => (N.equivFin.symm i).1 where
  inj := Subtype.val_injective.comp N.equivFin.symm.injective
  mem v := ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩

omit [Field K] in
theorem AuxNs170.sum_lem_2 {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h : AuxNs170 N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) :=
  (Finset.sum_bij (fun i _ => nd i) (fun i _ => (h.mem _).2 ⟨i, rfl⟩) (fun _ _ _ _ e => h.inj e)
    (fun v aux_sym_6589 => by simpa using (h.mem v).1 aux_sym_6589) fun _ _ => rfl).symm

def auxDef_7061 {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, AuxNs2652 (z v) (R v)) : AuxStruct29 M k where
  g v := aux_sym_439 (nd v)
  det _ := det_ne_zero_lem _
  aux_sym_6434 _ _ h := aux_ne_lem_89 (inj.ne h)
  z := z
  R := R
  int := int

def sumDef_209 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : AuxNs4727 M) : ℝ :=
  ∑ v, 𝔟.aux_sym_281 (aux_sym_439 (nd v)) (z v) - 𝔟.aux_sym_92

theorem aux_eq_lem_5782 {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, AuxNs2652 (z v) (R v)) (𝔟 : AuxNs4727 M) : (auxDef_7061 inj z R int).sumDef_209 𝔟 = sumDef_209 nd z 𝔟 := by
  simp only [sumDef_209, 𝔟.aux_eq_lem_10030 (det_ne_zero_lem _) (int _)]
  rfl

def auxDef_5823 (θ : ℝ) (z : M.F) : M.F := (z.aux_sym_366 θ).aux_decl_82 1 0 one_pos

theorem aux_eq_lem_2038 (θ : ℝ) (z : M.F) (a : ℝ) : (auxDef_5823 θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [auxDef_5823]

theorem aux_lem_16308 {z : M.F} {R : ℝ} (h : z.AuxNs381 R) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    AuxNs2652 (auxDef_5823 θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a => by simp only [aux_eq_lem_2038, Int.ceil_intCast], ?_, ?_⟩ <;> rw [aux_eq_lem_2038]
  · refine h.low _ ?_
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.ceil_intCast]
    push_cast
    linarith [Nat.le_ceil R, hθ.1]
  · refine h.high _ ?_
    have := Int.le_ceil (((⌈R⌉₊ + 1 : ℕ) : ℝ) + 1)
    push_cast at this ⊢
    linarith [Nat.le_ceil R, hθ.2]

theorem measure_lem_23 (𝔟 : AuxNs4727 M) (v : OnePoint K) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.aux_sym_281 (aux_sym_439 v) (auxDef_5823 θ z)) volume 0 1 := by
  refine Monotone.intervalIntegrable fun θ θ' h => 𝔟.aux_le_lem_20 (det_ne_zero_lem v) fun a => ?_
  rw [aux_eq_lem_2038, aux_eq_lem_2038]
  exact z.anti (sub_le_sub_left h _)

theorem measure_sum_lem (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : AuxNs4727 M) :
    IntervalIntegrable (fun θ => ∑ v, 𝔟.aux_sym_281 (aux_sym_439 (nd v)) (auxDef_5823 θ (z v))) volume 0 1 := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ
    fun v _ => measure_lem_23 𝔟 (nd v) (z v)

theorem measure_lem_12 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : AuxNs4727 M) :
    IntervalIntegrable (fun θ => sumDef_209 nd (fun v => auxDef_5823 θ (z v)) 𝔟) volume 0 1 :=
  (measure_sum_lem nd z 𝔟).sub intervalIntegrable_const

theorem integral_eq_lem_91 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : AuxNs4727 M) :
    sumDef_209 nd z 𝔟 = ∫ θ in (0 : ℝ)..1, sumDef_209 nd (fun v => auxDef_5823 θ (z v)) 𝔟 := by
  simp only [sumDef_209]
  rw [intervalIntegral.integral_sub (measure_sum_lem nd z 𝔟) intervalIntegrable_const,
    intervalIntegral.integral_finsetSum fun v _ => measure_lem_23 𝔟 (nd v) (z v)]
  simp only [𝔟.integral_eq_lem_69 (det_ne_zero_lem _) (z _), auxDef_5823, intervalIntegral.integral_const, sub_zero, one_smul]

variable [Infinite K] {nd : Fin k → OnePoint K} {z : Fin k → M.F} {R : ℝ} {𝔟 h_step_20252 : AuxNs4727 M}

theorem aux_le_lem_8104 (inj : Function.Injective nd) (hz : ∀ v, (z v).AuxNs381 R) (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) :
    sumDef_209 nd z 𝔟 + sumDef_209 nd z h_step_20252 ≤ sumDef_209 nd z (𝔟.aux_decl_351 h_step_20252) + sumDef_209 nd z (𝔟.aux_decl_208 h_step_20252) := by
  simp only [integral_eq_lem_91 nd z,
    ← intervalIntegral.integral_add (measure_lem_12 nd z _) (measure_lem_12 nd z _)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((measure_lem_12 nd z _).add (measure_lem_12 nd z _))
    ((measure_lem_12 nd z _).add (measure_lem_12 nd z _)) fun θ hθ => ?_
  simpa only [aux_eq_lem_5782] using
    (auxDef_7061 inj _ _ fun v => aux_lem_16308 (hz v) hθ).aux_le_lem_8104 h h'

theorem aux_le_lem_2469 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (inj : Function.Injective nd) (hz : ∀ v, (z v).AuxNs381 R)
    (hz' : ∀ v, (d.aux_sym_4638 (z v)).AuxNs381 R) (h : 𝔟.AuxNs586) :
    sumDef_209 nd z 𝔟 ≤ sumDef_209 nd (fun v => d.aux_sym_4638 (z v)) (𝔟.aux_sym_10573 d) := by
  rw [integral_eq_lem_91, integral_eq_lem_91 nd fun v => d.aux_sym_4638 (z v)]
  refine intervalIntegral.integral_mono_on zero_le_one (measure_lem_12 nd z _)
    (measure_lem_12 nd _ _) fun θ hθ => ?_
  simpa only [aux_eq_lem_5782] using (auxDef_7061 inj _ _ fun v => aux_lem_16308 (hz v) hθ).aux_le_lem_2469 d
    (auxDef_7061 inj _ _ fun v => aux_lem_16308 (hz' v) hθ) rfl rfl (fun _ => rfl) h

variable (Λ : AuxNs1460 K)

omit [Infinite K] in
theorem aux_lem_21796 : Λ.Q 0 = 1 := by simp [AuxNs1460.Q]
omit [Infinite K] in
theorem aux_eq_lem_15392 (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by simp [AuxNs1460.Q, pow_succ']
omit [Infinite K] in
theorem aux_injective_lem_236 (f : ℕ) : Function.Injective (Λ.aux_sym_196 f) := Function.LeftInverse.injective (Λ.aux_eq_lem_7907 f)

def auxDef_6549 (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : AuxNs4727 M) : ℝ :=
  ∑ v ∈ N, 𝔟.auxDef_6051 Λ f v (z v) - 𝔟.aux_sym_92 / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
theorem AuxNs170.aux_eq_lem_9313 (hN : AuxNs170 N nd) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : AuxNs4727 M) :
    auxDef_6549 Λ N z f 𝔟 = sumDef_209 (Λ.aux_sym_196 f ∘ nd) (fun i => Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  rw [auxDef_6549, sumDef_209, hN.sum_lem_2, sub_div, Finset.sum_div]
  rfl

theorem aux_le_lem_508 (hz : ∀ v, (z v).AuxNs381 R) (f : ℕ) (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) :
    auxDef_6549 Λ N z f 𝔟 + auxDef_6549 Λ N z f h_step_20252 ≤ auxDef_6549 Λ N z f (𝔟.aux_decl_351 h_step_20252) + auxDef_6549 Λ N z f (𝔟.aux_decl_208 h_step_20252) := by
  simp only [(card_of_finset_lem_7 N).aux_eq_lem_9313, ← add_div]
  exact div_le_div_of_nonneg_right (aux_le_lem_8104 ((aux_injective_lem_236 Λ f).comp (card_of_finset_lem_7 N).inj)
    (fun _ => (hz _).smul _) h h') (Λ.Q f).coe_nonneg

omit [Infinite K] in
theorem aux_lem_27871 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') {y : M.F} (h : y.AuxNs381 R) : (d.aux_sym_4638 y).AuxNs381 R where
  low a ha := (congrArg (d.aux_sym_8744 Unit) (h.low a ha)).trans (d.aux_sym_6579 Unit)
  high a ha := (congrArg (d.aux_sym_8744 Unit) (h.high a ha)).trans (aux_sym_6440.aux_eq_lem_5399 _ (d.aux_sym_6370 Unit))

theorem aux_le_lem_8499 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (hz : ∀ v, (z v).AuxNs381 R) (f : ℕ) (h : 𝔟.AuxNs586) :
    auxDef_6549 Λ N z f 𝔟 ≤ auxDef_6549 Λ N (fun v => d.aux_sym_4638 (z v)) f (𝔟.aux_sym_10573 d) := by
  simp only [(card_of_finset_lem_7 N).aux_eq_lem_9313, aux_sym_3844.AuxStruct334.aux_sym_4638, ← aux_sym_6440.eq_of_nnreal_lem_495]
  exact div_le_div_of_nonneg_right (aux_le_lem_2469 d ((aux_injective_lem_236 Λ f).comp (card_of_finset_lem_7 N).inj)
    (fun _ => (hz _).smul _) (fun _ => aux_lem_27871 d ((hz _).smul _)) h) (Λ.Q f).coe_nonneg

end AuxNs3080
end aux_sym_10033
end aux_sym_4249
