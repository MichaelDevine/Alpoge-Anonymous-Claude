module
public import Proofs.Measure.MeasurePolyFilterEq5
public import Proofs.General.AuxModule56
public import Proofs.Measure.MeasureIntegralFilterMem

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
  induction v using OnePoint.rec <;> simp [aux_sym_439, Matrix.det_fin_two]

theorem aux_ne_lem_89 {v w : OnePoint K} (h : v ≠ w) :
    aux_sym_439 v 0 0 * aux_sym_439 w 0 1 ≠ aux_sym_439 v 0 1 * aux_sym_439 w 0 0 := by
  induction v using OnePoint.rec <;> induction w using OnePoint.rec <;> simp_all [aux_sym_439, eq_comm]

structure AuxNs170 (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem card_of_finset_lem_7 (N : Finset (OnePoint K)) : AuxNs170 N fun i : Fin N.card => (N.equivFin.symm i).1 :=
  ⟨fun _ _ e => N.equivFin.symm.injective (Subtype.ext e),
    fun v => ⟨fun aux_sym_6589 => ⟨N.equivFin ⟨v, aux_sym_6589⟩, by simp⟩, fun ⟨i, e⟩ => e ▸ (N.equivFin.symm i).2⟩⟩

omit [Field K] in
theorem AuxNs170.sum_lem_2 {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h : AuxNs170 N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  rw [show N = Finset.univ.map ⟨nd, h.inj⟩ by ext; simp [h.mem], Finset.sum_map]
  rfl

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
    (int : ∀ v, AuxNs2652 (z v) (R v)) (𝔟 : AuxNs4727 M) : (auxDef_7061 inj z R int).sumDef_209 𝔟 = sumDef_209 nd z 𝔟 :=
  congrArg (· - 𝔟.aux_sym_92) <| Finset.sum_congr rfl fun v _ =>
    (AuxNs4727.aux_eq_lem_10030 (det_ne_zero_lem (nd v)) 𝔟 (int v)).symm

def auxDef_5823 (θ : ℝ) (z : M.F) : M.F := (z.aux_sym_366 θ).aux_decl_82 1 0 one_pos

theorem aux_eq_lem_2038 (θ : ℝ) (z : M.F) (a : ℝ) : (auxDef_5823 θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [auxDef_5823]

theorem aux_lem_16308 {z : M.F} {R : ℝ} (h : z.AuxNs381 R) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    AuxNs2652 (auxDef_5823 θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a => by rw [aux_eq_lem_2038, aux_eq_lem_2038, Int.ceil_intCast], ?_, ?_⟩ <;> rw [aux_eq_lem_2038]
  · apply h.low
    simp
    linarith [hθ.1, Nat.le_ceil R, Int.ceil_lt_add_one (-1 + -(⌈R⌉₊ : ℝ))]
  · apply h.high
    simp
    linarith [hθ.2, Nat.le_ceil R]

private theorem aux_mono_lem_70 (𝔟 : AuxNs4727 M) (v : OnePoint K) (z : M.F) :
    Monotone fun θ => 𝔟.aux_sym_281 (aux_sym_439 v) (auxDef_5823 θ z) := fun θ θ' hθ =>
  AuxNs4727.aux_le_lem_20 (det_ne_zero_lem v) 𝔟 fun a => by
    simpa only [aux_eq_lem_2038] using z.anti (by linarith)

private theorem sum_mono_lem (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : AuxNs4727 M) :
    Monotone fun θ => ∑ v, 𝔟.aux_sym_281 (aux_sym_439 (nd v)) (auxDef_5823 θ (z v)) := fun _ _ hθ =>
  Finset.sum_le_sum fun v _ => aux_mono_lem_70 𝔟 (nd v) (z v) hθ

theorem measure_lem_23 (𝔟 : AuxNs4727 M) (v : OnePoint K) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.aux_sym_281 (aux_sym_439 v) (auxDef_5823 θ z)) volume 0 1 :=
  (aux_mono_lem_70 𝔟 v z).intervalIntegrable

theorem measure_sum_lem (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : AuxNs4727 M) :
    IntervalIntegrable (fun θ => ∑ v, 𝔟.aux_sym_281 (aux_sym_439 (nd v)) (auxDef_5823 θ (z v))) volume 0 1 :=
  (sum_mono_lem nd z 𝔟).intervalIntegrable

theorem measure_lem_12 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : AuxNs4727 M) :
    IntervalIntegrable (fun θ => sumDef_209 nd (fun v => auxDef_5823 θ (z v)) 𝔟) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ hθ => sub_le_sub_right (sum_mono_lem nd z 𝔟 hθ) _

theorem integral_eq_lem_91 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : AuxNs4727 M) :
    sumDef_209 nd z 𝔟 = ∫ θ in (0 : ℝ)..1, sumDef_209 nd (fun v => auxDef_5823 θ (z v)) 𝔟 := by
  simp [sumDef_209, intervalIntegral.integral_sub (measure_sum_lem nd z 𝔟),
    intervalIntegral.integral_finsetSum fun v _ => measure_lem_23 𝔟 (nd v) (z v)]
  exact Finset.sum_congr rfl fun v _ => AuxNs4727.integral_eq_lem_69 (det_ne_zero_lem _) 𝔟 (z v)

variable [Infinite K] {nd : Fin k → OnePoint K} {z : Fin k → M.F} {R : ℝ} {𝔟 h_step_20252 : AuxNs4727 M}

theorem aux_le_lem_8104 (inj : Function.Injective nd) (hz : ∀ v, (z v).AuxNs381 R) (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) :
    sumDef_209 nd z 𝔟 + sumDef_209 nd z h_step_20252 ≤ sumDef_209 nd z (𝔟.aux_decl_351 h_step_20252) + sumDef_209 nd z (𝔟.aux_decl_208 h_step_20252) := by
  have I := measure_lem_12 nd z
  simp only [integral_eq_lem_91 nd z, ← intervalIntegral.integral_add (I _) (I _)]
  refine intervalIntegral.integral_mono_on zero_le_one ((I _).add (I _)) ((I _).add (I _)) fun θ hθ => ?_
  simpa only [aux_eq_lem_5782] using (auxDef_7061 inj _ _ fun v => aux_lem_16308 (hz v) hθ).aux_le_lem_8104 h h'

theorem aux_le_lem_2469 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (inj : Function.Injective nd) (hz : ∀ v, (z v).AuxNs381 R)
    (hz' : ∀ v, (d.aux_sym_4638 (z v)).AuxNs381 R) (h : 𝔟.AuxNs586) :
    sumDef_209 nd z 𝔟 ≤ sumDef_209 nd (fun v => d.aux_sym_4638 (z v)) (𝔟.aux_sym_10573 d) := by
  rw [integral_eq_lem_91, integral_eq_lem_91]
  refine intervalIntegral.integral_mono_on zero_le_one (measure_lem_12 _ _ _)
    (measure_lem_12 _ _ _) fun θ hθ => ?_
  simpa only [aux_eq_lem_5782] using (auxDef_7061 inj _ _ fun v => aux_lem_16308 (hz v) hθ).aux_le_lem_2469 d
    (auxDef_7061 inj _ _ fun v => aux_lem_16308 (hz' v) hθ) rfl rfl (fun _ => rfl) h

variable (Λ : AuxNs1460 K)

omit [Infinite K] in
theorem aux_lem_21796 : Λ.Q 0 = 1 := by simp [AuxNs1460.Q]
omit [Infinite K] in
theorem aux_eq_lem_15392 (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [AuxNs1460.Q, pow_succ, mul_comm]
omit [Infinite K] in
theorem aux_injective_lem_236 (f : ℕ) : Function.Injective (Λ.aux_sym_196 f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

def auxDef_6549 (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : AuxNs4727 M) : ℝ :=
  ∑ v ∈ N, 𝔟.auxDef_6051 Λ f v (z v) - 𝔟.aux_sym_92 / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
theorem AuxNs170.aux_eq_lem_9313 (hN : AuxNs170 N nd) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : AuxNs4727 M) :
    auxDef_6549 Λ N z f 𝔟 = sumDef_209 (Λ.aux_sym_196 f ∘ nd) (fun i => Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  simp only [auxDef_6549, sumDef_209, AuxNs4727.auxDef_6051, sub_div, Finset.sum_div, hN.sum_lem_2]
  rfl

theorem aux_le_lem_508 (hz : ∀ v, (z v).AuxNs381 R) (f : ℕ) (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) :
    auxDef_6549 Λ N z f 𝔟 + auxDef_6549 Λ N z f h_step_20252 ≤ auxDef_6549 Λ N z f (𝔟.aux_decl_351 h_step_20252) + auxDef_6549 Λ N z f (𝔟.aux_decl_208 h_step_20252) := by
  have hE := card_of_finset_lem_7 N
  simp only [hE.aux_eq_lem_9313 Λ z f, ← add_div]
  gcongr ?_ / _
  exact aux_le_lem_8104 ((aux_injective_lem_236 Λ f).comp hE.inj) (fun _ => (hz _).smul (Λ.Q f)) h h'

omit [Infinite K] in
theorem aux_lem_27871 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') {y : M.F} (h : y.AuxNs381 R) : (d.aux_sym_4638 y).AuxNs381 R :=
  ⟨fun a ha => (congrArg (d.aux_sym_8744 Unit) (h.low a ha)).trans (d.aux_sym_6579 Unit),
    fun a ha => (congrArg (d.aux_sym_8744 Unit) (h.high a ha)).trans d.aux_eq_lem_2362⟩

theorem aux_le_lem_8499 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (hz : ∀ v, (z v).AuxNs381 R) (f : ℕ) (h : 𝔟.AuxNs586) :
    auxDef_6549 Λ N z f 𝔟 ≤ auxDef_6549 Λ N (fun v => d.aux_sym_4638 (z v)) f (𝔟.aux_sym_10573 d) := by
  have hE := card_of_finset_lem_7 N
  rw [hE.aux_eq_lem_9313 Λ z f, hE.aux_eq_lem_9313 Λ _ f]
  gcongr
  simpa only [aux_sym_3844.AuxStruct334.eq_of_nnreal_lem_300] using aux_le_lem_2469 d ((aux_injective_lem_236 Λ f).comp hE.inj)
    (fun _ => (hz _).smul (Λ.Q f)) (fun _ => aux_lem_27871 d ((hz _).smul (Λ.Q f))) h

end AuxNs3080
end aux_sym_10033
end aux_sym_4249
