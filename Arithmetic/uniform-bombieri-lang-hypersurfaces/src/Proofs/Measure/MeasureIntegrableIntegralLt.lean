module

public import Proofs.General.AuxModule49
import Proofs.Measure.MeasureIntegrableIntegral35

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs3845
open aux_sym_223 AuxNs227

theorem aux_lt_lem_61 {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 := fun x y h => by
  by_cases hy : y < 0
  · simp [hy, h.trans_lt hy]
  · simp only [hy, ite_false]
    positivity

theorem integral_le_lem_23 {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have int : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have aux_sym_3811 : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    Monotone.intervalIntegrable fun _ _ h => mono (sub_le_sub_right h φ)
  have sum := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((int a c).sub aux_sym_3811) fun t _ => inc t
  rw [intervalIntegral.integral_sub (int a c) aux_sym_3811, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm (int _ _) (int _ _) (int _ _),
    intervalIntegral.integral_symm (a - φ) a, intervalIntegral.integral_symm (c - φ) c] at sum
  have top := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hφ) (int _ _) intervalIntegrable_const
    fun t _ => le t
  have aux_sym_1010 := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self a hφ) intervalIntegrable_const
    (int _ _) fun t ht => mono ht.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at top aux_sym_1010
  linarith

theorem integral_le_of_integrable_tendsto_lem {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have lim := intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id
  have lim' := (tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ)
  rw [sub_zero] at lim'
  refine sub_le_iff_le_add.2 (le_of_tendsto_of_tendsto lim lim' ((eventually_ge_atTop 0).mono fun c hc => ?_))
  have hc' : -c ≤ 0 := neg_nonpos.2 hc
  have main := integral_le_lem_23 mono le hφ.le anti inc (hc'.trans hc)
  rw [← div_le_iff₀' hφ, ← neg_add'] at main
  simp only [id, Function.comp_apply]
  rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (aux_lt_lem_61 hm).intervalIntegrable,
    integral_lem_8 hc' hc (aux_lt_lem_61 hm), intervalIntegral.integral_div]
  linarith

variable {T : aux_sym_223} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def auxDef_9085 (n : T.Sub ι) (t : ℝ) : ℝ := T.toAuxStruct262.aux_sym_10069 (n ⊓ T.aux_sym_9569 (-t) (T.o.pow ι))

private theorem aux_mem_lem_2250 (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.aux_sym_9569 t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (aux_mem_lem_1060 t (T.aux_sym_2712 ι))

private theorem aux_mono_lem_42 (hn : n ∈ T.L ι) : Monotone (auxDef_9085 n) := fun _ _ h =>
  aux_sym_8681 (aux_mem_lem_2250 hn _) (aux_mem_lem_2250 hn _) (inf_le_inf_left n (aux_sym_9837 (neg_le_neg h) aux_mem_lem_2553))

private theorem aux_le_lem_9317 (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.aux_sym_9569 (-t) S ≤ n) (hφ : 0 ≤ φ) : T.aux_sym_3447 S φ ≤ auxDef_9085 n t - auxDef_9085 n (t - φ) := by
  have low : T.aux_sym_9569 (-(t - φ)) (T.o.pow ι) ≤ T.aux_sym_9569 (-t) (T.o.pow ι) := aux_sym_9837 (by linarith) aux_mem_lem_2553
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (aux_mono_lem_42 hn (sub_le_self t hφ))) ?_
  rw [auxDef_9085, auxDef_9085, ← ennreal_eq_lem_20 (aux_mem_lem_2250 hn _) (aux_mem_lem_2250 hn _) (inf_le_inf_left n low),
    ← aux_eq_lem_9031 (-t) hS (aux_mem_lem_1114 φ), aux_eq_lem_722, show -t + φ = -(t - φ) by ring]
  refine (T.aux_le_lem_5168 (le_inf le ((aux_sym_4375 _ hS aux_mem_lem_2553).2 ho)) _).trans_eq (T.aux_eq_lem_146 ?_)
  rw [← inf_assoc, inf_right_comm n _ n, inf_idem]

private theorem tendsto_nhds_lem_272 (hn : n ∈ T.L ι) :
    Tendsto (fun t => auxDef_9085 n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails n hn) (fun _ => zero_le)
      fun _ => le_add_self)
  simpa only [ENNReal.toReal_zero, neg_zero] using lim.neg.congr fun t => by
    have ht := aux_mem_lem_1060 t (T.aux_sym_2712 ι)
    rw [Function.comp_apply, ← T.fld_2898, inf_comm, ennreal_eq_lem_20 ht (aux_mem_lem_2250 hn t) inf_le_right,
      ENNReal.toReal_ofReal (sub_nonneg.2 (aux_sym_8681 ht (aux_mem_lem_2250 hn t) inf_le_right)), card_eq_lem_172 t (T.aux_sym_2712 ι),
      AuxStruct262.aux_eq_zero_lem_1065, auxDef_9085, neg_neg]
    ring

theorem integral_card_le_of_integrable_lem (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.aux_sym_9569 (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.aux_sym_3447 (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.aux_sym_3447 (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.toAuxStruct262.aux_sym_10069 n :=
  integral_le_of_integrable_tendsto_lem (aux_mono_lem_42 hn) (fun _ => aux_sym_8681 hn (aux_mem_lem_2250 hn _) inf_le_left) hφ
    (Nat.cast_nonneg _) (tendsto_nhds_lem_272 hn) (fun x _ h => aux_le_lem_3613 (ho x) (anti h) hφ.le)
    (fun b => aux_le_lem_9317 hn (hA b) (ho b) (le b) hφ.le) int

end aux_sym_4249.AuxNs3845
