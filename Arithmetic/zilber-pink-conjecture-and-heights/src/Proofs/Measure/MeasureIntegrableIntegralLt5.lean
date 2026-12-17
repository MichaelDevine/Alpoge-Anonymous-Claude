module
public import Proofs.General.AuxModule49
import Proofs.Measure.MeasureIntegrableIntegral92

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs3845
open aux_sym_223 AuxNs227

theorem aux_lt_lem_61 {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 :=
  fun _ _ _ => by dsimp only; split_ifs <;> linarith

theorem integral_le_lem_23 {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have hV : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have hV' : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    (mono.comp fun _ _ h => sub_le_sub_right h φ).intervalIntegrable
  have h₁ := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((hV a c).sub hV') fun t _ => inc t
  rw [intervalIntegral.integral_sub (hV a c) hV', intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm' (hV _ _) (hV _ _) (hV _ _)] at h₁
  have up := intervalIntegral.integral_mono_on (by linarith : c - φ ≤ c) (hV _ _) intervalIntegrable_const
    fun t _ => le t
  have low := intervalIntegral.integral_mono_on (by linarith : a - φ ≤ a) intervalIntegrable_const (hV _ _)
    fun _ ht => mono ht.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at up low
  nlinarith

theorem integral_le_of_integrable_tendsto_lem {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have key : ∀ s, 0 ≤ s → ∫ t in (-s)..s, (l t / φ - if t < 0 then m else 0) ≤
      B + m * φ - (V (-(s + φ)) + (s + φ) * m) := fun s hs => by
    rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (aux_lt_lem_61 hm).intervalIntegrable,
      intervalIntegral.integral_div, integral_lem_8 (by linarith) hs (aux_lt_lem_61 hm)]
    have h := integral_le_lem_23 mono le hφ.le anti inc (by linarith : -s ≤ s)
    rw [show -s - φ = -(s + φ) by ring] at h
    linarith [(div_le_iff₀ hφ).2 (by linarith : ∫ t in (-s)..s, l t ≤ (B - V (-(s + φ))) * φ)]
  have := le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id)
    ((tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ))
    ((eventually_ge_atTop 0).mono key)
  linarith

variable {T : aux_sym_223} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def auxDef_9085 (n : T.Sub ι) (t : ℝ) : ℝ := T.toAuxStruct262.aux_sym_10069 (n ⊓ T.aux_sym_9569 (-t) (T.o.pow ι))

private theorem aux_mem_lem_2250 (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.aux_sym_9569 t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (aux_mem_lem_1060 t (T.aux_sym_2712 ι))

private theorem aux_mono_lem_42 (hn : n ∈ T.L ι) : Monotone (auxDef_9085 n) := fun _ _ h =>
  aux_sym_8681 (aux_mem_lem_2250 hn _) (aux_mem_lem_2250 hn _) (inf_le_inf_left n (aux_sym_9837 (neg_le_neg h) aux_mem_lem_2553))

private theorem aux_le_lem_9317 (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.aux_sym_9569 (-t) S ≤ n) (hφ : 0 ≤ φ) : T.aux_sym_3447 S φ ≤ auxDef_9085 n t - auxDef_9085 n (t - φ) := by
  have sub : T.aux_sym_9569 (-(t - φ)) (T.o.pow ι) ≤ T.aux_sym_9569 (-t) (T.o.pow ι) := aux_sym_9837 (by linarith) aux_mem_lem_2553
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (aux_mono_lem_42 hn (by linarith))) ?_
  rw [auxDef_9085, auxDef_9085, ← ennreal_eq_lem_20 (aux_mem_lem_2250 hn _) (aux_mem_lem_2250 hn _) (inf_le_inf_left n sub)]
  calc T.rel S (T.aux_sym_9569 φ (T.o.pow ι)) = T.rel (T.aux_sym_9569 (-t) S) (T.aux_sym_9569 (-(t - φ)) (T.o.pow ι)) := by
        rw [← aux_eq_lem_9031 (-t) hS (aux_mem_lem_1114 φ), aux_eq_lem_722, show -t + φ = -(t - φ) by ring]
    _ ≤ T.rel (n ⊓ T.aux_sym_9569 (-t) (T.o.pow ι)) (T.aux_sym_9569 (-(t - φ)) (T.o.pow ι)) :=
        T.toAuxStruct318.aux_le_lem_5168 (le_inf le ((aux_sym_4375 (-t) hS aux_mem_lem_2553).2 ho)) _
    _ = _ := T.toAuxStruct318.aux_eq_lem_146 (by rw [inf_eq_right.2 (inf_le_inf_left n sub), inf_assoc, inf_eq_right.2 sub])

private theorem tendsto_nhds_lem_272 (hn : n ∈ T.L ι) :
    Tendsto (fun t => auxDef_9085 n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have key : ∀ t : ℝ, auxDef_9085 n (-t) + t * Fintype.card ι = -(T.rel (T.aux_sym_9569 t (T.o.pow ι)) n).toReal := fun t => by
    have hW := aux_mem_lem_1060 t (T.aux_sym_2712 ι)
    have e' : T.rel (T.aux_sym_9569 t (T.o.pow ι)) n = T.rel (T.aux_sym_9569 t (T.o.pow ι)) (n ⊓ T.aux_sym_9569 t (T.o.pow ι)) := by
      rw [← T.toAuxStruct318.fld_2898 _ n, inf_comm]
    rw [auxDef_9085, neg_neg, e', ennreal_eq_lem_20 hW (aux_mem_lem_2250 hn t) inf_le_right, ENNReal.toReal_ofReal (sub_nonneg.2 (aux_sym_8681 hW (aux_mem_lem_2250 hn t) inf_le_right)),
      card_eq_lem_172 t (T.aux_sym_2712 ι), T.toAuxStruct262.aux_eq_zero_lem_1065 ι]
    ring
  simpa [key] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_nhds_bot_mono' (T.tails n hn) fun _ => le_add_self)).neg

theorem integral_card_le_of_integrable_lem (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.aux_sym_9569 (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.aux_sym_3447 (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.aux_sym_3447 (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.toAuxStruct262.aux_sym_10069 n :=
  integral_le_of_integrable_tendsto_lem (V := auxDef_9085 n) (aux_mono_lem_42 hn)
    (fun _ => aux_sym_8681 hn (aux_mem_lem_2250 hn _) inf_le_left) hφ (Nat.cast_nonneg _) (tendsto_nhds_lem_272 hn)
    (fun _ _ h => aux_le_lem_3613 (ho _) (anti h) hφ.le) (fun t => aux_le_lem_9317 hn (hA t) (ho t) (le t) hφ.le) int

end aux_sym_4249.AuxNs3845
