module

public import Proofs.Measure.MeasurableMeasureAlgHomDefs
public import Proofs.Measure.MeasureSubmoduleZmod
public import Proofs.Measure.MeasurePolyMatrixLe4
import Proofs.Topology.ZmodPrimeTendstoLe2
import Proofs.Measure.MeasureIntegralFilterEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10033
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {N : AuxNs5727 M} {y : M.F}

def auxDef_13127 (N : AuxNs5727 M) (y : M.F) (s : OnePoint (aux_sym_7932 p)) : M.F := aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 N.up y N.aux_sym_9054) s

variable (aux_sym_6054 : ∀ a, N.up.aux_decl_3 {a} = 0) (fix : auxDef_13127 N y (1 : aux_sym_7932 p) = y)
include aux_sym_6054 fix

theorem aux_sym_2126 (j i : ℕ) :
    AuxNs4561 (N.aux_sym_262 fun a => auxDef_8940 (aux_sym_7932 p) (-1) (-1) i (auxDef_820 p j a)) y y (i / (p : ℝ) ^ j) := fun β => by
  obtain ⟨G, -, fn, ge, lt⟩ := N.aux_lem_31239 (Fact.out : p.Prime).ne_zero j
  have compl := fun a => aux_sym_3844.aux_lem_12063 N.aux_sym_2786 (aux_sym_6054 a)
  have aux_sym_9148 : ∀ l : ℤ, G.aux_sym_117 l = N.aux_sym_9054.step (-(l / (p : ℝ) ^ j)) := fun l => by
    refine aux_sym_3844.aux_eq_lem_8229 ((lt l).trans_le (iSup₂_le fun b hb => N.aux_sym_9054.anti (le_of_lt hb))) ?_
    linarith [aux_sym_3844.aux_eq_lem_8074 (compl (l / (p : ℝ) ^ j)), aux_sym_3844.aux_eq_lem_8074 (ge l ▸ G.aux_lem_330 l)]
  let S : AuxNs1007.AuxNs2746 M := ⟨N.up, N.aux_sym_9054, y, G, 1 / p ^ j, compl, fun l => by rw [ge, mul_one_div],
    fun l => by rw [aux_sym_9148, mul_one_div]⟩
  have fixed : ∀ e, S.AuxNs177 (1, 1) ((p : ℝ≥0) ^ e) := fun e T => by
    have h := AuxNs6626.dist_le_lem_284 T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p : ℝ≥0) ^ e • y) ((p : ℝ≥0) ^ e • N.aux_sym_9054)
      (1 : aux_sym_7932 p)
    rwa [AuxNs6626.aux_eq_lem_1958, AuxNs6626.nnreal_lem_15, one_pow, show aux_sym_10283 p _ _ _ = y from fix] at h
  rw [← fn, ← mul_one_div]
  exact S.aux_sym_2126 p rfl aux_sym_6054 (v := (1, 1)) (by simp) fixed i β

private theorem aux_lem_9340 (D : ℕ) {t : (aux_sym_7932 p)ˣ} (ht : t ≠ 1) :
    aux_sym_7087 ((p : ℝ≥0) ^ D • auxDef_13127 N y ((t : aux_sym_7932 p) ^ p ^ D : aux_sym_7932 p)) (auxDef_4375 (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, -, fn, ge, lt⟩ := N.aux_lem_31239 hp D
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have step : ∀ (z : M.F) a, ((p : ℝ≥0) ^ D • z).step a = z.step (a / p ^ D) := fun z a => by
    rw [aux_sym_6440.aux_sym_10291 hΛ, NNReal.coe_pow, NNReal.coe_natCast]
  have anti : ∀ (z : M.F) {a a' : ℝ}, a ≤ a' → z.step (a' / p ^ D) ≤ z.step (a / p ^ D) := fun z _ _ h =>
    z.anti (div_le_div_of_nonneg_right h pos.le)
  have ceil : ∀ a : ℝ, (⌈a - 1⌉ : ℝ) ≤ a := fun a => by
    linarith [Int.ceil_lt_add_one (a - 1)]
  set b : M.F := ((p : ℝ≥0) ^ D • y).aux_decl_82 1 0 one_pos
  have h_step_13772 : ∀ a, b.step a = y.step (⌈a⌉ / p ^ D) := fun a => by simp [b, step]
  have low : ∀ n, AuxNs1007.AuxNs3274 (fun l : ℤ => b.step l) n (G.aux_sym_262 (auxDef_8940 (aux_sym_7932 p) (-1) (-1) n)) := fun n l => by
    simp only [h_step_13772, Int.ceil_intCast, fn]
    rw [Int.cast_sub, Int.cast_natCast, sub_div]
    exact aux_sym_2126 aux_sym_6054 fix D n _
  have fib : aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 (AuxNs6626.aux_sym_326 G) b (AuxNs6626.aux_sym_5988 G)) (t : aux_sym_7932 p) = aux_decl_795 (N.tor p D t)⁻¹ b :=
    AuxNs6626.aux_eq_lem_15029 G (fun a => by rw [h_step_13772, h_step_13772, Int.ceil_intCast]) low t.ne_zero
      (fun h => ht (Units.ext h)) (by rw [← map_inv, N.aux_eq_lem_13575, fn, Units.val_inv_eq_inv_val])
  rw [auxDef_13127, ← AuxNs6626.nnreal_lem_15]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine (AuxNs6626.aux_le_lem_4021 (a' := AuxNs6626.aux_sym_326 G) (b' := b) (c' := AuxNs6626.aux_sym_5988 G) (α := 1) (β := 1) (γ := 0)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ a).trans ?_
    · rw [step, AuxNs6626.aux_eq_lem_11730, ge]
      exact anti _ (ceil r)
    · rw [step, h_step_13772]
      exact anti _ (ceil r)
    · rw [step, AuxNs6626.aux_eq_lem_7691, lt, sub_zero]
      refine le_iSup₂_of_le (r / p ^ D) ?_ le_rfl
      rw [← neg_div, gt_iff_lt, div_lt_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.ceil_lt_add_one r]
    · rw [fib, aux_eq_lem_7525, aux_eq_lem_12919, h_step_13772, step]
      exact AuxStruct26.Sub.aux_le_lem_3456 _ (anti _ (le_trans (by linarith) (Int.le_ceil _)))
  · refine le_trans ?_ ((AuxNs6626.aux_le_lem_4021 (a := AuxNs6626.aux_sym_326 G) (b := b) (c := AuxNs6626.aux_sym_5988 G) (α := 0) (β := 0) (γ := 1)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ (a - 1)).trans (aux_sym_6440.anti _ (by linarith)))
    · rw [fib, aux_eq_lem_7525, aux_eq_lem_12919, h_step_13772, step]
      exact AuxStruct26.Sub.aux_le_lem_3456 _ (anti _ (ceil a))
    · rw [step, AuxNs6626.aux_eq_lem_11730, ge, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, h_step_13772, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, AuxNs6626.aux_eq_lem_7691, lt]
      refine iSup₂_le fun c hc => N.aux_sym_9054.anti (le_trans ?_ (le_of_lt hc))
      rw [← neg_div, div_le_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.le_ceil r]

theorem aux_lem_29711 (D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    aux_sym_7087 (auxDef_13127 N y ((t : aux_sym_7932 p) ^ p ^ D : aux_sym_7932 p)) (auxDef_4375 (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp := (Fact.out : p.Prime).pos
  rcases eq_or_ne t 1 with rfl | ht
  · rw [map_one, inv_one, map_one, one_smul, Units.val_one, one_pow, fix]
    exact aux_sym_7087.aux_sym_169 y (by positivity)
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have up : ∀ a : ℝ, a * p ^ D / ((p : ℝ≥0) ^ D : ℝ≥0) = a := fun a => by push_cast; field_simp
  have down : ∀ a : ℝ, a - 3 / (p : ℝ) ^ D ≤ (a * p ^ D - 2) / ((p : ℝ≥0) ^ D : ℝ≥0) := fun a => by
    rw [sub_div, up]
    push_cast
    gcongr
    norm_num
  obtain ⟨h₁, h₂⟩ := aux_lem_9340 aux_sym_6054 fix D ht
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := h₁ (a * p ^ D)
    rw [aux_eq_lem_12919, aux_sym_6440.aux_sym_10291 hΛ, aux_sym_6440.aux_sym_10291 hΛ, up] at this
    exact this.trans (AuxStruct26.Sub.aux_le_lem_3456 _ (y.anti (down a)))
  · have := h₂ (a * p ^ D)
    rw [aux_eq_lem_12919, aux_sym_6440.aux_sym_10291 hΛ, aux_sym_6440.aux_sym_10291 hΛ, up] at this
    exact this.trans (aux_sym_6440.anti _ (down a))

end aux_sym_4249.AuxNs4096
