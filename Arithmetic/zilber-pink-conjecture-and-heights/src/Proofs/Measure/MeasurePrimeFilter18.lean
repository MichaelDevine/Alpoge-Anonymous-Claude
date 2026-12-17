module

public import Proofs.Measure.MeasurableMeasureAlgHomDefs2
public import Proofs.Measure.MeasureSubmoduleZmod
public import Proofs.Measure.MeasurePolyMatrixLe9
import Proofs.Submodule.SubmoduleZmodPrimeLe
import Proofs.Measure.MeasureIntegralFilterMem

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
    AuxNs4561 (N.aux_sym_262 fun a => auxDef_8940 (aux_sym_7932 p) (-1) (-1) i (auxDef_820 p j a)) y y (i / (p : ℝ) ^ j) := by
  obtain ⟨G, -, aux_sym_875, aux_sym_1561, hlt⟩ := N.aux_lem_31239 (Fact.out : p.Prime).ne_zero j
  let S : AuxNs1007.AuxNs2746 M := ⟨N.up, N.aux_sym_9054, y, G, 1 / (p : ℝ) ^ j,
    fun a => aux_sym_3844.aux_lem_12063 N.aux_sym_2786 (aux_sym_6054 a), fun i => by rw [aux_sym_1561 i, mul_one_div], fun i => by
      rw [hlt i, mul_one_div]
      have c : IsCompl (N.up.step (i / (p : ℝ) ^ j)) (⨆ b > -(i / (p : ℝ) ^ j), N.aux_sym_9054.step b) :=
        N.aux_sym_2786.i_sup_mem_lem_5 _
      refine aux_sym_3844.aux_eq_lem_8229 (iSup₂_le fun b hb => N.aux_sym_9054.anti hb.le) ?_
      linarith [aux_sym_3844.aux_eq_lem_8074 c,
        aux_sym_3844.aux_eq_lem_8074 (aux_sym_3844.aux_lem_12063 N.aux_sym_2786 (aux_sym_6054 (i / (p : ℝ) ^ j)))]⟩
  rw [auxDef_13127] at fix
  intro β
  have h : (y.step β).linearMapDef_4 (G.aux_sym_262 (auxDef_8940 (aux_sym_7932 p) (-1) (-1) i)) ≤
      y.step (β - i * (1 / (p : ℝ) ^ j)) :=
    S.aux_sym_2126 p rfl aux_sym_6054 (v := (1, 1)) (by simp) (fun e T => by
      have := AuxNs6626.dist_le_lem_284 T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p : ℝ≥0) ^ e • y)
        ((p : ℝ≥0) ^ e • N.aux_sym_9054) (1 : aux_sym_7932 p)
      rwa [AuxNs6626.nnreal_lem_15, one_pow, fix, AuxNs6626.aux_eq_lem_1958 T] at this) i β
  rwa [aux_sym_875, mul_one_div] at h
private theorem aux_lem_9340 (D : ℕ) {t : (aux_sym_7932 p)ˣ} (ht : t ≠ 1) :
    aux_sym_7087 ((p : ℝ≥0) ^ D • auxDef_13127 N y ((t : aux_sym_7932 p) ^ p ^ D : aux_sym_7932 p))
      (auxDef_4375 (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h_step_25883 : (p : ℝ≥0) ^ D ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  have h_step_27211 : (((p : ℝ≥0) ^ D : ℝ≥0) : ℝ) = (p : ℝ) ^ D := by push_cast; rfl
  obtain ⟨G, -, aux_sym_875, aux_sym_1561, hlt⟩ := N.aux_lem_31239 hp D
  obtain ⟨b, hb⟩ : ∃ b : M.F, ∀ a, b.step a = ((p : ℝ≥0) ^ D • y).step ⌈a⌉ :=
    ⟨((p : ℝ≥0) ^ D • y).aux_decl_82 1 0 one_pos, fun a => by simp⟩
  have fib := AuxNs6626.aux_eq_lem_15029 G (b := b) (fun a => by rw [hb, hb, Int.ceil_intCast])
    (fun n l => by
      simp only [aux_sym_875, hb, Int.ceil_intCast, aux_sym_6440.aux_sym_10291 h_step_25883, h_step_27211]
      exact (aux_sym_2126 aux_sym_6054 fix D n _).trans_eq (congrArg _ (by push_cast; ring)))
    t.ne_zero (mt Units.val_eq_one.1 ht) (u := (N.tor p D t)⁻¹)
    (by rw [← map_inv, AuxNs5727.aux_eq_lem_13575, aux_sym_875]; simp)
  rw [auxDef_13127, ← AuxNs6626.nnreal_lem_15]
  refine ⟨fun r => ?_, fun r => ?_⟩ <;> rw [aux_eq_lem_12919]
  · refine (AuxNs6626.aux_le_lem_4021 (a' := AuxNs6626.aux_sym_326 G) (b' := b) (c' := AuxNs6626.aux_sym_5988 G)
      (α := 1) (β := 1) (γ := 0) (fun r => ?_) (fun r => ?_) (fun r => ?_) _ r).trans ?_
    · rw [aux_sym_6440.aux_sym_10291 h_step_25883, AuxNs6626.aux_eq_lem_11730, aux_sym_1561, h_step_27211]
      exact N.up.anti (by gcongr; linarith [Int.ceil_lt_add_one (r - 1)])
    · rw [hb]
      exact aux_sym_6440.anti _ (by linarith [Int.ceil_lt_add_one (r - 1)])
    · rw [aux_sym_6440.aux_sym_10291 h_step_25883, AuxNs6626.aux_eq_lem_7691, hlt, sub_zero, h_step_27211]
      exact le_iSup₂_of_le (r / (p : ℝ) ^ D)
        (by rw [← neg_div]; gcongr; push_cast; linarith [Int.ceil_lt_add_one r]) le_rfl
    · rw [fib, aux_eq_lem_7525, hb]
      exact AuxStruct26.Sub.aux_le_lem_3456 _ (aux_sym_6440.anti _ (by linarith [Int.le_ceil (r - (1 + 1 + 0))]))
  · refine le_trans ?_ ((AuxNs6626.aux_le_lem_4021 (a := AuxNs6626.aux_sym_326 G) (b := b)
      (c := AuxNs6626.aux_sym_5988 G) (α := 0) (β := 0) (γ := 1) (fun r => ?_) (fun r => ?_) (fun r => ?_)
      _ (r - 1)).trans (aux_sym_6440.anti _ (by linarith)))
    · rw [fib, aux_eq_lem_7525, hb]
      exact AuxStruct26.Sub.aux_le_lem_3456 _ (aux_sym_6440.anti _ (by linarith [Int.ceil_lt_add_one (r - 1)]))
    · rw [aux_sym_6440.aux_sym_10291 h_step_25883, AuxNs6626.aux_eq_lem_11730, aux_sym_1561, h_step_27211, sub_zero]
      exact N.up.anti (by gcongr; exact Int.le_ceil r)
    · rw [hb, sub_zero]
      exact aux_sym_6440.anti _ (Int.le_ceil r)
    · rw [aux_sym_6440.aux_sym_10291 h_step_25883, AuxNs6626.aux_eq_lem_7691, hlt, h_step_27211]
      exact iSup₂_le fun c hc => N.aux_sym_9054.anti
        (le_trans (by rw [← neg_div]; gcongr; push_cast; linarith [Int.le_ceil r]) hc.le)
theorem aux_lem_29711 (D : ℕ) (t : (aux_sym_7932 p)ˣ) :
    aux_sym_7087 (auxDef_13127 N y ((t : aux_sym_7932 p) ^ p ^ D : aux_sym_7932 p)) (auxDef_4375 (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rcases eq_or_ne t 1 with rfl | ht
  · simp only [Units.val_one, one_pow, map_one, inv_one, one_smul, fix]
    exact aux_sym_7087.aux_sym_169 y (by positivity)
  have h_step_25883 : (p : ℝ≥0) ^ D ≠ 0 := by exact_mod_cast hp
  have h := aux_lem_9340 aux_sym_6054 fix D ht
  refine aux_sym_7087.mono (c := 2 / (p : ℝ) ^ D) ⟨fun a => ?_, fun a => ?_⟩ (by gcongr; norm_num)
  on_goal 1 => have := h.1 (a * p ^ D)
  on_goal 2 => have := h.2 (a * p ^ D)
  all_goals simpa only [aux_eq_lem_12919, aux_sym_6440.aux_sym_10291 h_step_25883, NNReal.coe_pow, NNReal.coe_natCast, sub_div,
    mul_div_cancel_right₀ _ hp] using this
end aux_sym_4249.AuxNs4096
