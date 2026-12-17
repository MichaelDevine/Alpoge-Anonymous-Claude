module

public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasurableMeasureSubmodule5
public import Proofs.Measure.MeasurePrimeFilter18
public import Proofs.Submodule.SubmoduleZmodPrimeLe
public import Proofs.Polynomial.PolySubmoduleLinearMapEq5
public import Proofs.Measure.MeasureIntegralPolyNeZero2
public import Proofs.Measure.MeasureIntegrablePoly4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MeasurePrimeNs5
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {N : AuxNs5727 M}

theorem aux_lem_7669 (aux_sym_6054 : ∀ a, N.up.aux_decl_3 {a} = 0) {y : M.F}
    (h : ∀ j i : ℕ, AuxNs4561 (N.aux_sym_262 fun a => auxDef_8940 (aux_sym_7932 p) (-1) (-1) i (auxDef_820 p j a)) y y (i / (p : ℝ) ^ j))
    (D : ℕ) (t : (aux_sym_7932 p)ˣ) (ht : (t : aux_sym_7932 p) ^ p ^ D ≠ 1) :
    aux_sym_4249.AuxNs4096.aux_sym_7087 (auxDef_13127 N y ((t : aux_sym_7932 p) ^ p ^ D : aux_sym_7932 p)) (auxDef_4375 (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set Λ : ℝ≥0 := (p : ℝ≥0) ^ D with hΛ
  have h_step_24673 : Λ ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  have h_step_47222 : (Λ : ℝ) = (p : ℝ) ^ D := by rw [hΛ]; push_cast; rfl
  have h_step_53572 : (0 : ℝ) < Λ := by rw [h_step_47222]; exact pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hp) D
  obtain ⟨G, -, aux_sym_875, aux_sym_1561, hlt⟩ := N.aux_lem_31239 hp D
  set b : M.F := AuxNs3080.auxDef_5823 0 (Λ • y) with h_step_48490
  have hb : ∀ a, b.step a = (Λ • y).step (⌈a⌉ : ℤ) := fun a => by
    rw [h_step_48490, AuxNs3080.aux_eq_lem_2038, sub_zero]
  have hint : ∀ a, b.step a = b.step (⌈a⌉ : ℤ) := fun a => by rw [hb, hb, Int.ceil_intCast]
  have hsy : ∀ a, (Λ • y).step a = y.step (a / Λ) := fun a => aux_sym_6440.aux_sym_10291 h_step_24673 y a
  have low : ∀ n, AuxNs1007.AuxNs3274 (fun l : ℤ => b.step l) n (G.aux_sym_262 (auxDef_8940 (aux_sym_7932 p) (-1) (-1) n)) := by
    intro n l
    show (b.step (l : ℝ)).linearMapDef_4 (G.aux_sym_262 (auxDef_8940 (aux_sym_7932 p) (-1) (-1) n)) ≤ b.step ((l - n : ℤ) : ℝ)
    rw [aux_sym_875, hb, hb, Int.ceil_intCast, Int.ceil_intCast, hsy, hsy]
    have e : (((l - n : ℤ) : ℝ) / Λ) = (l : ℝ) / Λ - n / (p : ℝ) ^ D := by
      rw [← h_step_47222]; push_cast; field_simp
    rw [e]
    exact h D n ((l : ℝ) / Λ)
  have aux_sym_9449 : (t : aux_sym_7932 p) ≠ 0 := t.ne_zero
  have aux_sym_799 : (t : aux_sym_7932 p) ≠ 1 := fun h1 => ht (by rw [h1, one_pow])
  have hu : ((N.tor p D t)⁻¹).1 = G.aux_sym_262 fun H => (t : aux_sym_7932 p)⁻¹ ^ H := by
    rw [aux_sym_875, ← map_inv, AuxNs5727.aux_eq_lem_13575]
    simp only [Units.val_inv_eq_inv_val]
  have h_step_23817 := AuxNs6626.aux_eq_lem_15029 G hint low aux_sym_9449 aux_sym_799 hu
  have aux_sym_4595 := AuxNs6626.nnreal_lem_15 N.up y N.aux_sym_9054 D (t : aux_sym_7932 p)
  have aux_sym_7533 : ∀ r, (Λ • N.up).step r ≤ (AuxNs6626.aux_sym_326 G).step (r - 1) := fun r => by
    rw [AuxNs6626.aux_eq_lem_11730, aux_sym_1561, aux_sym_6440.aux_sym_10291 h_step_24673, ← h_step_47222]
    refine N.up.anti (div_le_div_of_nonneg_right ?_ h_step_53572.le)
    have := Int.ceil_lt_add_one (r - 1)
    linarith
  have aux_sym_8093 : ∀ r, (AuxNs6626.aux_sym_326 G).step r ≤ (Λ • N.up).step (r - 0) := fun r => by
    rw [AuxNs6626.aux_eq_lem_11730, aux_sym_1561, aux_sym_6440.aux_sym_10291 h_step_24673, ← h_step_47222, sub_zero]
    exact N.up.anti (div_le_div_of_nonneg_right (Int.le_ceil r) h_step_53572.le)
  have aux_sym_8697 : ∀ r, (Λ • N.aux_sym_9054).step r ≤ (AuxNs6626.aux_sym_5988 G).step (r - 0) := fun r => by
    rw [AuxNs6626.aux_eq_lem_7691, hlt, aux_sym_6440.aux_sym_10291 h_step_24673, sub_zero]
    refine le_iSup₂_of_le (f := fun b (_ : b > -((((1 - ⌈r⌉ : ℤ)) : ℝ) / (p : ℝ) ^ D)) => N.aux_sym_9054.step b) (r / Λ) ?_ le_rfl
    rw [← h_step_47222, gt_iff_lt, ← neg_div, div_lt_div_iff_of_pos_right h_step_53572]
    have := Int.ceil_lt_add_one r
    push_cast
    linarith
  have aux_sym_5037 : ∀ r, (AuxNs6626.aux_sym_5988 G).step r ≤ (Λ • N.aux_sym_9054).step (r - 1) := fun r => by
    rw [AuxNs6626.aux_eq_lem_7691, hlt, aux_sym_6440.aux_sym_10291 h_step_24673]
    refine iSup₂_le fun c hc => N.aux_sym_9054.anti ?_
    rw [← h_step_47222, gt_iff_lt, ← neg_div] at hc
    have h2 : (r - 1) / Λ ≤ -(((1 - ⌈r⌉ : ℤ)) : ℝ) / Λ := by
      refine div_le_div_of_nonneg_right ?_ h_step_53572.le
      have := Int.le_ceil r
      push_cast
      linarith
    linarith
  have aux_sym_2778 : ∀ r, (Λ • y).step r ≤ b.step (r - 1) := fun r => by
    rw [hb]
    refine (Λ • y).anti ?_
    have := Int.ceil_lt_add_one (r - 1)
    linarith
  have aux_sym_3129 : ∀ r, b.step r ≤ (Λ • y).step (r - 0) := fun r => by
    rw [hb, sub_zero]
    exact (Λ • y).anti (Int.le_ceil r)
  have aux_sym_5369 := AuxNs6626.aux_le_lem_4021 aux_sym_7533 aux_sym_2778 aux_sym_8697 ((t : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))
  have aux_sym_4354 := AuxNs6626.aux_le_lem_4021 aux_sym_8093 aux_sym_3129 aux_sym_5037 ((t : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))
  rw [aux_sym_4595, h_step_23817] at aux_sym_5369 aux_sym_4354
  have hW : ∀ a, (auxDef_13127 N y ((t : aux_sym_7932 p) ^ p ^ D : aux_sym_7932 p)).step a =
      ((Λ : ℝ≥0) • aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 N.up y N.aux_sym_9054) ((t : aux_sym_7932 p) ^ p ^ D : aux_sym_7932 p)).step (Λ * a) := by
    intro a
    rw [aux_sym_6440.aux_sym_10291 h_step_24673, mul_div_cancel_left₀ _ h_step_53572.ne']
    rfl
  have hV : ∀ a, (auxDef_4375 (N.tor p D t)⁻¹ • y).step a = ((Λ • y).step (Λ * a)).linearMapDef_4 ((N.tor p D t)⁻¹).1 := by
    intro a
    rw [aux_eq_lem_12919, hsy, mul_div_cancel_left₀ _ h_step_53572.ne']
  have h3 : (3 : ℝ) / (p : ℝ) ^ D = 3 / Λ := by rw [h_step_47222]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [hW, hV, h3]
    refine (aux_sym_5369 (Λ * a)).trans ?_
    rw [aux_eq_lem_7525]
    refine (AuxStruct26.Sub.aux_le_lem_3456 _ (aux_sym_3129 _)).trans (AuxStruct26.Sub.aux_le_lem_3456 _ ((Λ • y).anti ?_))
    have : (Λ : ℝ) * (a - 3 / Λ) = Λ * a - 3 := by field_simp
    rw [this]
    linarith
  · rw [hW, hV, h3]
    refine (AuxStruct26.Sub.aux_le_lem_3456 _ (aux_sym_2778 _)).trans ?_
    rw [← aux_eq_lem_7525]
    refine (aux_sym_4354 (Λ * a - 1)).trans (aux_sym_6440.anti _ ?_)
    have : (Λ : ℝ) * (a - 3 / Λ) = Λ * a - 3 := by field_simp
    rw [this]
    linarith

