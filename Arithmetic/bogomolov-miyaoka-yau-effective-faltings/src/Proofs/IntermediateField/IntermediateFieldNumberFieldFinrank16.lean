import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomMem3

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val NumberField
open scoped Classical NNReal

theorem aux_lem_16191 (hp : AuxNs9.AuxNs1230) {K : Type} [Field K] [Algebra aux_sym_7787 K] {g n₀ n₁ N₀ m s r : ℕ}
    {X : Frame aux_sym_7787 K} {b : Fin s → aux_sym_7787} {e : ∀ w, Fin (dim g w) → K} {u : Fin r → Fin s → aux_sym_7787}
    {ε ε' A A' : ℝ} (h : numberFieldFinrankFinsetDef_5 g n₀ n₁ N₀ m X b e u ε A) (hε : ε ≤ ε') (hA : A ≤ A') :
    numberFieldFinrankFinsetDef_5 g n₀ n₁ N₀ m X b e u ε' A' := by
  intro f hf
  obtain ⟨Z, aux_sym_5944⟩ := h f hf
  refine ⟨Z, fun E _ _ _ T c q hh y l h_step_25909 hc hq hu hy hl hpd hinf hfin => ?_⟩
  have h0 : 0 ≤ hh := (aux_sym_6339 hp _).trans hq
  have hE : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  exact (aux_sym_5944 E T c q hh y l h_step_25909 hc hq hu hy hl hpd hinf hfin).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hA (mul_le_mul_of_nonneg_right hε h0)) hE))

theorem aux_lem_33166 : auxDef_5856 := by
  intro hp h_step_36781 h2 g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h0, h1, h_step_9548, A, hA⟩ := h2 g n hg
  obtain ⟨aux_sym_8442, h_step_55403, h_step_30459⟩ := h_step_36781 g ((N₀ + 1) ^ 2)
  refine ⟨n₀, n₁, N₀, max A₀ 0 + aux_sym_8442 * max A₀ 0 + 1, h0, h1, h_step_9548,
    fun m s n' p ε => aux_sym_8442 + A m s n' p (min ε 1), ?_⟩
  intro F K _ _ _ _ _ _ C h_step_18697
  obtain ⟨X, s, b, e, V, hS, hH, hM⟩ := hA F K C h_step_18697
  have h_step_8519 : 0 ≤ C.H + 1 := by have := aux_sym_6339 hp (fun m : C.G.support => C.G.coeff m); unfold AuxNs1909.H; linarith
  have hB : 0 ≤ max A₀ 0 := le_max_right _ _
  have hBA : A₀ ≤ max A₀ 0 + aux_sym_8442 * max A₀ 0 + 1 := by
    have := le_max_left A₀ 0; have := mul_nonneg h_step_55403 hB; linarith
  have hV : V ≤ aux_sym_8442 * (ht b + 1) := h_step_30459 K X s b V hS.branch ((aux_lem_19692 hS.card 1).2 _ le_rfl) hH
  have hb : ht b ≤ max A₀ 0 * (C.H + 1) :=
    hS.height.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_step_8519)
  have hF : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  obtain ⟨M, aux_sym_7333, h_step_7713, h_step_28705⟩ := hS.aux_sym_3679
  refine ⟨X, s, b, e, ⟨hS.branch, hS.card, hS.ne, hS.aux_sym_940, hS.rat,
    hS.height.trans (mul_le_mul_of_nonneg_right hBA h_step_8519),
    ⟨M, aux_sym_7333, h_step_7713.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBA h_step_8519) hF), h_step_28705⟩⟩,
    fun m hm r n' p u hu ε hε => ?_⟩
  have key : V + min ε 1 * (C.H + 1) + A m s n' p (min ε 1) ≤
      (max A₀ 0 + aux_sym_8442 * max A₀ 0 + 1) * (C.H + 1) + (aux_sym_8442 + A m s n' p (min ε 1)) := by
    have e1 := mul_le_mul_of_nonneg_left hb h_step_55403
    have e2 := mul_le_mul_of_nonneg_right (min_le_right ε 1) h_step_8519
    have aux_sym_7858 := mul_nonneg hB h_step_8519
    nlinarith
  exact aux_lem_16191 hp (hM m hm r n' p u hu (min ε 1) (lt_min hε one_pos)) (min_le_left _ _) key

end aux_sym_5167.AuxNs6225.AuxStruct29
