module

public import Proofs.Finset.FinsetCardOption26

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429.aux_sym_348
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D aux_sym_9860 : Type} [Fintype D] [Fintype aux_sym_9860]

def aux_decl_34 (b : Bool) (p : Fin 5) (g : AuxStruct77 D aux_sym_9860) : AuxStruct77 D aux_sym_9860 :=
  let x := (g.1, g.2.2.1, g.2.1, g.2.2.2)
  let y := (g.2.2.1, g.2.1, g.1, g.2.2.2)
  cond b (![y, g, y, y, x] p) g
lemma aux_lem_27597 (b p) : Function.Involutive (aux_decl_34 (D := D) (aux_sym_9860 := aux_sym_9860) b p) := fun g => by
  cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool := ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
abbrev aux_sym_2916 := (ℕ × ℕ) × (Bool → ℕ)
def aux_sym_10091 (s : ℕ × ℕ) := min s.1 s.2 / 4
def aux_decl_142 (b : Bool) (s : aux_sym_2916) : Fin 5 → ℕ := ![aux_sym_10091 s.1 * 4, aux_sym_10091 s.1 * 4, s.2 (!b), s.1.1 - aux_sym_10091 s.1 * 4, s.1.2 - aux_sym_10091 s.1 * 4]
def auxDef_234 (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916) (b : Bool) (g : AuxStruct77 D aux_sym_9860) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else aux_decl_142 b (μ (aux_decl_34 b p g)) p : ℕ) : ℝ)
def aux_sym_4185 (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916) (b : Bool) : ℝ := ∑ g, auxDef_234 μ b g ^ 2
def opt (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916) : Bool := decide (aux_sym_4185 μ true < aux_sym_4185 μ false)
lemma aux_lem_5329 (s : ℕ × ℕ) : aux_sym_10091 s * 4 ≤ min s.1 s.2 := Nat.div_mul_le_self ..
lemma aux_le_lem_9541 (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916) (b : Bool) : aux_sym_4185 μ (opt μ) ≤ aux_sym_4185 μ b := by
  by_cases h : aux_sym_4185 μ true < aux_sym_4185 μ false <;> cases b <;> simp only [opt, h, decide_true, decide_false] <;> linarith

lemma aux_sym_527 {c J w s : ℝ} (aux_sym_5952 : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 + 17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  have h0 : 0 ≤ c := by linarith
  have a1 : (8 * c - J + w + s) ^ 2 ≤ (8 * c + w + s) ^ 2 - 12 * c * J := by
    nlinarith [mul_nonneg aux_sym_5952 (by linarith : 0 ≤ 4 * c + 2 * (w + s) - J)]
  have a2 : (3 * c + 5 * J) ^ 2 ≤ 12 * c ^ 2 + 64 * c * J := by
    nlinarith [mul_nonneg aux_sym_5952 (sub_nonneg.2 hc), mul_nonneg aux_sym_5952 h0]
  have a3 : 2 * (w * s) ≤ (w ^ 2 + s ^ 2) / 2 + 32 := by
    rcases h with h | h <;> nlinarith [sq_nonneg (w - 2 * s), sq_nonneg (s - 2 * w)]
  nlinarith [mul_nonneg h0 aux_sym_5952, mul_nonneg h0 hw, mul_nonneg h0 hs, sq_nonneg w, sq_nonneg s, sq_nonneg c]

lemma sum_le_lem_399 (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916) : 4 * aux_sym_4185 μ true ≤ ∑ g, 17 / 2 * ((aux_decl_142 true (μ g) 1 : ℝ) ^ 2 +
    ((aux_decl_142 true (μ g) 2 : ℝ) ^ 2 + 16 * (aux_decl_142 true (μ g) 3 : ℝ) ^ 2) + 16 * (aux_decl_142 true (μ g) 4 : ℝ) ^ 2) := by
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← (aux_lem_27597 true 2).bijective.sum_comp (fun g => _ + _),
    ← (aux_lem_27597 true 4).bijective.sum_comp (fun g => _ * _)]
  simp only [← sum_add_distrib, mul_sum, aux_sym_4185, auxDef_234]
  refine sum_le_sum fun g _ => ?_
  simp [Fin.sum_univ_five, sd, aux_decl_34]
  generalize (aux_decl_142 _ _ 1 : ℝ) = x, (aux_decl_142 _ _ 2 : ℝ) = y, (aux_decl_142 _ _ 3 : ℝ) = u, (aux_decl_142 _ _ 4 : ℝ) = v
  nlinarith [sq_nonneg (x - y), sq_nonneg (u - v),
    sq_nonneg (x - 16 * u), sq_nonneg (x - 16 * v), sq_nonneg (y - 16 * u), sq_nonneg (y - 16 * v)]

lemma aux_le_lem_10198 (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916) (h : ∀ g, ∃ J : ℕ, J ≤ aux_sym_10091 (μ g).1 ∧ (μ g).2 true + J = 8 * aux_sym_10091 (μ g).1 ∧
    (μ g).2 false = 3 * aux_sym_10091 (μ g).1 + 5 * J) : aux_sym_4185 μ (opt μ) / 1279 ≤
      (∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (AuxStruct77 D aux_sym_9860) := by
  have h2 : 316 * aux_sym_4185 μ false + 4 * aux_sym_4185 μ true ≤
      ∑ g, (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) := by
    refine (add_le_add_right (sum_le_lem_399 μ) _).trans ?_
    rw [aux_sym_4185, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    obtain ⟨J, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := h g
    have h_step_4620 : ((μ g).2 true : ℝ) = 8 * aux_sym_10091 (μ g).1 - J := by rw [eq_sub_iff_add_eq]; exact_mod_cast aux_sym_4350
    have aux_sym_5336 := aux_lem_5329 (μ g).1
    have aux_sym_5555 : min _ _ < aux_sym_10091 (μ g).1 * 4 + 4 := Nat.lt_div_mul_add (by omega)
    simp [auxDef_234, Fin.sum_univ_five, sd, aux_decl_34, aux_decl_142, h_step_4620, aux_sym_725]
    generalize aux_sym_10091 (μ g).1 = c, (μ g).1.1 = a, (μ g).1.2 = b at *
    obtain ⟨w, rfl⟩ : ∃ w, a = c * 4 + w := ⟨a - c * 4, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ w, b = c * 4 + w := ⟨b - c * 4, by omega⟩
    simp only [Nat.add_sub_cancel_left]; push_cast
    linarith [aux_sym_527 J.cast_nonneg (Nat.cast_le.2 aux_sym_7167) w.cast_nonneg s.cast_nonneg (by norm_cast; omega)]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h2
  have : (0 : ℝ) ≤ card (AuxStruct77 D aux_sym_9860) := by positivity
  linarith [aux_le_lem_9541 μ false, aux_le_lem_9541 μ true]

def aux_sym_10761 (s : aux_sym_2916) (f : ℕ) : aux_sym_2916 := (s.1, fun row => cond row (s.2 true) (s.2 false - 5 * f))

lemma aux_le_lem_3227 (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916) (f : AuxStruct77 D aux_sym_9860 → ℕ) (b g) :
    auxDef_234 μ b g ≤ auxDef_234 (fun g => aux_sym_10761 (μ g) (f g)) b g + 5 * f (aux_decl_34 b 2 g) := by
  unfold auxDef_234
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, aux_decl_142, aux_sym_10761] <;> omega
lemma aux_le_lem_5224 {δ a b : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have := mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ * a - b))
  have e : δ⁻¹ * (δ * a - b) ^ 2 = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2 := by field_simp; ring
  linarith
lemma card_sum_le_lem_75 {δ : ℝ} (hδ : 0 < δ) (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916) (f : AuxStruct77 D aux_sym_9860 → ℕ)
    (h : ∀ g, ∃ J : ℕ, J ≤ aux_sym_10091 (μ g).1 ∧ (μ g).2 true + J = 8 * aux_sym_10091 (μ g).1 ∧
      (μ g).2 false = 3 * aux_sym_10091 (μ g).1 + 5 * J + 5 * f g) : aux_sym_4185 μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (AuxStruct77 D aux_sym_9860)) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  obtain ⟨μ', hμ'⟩ : ∃ μ' : AuxStruct77 D aux_sym_9860 → aux_sym_2916, μ' = fun g => aux_sym_10761 (μ g) (f g) := ⟨_, rfl⟩
  have h1 := aux_le_lem_10198 μ' fun g => by
    obtain ⟨J, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := h g
    exact ⟨J, by simpa [hμ', aux_sym_10761] using aux_sym_7167, by simpa [hμ', aux_sym_10761] using aux_sym_4350, by simp [hμ', aux_sym_10761, aux_sym_725]⟩
  have h2 : aux_sym_4185 μ (opt μ') ≤ (1 + δ) * aux_sym_4185 μ' (opt μ') + (1 + δ⁻¹) * (25 * ∑ g, (f g : ℝ) ^ 2) := by
    rw [← (aux_lem_27597 (opt μ') 2).bijective.sum_comp fun g => (f g : ℝ) ^ 2]
    simp only [aux_sym_4185, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (hμ' ▸ aux_le_lem_3227 μ f _ g) 2) ((aux_le_lem_5224 hδ).trans (le_of_eq (by ring)))
  have h3 : 0 ≤ (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + δ)
  simp only [show ∀ g, (μ' g).1 = (μ g).1 from fun g => by rw [hμ']; rfl] at h4
  linarith [aux_le_lem_9541 μ (opt μ')]

end
end aux_sym_4249.AuxNs385.AuxNs429.aux_sym_348
