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
lemma aux_lem_27597 (b p) : Function.Involutive (aux_decl_34 (D := D) (aux_sym_9860 := aux_sym_9860) b p) := by
  intro g; cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool :=
  ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
abbrev aux_sym_2916 := (ℕ × ℕ) × (Bool → ℕ)
def aux_sym_10091 (s : ℕ × ℕ) := min s.1 s.2 / 4
def aux_decl_142 (b : Bool) (s : aux_sym_2916) : Fin 5 → ℕ :=
  ![aux_sym_10091 s.1 * 4, aux_sym_10091 s.1 * 4, s.2 (!b), s.1.1 - aux_sym_10091 s.1 * 4, s.1.2 - aux_sym_10091 s.1 * 4]
def auxDef_234 (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916) (b : Bool) (g : AuxStruct77 D aux_sym_9860) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else aux_decl_142 b (μ (aux_decl_34 b p g)) p : ℕ) : ℝ)
def aux_sym_4185 (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916) (b : Bool) : ℝ := ∑ g, auxDef_234 μ b g ^ 2
def opt (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916) : Bool := decide (aux_sym_4185 μ true < aux_sym_4185 μ false)
lemma aux_lem_5329 (s : ℕ × ℕ) : aux_sym_10091 s * 4 ≤ min s.1 s.2 := by
  exact Nat.div_mul_le_self _ _
lemma aux_le_lem_9541 (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916) (b : Bool) : aux_sym_4185 μ (opt μ) ≤ aux_sym_4185 μ b := by
  by_cases h : aux_sym_4185 μ true < aux_sym_4185 μ false <;> cases b <;> simp [opt, h] <;> linarith
lemma aux_sym_527 {c J w s : ℝ} (aux_sym_5952 : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 +
      17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  rcases h with h | h <;>
    nlinarith [mul_nonneg aux_sym_5952 (sub_nonneg.2 hc), mul_nonneg aux_sym_5952 hw, mul_nonneg aux_sym_5952 hs,
    mul_nonneg (aux_sym_5952.trans hc) aux_sym_5952, mul_nonneg (aux_sym_5952.trans hc) hw, mul_nonneg (aux_sym_5952.trans hc) hs,
    mul_nonneg (sub_nonneg.2 h) hw, mul_nonneg (sub_nonneg.2 h) hs, sq_nonneg (w - 8),
    sq_nonneg (s - 8),
    sq_nonneg c, sq_nonneg w, sq_nonneg s]
lemma sum_le_lem_399 (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916) :
    4 * aux_sym_4185 μ true ≤ ∑ g, 17 / 2 * ((aux_decl_142 true (μ g) 1 : ℝ) ^ 2 +
      ((aux_decl_142 true (μ g) 2 : ℝ) ^ 2 + 16 * (aux_decl_142 true (μ g) 3 : ℝ) ^ 2) +
      16 * (aux_decl_142 true (μ g) 4 : ℝ) ^ 2) := by
  have cs (a b c d x : ℝ) (h : x = a + b + c + d) :
      4 * x ^ 2 ≤ 17 / 2 * (a ^ 2 + b ^ 2 + 16 * c ^ 2 + 16 * d ^ 2) := by
    subst h
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - 16 * c), sq_nonneg (a - 16 * d),
      sq_nonneg (b - 16 * c), sq_nonneg (b - 16 * d), sq_nonneg (c - d)]
  rw [aux_sym_4185, Finset.mul_sum]
  refine (Finset.sum_le_sum fun g _ => cs (aux_decl_142 true (μ g) 1) (aux_decl_142 true (μ (aux_decl_34 true 2 g)) 2)
    (aux_decl_142 true (μ (aux_decl_34 true 3 g)) 3) (aux_decl_142 true (μ (aux_decl_34 true 4 g)) 4) _ ?_).trans_eq ?_
  · simp [auxDef_234, Fin.sum_univ_five, sd, aux_decl_34]
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc,
      fun p => (aux_lem_27597 (D := D) (aux_sym_9860 := aux_sym_9860) true p).bijective.sum_comp
        fun g => (aux_decl_142 true (μ g) p : ℝ) ^ 2]
lemma aux_le_lem_10198 (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916)
    (h : ∀ g, ∃ J : ℕ, J ≤ aux_sym_10091 (μ g).1 ∧ (μ g).2 true + J = 8 * aux_sym_10091 (μ g).1 ∧
    (μ g).2 false = 3 * aux_sym_10091 (μ g).1 + 5 * J) : aux_sym_4185 μ (opt μ) / 1279 ≤
      (∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (AuxStruct77 D aux_sym_9860) := by
  have aux_sym_5555 : 316 * aux_sym_4185 μ false + 4 * aux_sym_4185 μ true ≤
      ∑ g, (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) := by
    refine (add_le_add le_rfl (sum_le_lem_399 μ)).trans ?_
    rw [aux_sym_4185, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    obtain ⟨J, aux_sym_5952, h1, h2⟩ := h g
    have := aux_sym_527 (c := aux_sym_10091 (μ g).1) (J := J) (w := ((μ g).1.1 - aux_sym_10091 (μ g).1 * 4 : ℕ))
      (s := ((μ g).1.2 - aux_sym_10091 (μ g).1 * 4 : ℕ)) (by positivity) (by exact_mod_cast aux_sym_5952) (by positivity)
      (by positivity) (by unfold aux_sym_10091; norm_cast; omega)
    simp [auxDef_234, Fin.sum_univ_five, sd, aux_decl_142, aux_decl_34, h2, show (μ g).2 true = 8 * aux_sym_10091 (μ g).1 - J by omega,
      Nat.cast_sub (by omega : J ≤ 8 * aux_sym_10091 (μ g).1),
      Nat.cast_sub ((aux_lem_5329 (μ g).1).trans (min_le_left _ _)),
      Nat.cast_sub ((aux_lem_5329 (μ g).1).trans (min_le_right _ _))] at this ⊢
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at aux_sym_5555
  linarith [aux_le_lem_9541 μ true, aux_le_lem_9541 μ false, (by positivity : (0 : ℝ) ≤ card (AuxStruct77 D aux_sym_9860))]
def aux_sym_10761 (s : aux_sym_2916) (f : ℕ) : aux_sym_2916 := (s.1, fun row => cond row (s.2 true) (s.2 false - 5 * f))

lemma aux_le_lem_3227 (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916) (f : AuxStruct77 D aux_sym_9860 → ℕ) (b g) :
    auxDef_234 μ b g ≤ auxDef_234 (fun g => aux_sym_10761 (μ g) (f g)) b g + 5 * f (aux_decl_34 b 2 g) := by
  unfold auxDef_234
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, aux_decl_142, aux_sym_10761] <;> omega
lemma aux_le_lem_5224 {δ a b : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  nlinarith [mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ * a - b)), (by
    linear_combination (δ * a ^ 2 - 2 * a * b) * inv_mul_cancel₀ hδ.ne' :
      δ⁻¹ * (δ * a - b) ^ 2 = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2)]
lemma card_sum_le_lem_75 {δ : ℝ} (hδ : 0 < δ) (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916) (f : AuxStruct77 D aux_sym_9860 → ℕ)
    (h : ∀ g, ∃ J : ℕ, J ≤ aux_sym_10091 (μ g).1 ∧ (μ g).2 true + J = 8 * aux_sym_10091 (μ g).1 ∧
      (μ g).2 false = 3 * aux_sym_10091 (μ g).1 + 5 * J + 5 * f g) : aux_sym_4185 μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (AuxStruct77 D aux_sym_9860)) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  have aux_sym_5336 := aux_le_lem_10198 (fun g => aux_sym_10761 (μ g) (f g)) fun g => by
    obtain ⟨J, h1, h2, h3⟩ := h g
    exact ⟨J, h1, h2, by simp only [aux_sym_10761, cond_false]; omega⟩
  have aux_sym_5555 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (aux_le_lem_3227 μ f (opt fun g => aux_sym_10761 (μ g) (f g)) g) 2).trans
    (aux_le_lem_5224 hδ)
  have aux_sym_3657 := aux_le_lem_9541 μ (opt fun g => aux_sym_10761 (μ g) (f g))
  simp only [aux_sym_4185, aux_sym_10761, Finset.sum_add_distrib, ← Finset.mul_sum, mul_pow,
    fun b => (aux_lem_27597 (D := D) (aux_sym_9860 := aux_sym_9860) b 2).bijective.sum_comp fun g => (f g : ℝ) ^ 2]
    at aux_sym_5336 aux_sym_5555 aux_sym_3657 ⊢
  nlinarith [aux_sym_5555, mul_le_mul_of_nonneg_left aux_sym_5336 (by linarith : (0 : ℝ) ≤ 1 + δ),
    mul_nonneg (by linarith [inv_pos.2 hδ] : (0 : ℝ) ≤ 1 + δ⁻¹)
      (by positivity : (0 : ℝ) ≤ ∑ g, (f g : ℝ) ^ 2)]
end
end aux_sym_4249.AuxNs385.AuxNs429.aux_sym_348
