module
public import Proofs.Matrix.MatrixComplexExp6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

def auxDef_13946 (g : ℕ) : ℕ := g * (g + 1) / 2

def auxDef_8725 (g : ℕ) : ℕ := 2 * (g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1)

def auxDef_8532 (g : ℕ) : ℕ := 2 * (auxDef_13946 g + 1).factorial * (auxDef_13946 g + 1) * 2 ^ (auxDef_13946 g + 1)

def auxDef_565 (g D : ℕ) : ℕ := 1 + 4 * g * D ^ 2 + 48 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 6 * auxDef_8532 g

def aux_sym_10477 (g : ℕ) : ℕ := 2 * auxDef_565 g (auxDef_8725 g)

def AuxNs1631 (g : ℕ) (c δ : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ →
    ∀ (v : Fin g → ℤ), (∀ j, |v j| ≤ 1) → ∀ s : Multiset (Fin g), s.card ≤ 2 →
      ‖matrixComplexMultisetDef_4 s M τ (fun j => (v j : ℝ) / M) 0 -
          auxDef_3497 s (fun j => (v j : ℝ) / M) * aux_sym_8395 τ 0 fun j => (v j : ℝ) / M‖ ≤
        δ / M ^ 2 * ‖aux_sym_8395 τ 0 fun j => (v j : ℝ) / M‖

def matrixComplexNormDef_7 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ →
    ∀ (u b : Fin g → ℝ), (∀ j, |(M : ℝ) * u j| ≤ 1) →
      ‖aux_sym_8395 τ 0 u‖ / 2 ≤ ‖matrixComplexMultisetDef_4 0 M τ u fun j => (b j : ℂ)‖

def AuxNs3072 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ g' ≤ g, AuxNs1631 g' c (1 / auxDef_8532 g') M ∧ matrixComplexNormDef_7 g' c M

theorem AuxNs1503.aux_sym_19 {g : ℕ} {c c' : ℝ} (h : c' ≤ c) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1503 c τ) :
    AuxNs1503 c' τ := by
  obtain ⟨hS, hq, hd, ho⟩ := hτ
  refine ⟨hS, fun x => ?_, fun j => h.trans (hd j), fun i j => ?_⟩
  · have h0 : 0 ≤ ∑ j, (τ j j).im * x j ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg hS.2.diag_pos.le (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right h h0).trans (hq x)
  · exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (ho i j)

theorem AuxNs1631.mono {g M : ℕ} {c δ δ' : ℝ} (h : AuxNs1631 g c δ M) (hδ : δ ≤ δ') :
    AuxNs1631 g c δ' M := by
  intro τ hτ v aux_sym_6589 s hs
  refine (h τ hτ v aux_sym_6589 s hs).trans ?_
  gcongr

theorem AuxNs3072.mono {g g' M : ℕ} {c c' : ℝ} (h : AuxNs3072 g c M) (hg : g' ≤ g) (hc : c ≤ c') :
    AuxNs3072 g' c' M := by
  intro g'' h_step_55590
  obtain ⟨h₁, h₂⟩ := h g'' (h_step_55590.trans hg)
  exact ⟨fun τ hτ => h₁ τ (AuxNs1503.aux_sym_19 hc hτ), fun τ hτ => h₂ τ (AuxNs1503.aux_sym_19 hc hτ)⟩

theorem aux_le_lem_9677 (g : ℕ) : 2 ≤ auxDef_8532 g := by
  unfold auxDef_8532
  have h₁ := (auxDef_13946 g + 1).factorial_pos
  have h₂ : 0 < 2 ^ (auxDef_13946 g + 1) := by positivity
  have h₃ : 0 < auxDef_13946 g + 1 := Nat.succ_pos _
  calc 2 = 2 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr <;> omega

theorem card_option_eq_lem_5 (g : ℕ) : Fintype.card (Option (auxDef_8359 g)) = auxDef_13946 g + 1 := by
  rw [Fintype.card_option, auxDef_13946, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem aux_lt_lem_885 (g : ℕ) : 0 < auxDef_8725 g := by
  unfold auxDef_8725
  positivity

theorem aux_le_lem_5313 {g g' : ℕ} (h : g' ≤ g) : auxDef_8725 g' ≤ auxDef_8725 g := by
  unfold auxDef_8725
  have hb : 2 + 2 * g' ^ 2 * 2 ^ g' ≤ 2 + 2 * g ^ 2 * 2 ^ g := by
    have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) h
    gcongr
  have hp : (2 + 2 * g' ^ 2 * 2 ^ g') ^ g' ≤ (2 + 2 * g ^ 2 * 2 ^ g) ^ g :=
    (Nat.pow_le_pow_left hb g').trans (Nat.pow_le_pow_right (by positivity) h)
  have h4 := Nat.pow_le_pow_right (show 4 > 0 by norm_num) h
  gcongr

theorem aux_le_lem_3919 {g g' : ℕ} (h : g' ≤ g) : auxDef_8532 g' ≤ auxDef_8532 g := by
  have hs : auxDef_13946 g' + 1 ≤ auxDef_13946 g + 1 :=
    Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))) 1
  unfold auxDef_8532
  have h₁ := Nat.factorial_le hs
  have h₂ := Nat.pow_le_pow_right (show 2 > 0 by norm_num) hs
  gcongr

end aux_sym_5167.aux_sym_6953
