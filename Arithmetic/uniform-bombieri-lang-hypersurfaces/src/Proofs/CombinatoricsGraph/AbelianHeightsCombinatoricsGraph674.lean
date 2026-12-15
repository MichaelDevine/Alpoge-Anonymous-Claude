module
public import Proofs.CombinatoricsGraph.AbelianHeightsMatrix738

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

def combinatoricsGraphDef_674 (g : ℕ) : ℕ := g * (g + 1) / 2

def combinatoricsGraphDef_442 (g : ℕ) : ℕ := 2 * (g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1)

def combinatoricsGraphDef_428 (g : ℕ) : ℕ := 2 * (combinatoricsGraphDef_674 g + 1).factorial * (combinatoricsGraphDef_674 g + 1) * 2 ^ (combinatoricsGraphDef_674 g + 1)

def combinatoricsGraphDef_54 (g D : ℕ) : ℕ := 1 + 4 * g * D ^ 2 + 48 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 6 * combinatoricsGraphDef_428 g

def combinatoricsGraphDef_658 (g : ℕ) : ℕ := 2 * combinatoricsGraphDef_54 g (combinatoricsGraphDef_442 g)

def CombinatoricsGraphNs220 (g : ℕ) (c δ : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ →
    ∀ (v : Fin g → ℤ), (∀ j, |v j| ≤ 1) → ∀ s : Multiset (Fin g), s.card ≤ 2 →
      ‖matrixDef_814 s M τ (fun j => (v j : ℝ) / M) 0 -
          matrixDef_272 s (fun j => (v j : ℝ) / M) * matrixDef_738 τ 0 fun j => (v j : ℝ) / M‖ ≤
        δ / M ^ 2 * ‖matrixDef_738 τ 0 fun j => (v j : ℝ) / M‖

def IsMatrixNormAbsLePred2 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ →
    ∀ (u b : Fin g → ℝ), (∀ j, |(M : ℝ) * u j| ≤ 1) →
      ‖matrixDef_738 τ 0 u‖ / 2 ≤ ‖matrixDef_814 0 M τ u fun j => (b j : ℂ)‖

def CombinatoricsGraphNs476 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ g' ≤ g, CombinatoricsGraphNs220 g' c (1 / combinatoricsGraphDef_428 g') M ∧ IsMatrixNormAbsLePred2 g' c M

theorem CombinatoricsGraphNs200.norm_sum_le_lem {g : ℕ} {c c' : ℝ} (h : c' ≤ c) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : CombinatoricsGraphNs200 c τ) :
    CombinatoricsGraphNs200 c' τ := by
  obtain ⟨hS, hq, hd, ho⟩ := hτ
  refine ⟨hS, fun x => ?_, fun j => h.trans (hd j), fun i j => ?_⟩
  · have h0 : 0 ≤ ∑ j, (τ j j).im * x j ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg hS.2.diag_pos.le (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right h h0).trans (hq x)
  · exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (ho i j)

theorem CombinatoricsGraphNs220.mono {g M : ℕ} {c δ δ' : ℝ} (h : CombinatoricsGraphNs220 g c δ M) (hδ : δ ≤ δ') :
    CombinatoricsGraphNs220 g c δ' M := by
  intro τ hτ v core_arithmetic_eq_lem_15176 s hs
  refine (h τ hτ v core_arithmetic_eq_lem_15176 s hs).trans ?_
  gcongr

theorem CombinatoricsGraphNs476.mono {g g' M : ℕ} {c c' : ℝ} (h : CombinatoricsGraphNs476 g c M) (hg : g' ≤ g) (hc : c ≤ c') :
    CombinatoricsGraphNs476 g' c' M := by
  intro g'' h_step_hyp_62804
  obtain ⟨h₁, h₂⟩ := h g'' (h_step_hyp_62804.trans hg)
  exact ⟨fun τ hτ => h₁ τ (CombinatoricsGraphNs200.norm_sum_le_lem hc hτ), fun τ hτ => h₂ τ (CombinatoricsGraphNs200.norm_sum_le_lem hc hτ)⟩

theorem combinatorics_graph_le_lem_2850 (g : ℕ) : 2 ≤ combinatoricsGraphDef_428 g := by
  unfold combinatoricsGraphDef_428
  have h₁ := (combinatoricsGraphDef_674 g + 1).factorial_pos
  have h₂ : 0 < 2 ^ (combinatoricsGraphDef_674 g + 1) := by positivity
  have h₃ : 0 < combinatoricsGraphDef_674 g + 1 := Nat.succ_pos _
  calc 2 = 2 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr <;> omega

theorem card_eq_lem_348 (g : ℕ) : Fintype.card (Option (matrixDef_580 g)) = combinatoricsGraphDef_674 g + 1 := by
  rw [Fintype.card_option, combinatoricsGraphDef_674, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem combinatorics_graph_le_lem_2084 (g : ℕ) : 0 < combinatoricsGraphDef_442 g := by
  unfold combinatoricsGraphDef_442
  positivity

theorem combinatorics_graph_le_lem_1544 {g g' : ℕ} (h : g' ≤ g) : combinatoricsGraphDef_442 g' ≤ combinatoricsGraphDef_442 g := by
  unfold combinatoricsGraphDef_442
  have hb : 2 + 2 * g' ^ 2 * 2 ^ g' ≤ 2 + 2 * g ^ 2 * 2 ^ g := by
    have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) h
    gcongr
  have hp : (2 + 2 * g' ^ 2 * 2 ^ g') ^ g' ≤ (2 + 2 * g ^ 2 * 2 ^ g) ^ g :=
    (Nat.pow_le_pow_left hb g').trans (Nat.pow_le_pow_right (by positivity) h)
  have h4 := Nat.pow_le_pow_right (show 4 > 0 by norm_num) h
  gcongr

theorem combinatorics_graph_le_lem_1116 {g g' : ℕ} (h : g' ≤ g) : combinatoricsGraphDef_428 g' ≤ combinatoricsGraphDef_428 g := by
  have hs : combinatoricsGraphDef_674 g' + 1 ≤ combinatoricsGraphDef_674 g + 1 :=
    Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))) 1
  unfold combinatoricsGraphDef_428
  have h₁ := Nat.factorial_le hs
  have h₂ := Nat.pow_le_pow_right (show 2 > 0 by norm_num) hs
  gcongr

end Arithmetic2.AbelianHeights
