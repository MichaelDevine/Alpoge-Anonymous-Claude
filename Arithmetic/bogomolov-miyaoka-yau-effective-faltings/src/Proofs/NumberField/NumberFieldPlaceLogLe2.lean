import Proofs.Galois.GaloisNumberFieldPlace3
import Proofs.General.AuxLeLemmas21

open NumberField Module aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs84

variable {g n r r' : ℕ} {ε ε' B B' : ℝ}

private theorem aux_lem_7618 (aux_sym_10018 : aux_sym_279.numberFieldPlaceAlgHomDef_4) (F : Type) [Field F] [NumberField F] (S : Set (FinitePlace F))
    (d : ℕ) (hε : ε ≤ ε') (hB : B ≤ B') : d * ((1 + ε) * (primeSum_2 S + Real.log |(discr F : ℝ)|) + B) ≤
      d * ((1 + ε') * (primeSum_2 S + Real.log |(discr F : ℝ)|) + B') := by
  have p := (aux_sym_10018.1 F S S).1
  have q : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem aux_lem_9800 (aux_sym_10018 : aux_sym_279.numberFieldPlaceAlgHomDef_4) (h : MarkedHeightAt2 g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : MarkedHeightAt2 g n r' ε' B' := fun F _ _ hF A χ S hA hχ hS => by
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A χ S hA hχ hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans (aux_lem_7618 aux_sym_10018 F S _ hε hB)⟩

theorem aux_lem_2319 (aux_sym_10018 : aux_sym_279.numberFieldPlaceAlgHomDef_4) (h : DivisorHeightAt2 g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : DivisorHeightAt2 g n r' ε' B' := fun F _ _ hF A I S hA h₀ hI hn hS => by
  obtain ⟨E, _, _, _, χ, μ, ν, a, b, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A I S hA h₀ hI hn hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, χ, μ, ν, a, b, h₁, h₂, h₃,
    h₄.trans (aux_lem_7618 aux_sym_10018 F S _ hε hB)⟩

theorem aux_lem_29115 (aux_sym_10018 : aux_sym_279.numberFieldPlaceAlgHomDef_4) (aux_sym_9318 : AuxNs6438) {G G' : ℕ → ℕ} (hL : Lift G G')
    (h : ∀ s g n : ℕ, 0 < g → g + n ≤ s → MarkedHeightAt2 g n s (1 / (s + 1)) (G s)) : PairHeightWith2 G' := by
  intro s g n pos le
  have hG := hL.1
  refine ⟨aux_lem_9800 aux_sym_10018 (h s g n pos le) le_rfl le_rfl (Nat.cast_le.2 (hL.le (i := 1) le_rfl (by norm_num))), ?_⟩
  have a : s ≤ s * n.factorial := Nat.le_mul_of_pos_right s n.factorial_pos
  have b : s * n.factorial ≤ G^[2] s :=
    hG.aux_sym_351 (hG.aux_sym_582 1 s) (hG.aux_le_lem_55 (i := 0) (le_trans (Nat.le_add_left n g) le))
  have c : G (s * n.factorial) + (s * n.factorial + s * n.factorial) ≤ G' s :=
    hL.le (hG.aux_sym_266 (hG.aux_le_lem_6 b) (hG.aux_sym_266 b b)) (by norm_num)
  refine aux_lem_2319 aux_sym_10018 (aux_sym_9318 g n s _ _ pos (by positivity) (div_le_one_of_le₀ (by simp) (by positivity))
    (Nat.cast_nonneg _) (aux_lem_9800 aux_sym_10018 (h _ g n pos (le.trans a)) le_rfl (ε' := 1 / (s + 1)) (by gcongr) le_rfl))
    le_rfl le_rfl ?_
  rw [mul_assoc, two_mul]
  exact_mod_cast c

theorem aux_lem_32311 (aux_sym_10018 : aux_sym_279.numberFieldPlaceAlgHomDef_4) {G : ℕ → ℕ} (h : PairHeightWith2 G) : auxDef_14086 ∧ auxDef_6459 := by
  constructor <;> intro g n r pos ε hε <;> obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε <;>
    have e : (1 / ((g + n + r + k : ℕ) + 1) : ℝ) ≤ ε := le_trans (by gcongr; omega) hk.le
  exacts [⟨_, aux_lem_9800 aux_sym_10018 (h _ g n pos (by omega)).1 (by omega) e le_rfl⟩,
    ⟨_, aux_lem_2319 aux_sym_10018 (h _ g n pos (by omega)).2 (by omega) e le_rfl⟩]

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs84
