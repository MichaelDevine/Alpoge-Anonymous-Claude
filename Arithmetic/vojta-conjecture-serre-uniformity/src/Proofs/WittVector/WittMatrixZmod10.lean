import Proofs.General.AuxLemmas82
import Proofs.WittVector.WittMvpolyMatrix32

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs21
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_8238 aux_sym_8238.AuxNs6222

open E.aux_sym_5792 in
theorem aux_sym_7173 : AuxNs5939 :=
  have aux_sym_8131 : cardDef_120 := aux_lem_26531 aux_lem_28879
  have count : cardDef_19 := aux_lem_6395 aux_sym_8131
  have total : cardDef_122 := aux_lem_31448 (aux_lem_10841 aux_lem_28879)
  have aux_sym_7112 : auxDef_13981 := aux_lem_15323 total (aux_lem_23184 (aux_lem_24360 aux_lem_28879))
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := aux_lem_8742
  aux_lem_31708 h₃ (aux_lem_30837 (aux_lem_16011 h₁ h₂ h₃ h₄ aux_lem_14524 aux_lem_2921 aux_lem_30056 aux_lem_7827)
    aux_lem_15116 aux_lem_22765 aux_lem_32020
    (h₆ aux_lem_18630 (h₅ aux_sym_7112 aux_sym_8131 count) (aux_lem_31844 aux_sym_7112 aux_sym_8131 count) (aux_lem_11349 aux_sym_7112 total count) aux_sym_7112 total))

theorem zmod_prime_le_of_card_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (aux_sym_8036 : Nonempty ι)
    (h_step_32633 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : AuxStruct286, s.A ≤ E.aux_sym_5792.aux_decl_712 (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ E.aux_sym_5792.aux_decl_712 (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : G.AuxStruct196 dep → A → AuxNs265 p) {V : Type}
      (y : V → ι → AuxNs265 p), AuxNs4129 ζ ξ (σ ^ 2) l → AuxNs2909 (fun ω α => Z α ω) → AuxNs564 (Matrix.of w) → E.aux_sym_5792.aux_decl_712 (a ^ 2) a k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ E.aux_sym_5792.aux_decl_712 (a ^ 2) a k * evalDef_17 ξ Z w σ s ∧ ∀ x x' : aux_sym_7815 (AuxNs4792 ι V), x.AuxNs366 (AuxNs4792.AuxNs149 k) → x'.AuxNs366 (AuxNs4792.AuxNs149 k) →
        aux_decl_877 x + aux_decl_877 x' ≤ k →
        |AuxStruct315.rel (evalDef_33 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (evalDef_33 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          evalDef_17 ξ Z w σ s * auxDef_13695 p dep (s.N * σ) y x x'| ≤ 1 / k * evalDef_17 ξ Z w σ s := by
  have hnum : E.aux_sym_5792.auxDef_9982 := E.aux_sym_5792.aux_lem_2141 E.aux_sym_5792.aux_decl_994
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := aux_sym_8036
    exact le_trans (h_step_32633 l).1 (h_step_32633 l).2
  have : Nonempty (aux_sym_9450.aux_sym_384 dep) := by
    obtain ⟨l⟩ := aux_sym_8036
    exact ⟨⟨(l, 0), (h_step_32633 l).1⟩⟩
  have hb1 : 1 ≤ E.aux_sym_5792.aux_sym_5 dep := Fintype.card_pos
  have h_step_2843 : E.aux_sym_5792.aux_sym_5 dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : aux_sym_9450.aux_sym_384 dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h_step_32633 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.aux_sym_5792.aux_sym_5 dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have h_step_26621 : ∀ β : aux_sym_9450.aux_sym_384 dep, aux_sym_10603 dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (h_step_32633 β.1.1).2
  obtain ⟨hε0, aux_sym_3785, h_step_24931, h_step_52735⟩ := E.aux_sym_5792.aux_decl_994.2 (E.aux_sym_5792.aux_sym_5 dep) k hk
  obtain ⟨hA1, hN, hAF, h_step_28090, h_step_119⟩ := hnum (E.aux_sym_5792.aux_sym_5 dep) n k hb1 hn1 hk
  obtain ⟨hA, aux_sym_6589, par⟩ := E.aux_sym_5792.aux_sym_5175 (aux_sym_9450.aux_sym_384 dep) (aux_sym_10603 dep) n
    (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k) hε0 h_step_24931 hn1 h_step_26621
  have core := aux_sym_7173 dep n k aux_sym_8036 h_step_32633 hk (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k) hε0 aux_sym_3785 h_step_24931 h_step_52735
    (E.aux_sym_5792.logSqrtDef_6 (E.aux_sym_5792.aux_sym_5 dep) n (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k))
    (E.aux_sym_5792.sqrtDef_23 (E.aux_sym_5792.aux_sym_5 dep) n (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k))
    (E.aux_sym_5792.auxDef_3513 (E.aux_sym_5792.aux_sym_5 dep) n (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k))
    (E.aux_sym_5792.auxDef_11294 (E.aux_sym_5792.aux_sym_5 dep) n (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k)) hA aux_sym_6589 par
  have hmono : (E.aux_sym_5792.aux_decl_712 (E.aux_sym_5792.aux_sym_5 dep) n k : ℝ) ≤ E.aux_sym_5792.aux_decl_712 (a ^ 2) a k := by
    exact_mod_cast E.aux_sym_5792.aux_sym_2319 _ _ _ _ _ _ h_step_2843 hn le_rfl
  refine ⟨⟨E.aux_sym_5792.logSqrtDef_6 (E.aux_sym_5792.aux_sym_5 dep) n (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k), E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k, hA, hε0⟩,
    hAF.trans hmono, aux_sym_3785, ?_, ?_, ?_⟩
  · show E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k / E.aux_sym_5792.logSqrtDef_6 (E.aux_sym_5792.aux_sym_5 dep) n (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.aux_sym_5792.aux_decl_712 (a ^ 2) a k : ℝ) *
      (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k / E.aux_sym_5792.logSqrtDef_6 (E.aux_sym_5792.aux_sym_5 dep) n (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, h_step_12206⟩ := core p W ζ ξ σ l Z w y hC hU hw ((h_step_119.trans hmono).trans hσ) hp
    refine ⟨?_, h_step_12206⟩
    calc (1 : ℝ) ≤ E.aux_sym_5792.aux_decl_712 (E.aux_sym_5792.aux_sym_5 dep) n k *
          (E.aux_sym_5792.auxDef_3513 (E.aux_sym_5792.aux_sym_5 dep) n (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k) / 2) := h_step_28090
      _ ≤ E.aux_sym_5792.aux_decl_712 (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end aux_sym_5167.aux_sym_10058.AuxNs21
