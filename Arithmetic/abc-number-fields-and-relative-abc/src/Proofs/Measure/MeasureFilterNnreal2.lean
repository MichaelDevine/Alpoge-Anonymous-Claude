import Proofs.WittVector.MeasureWittZmod
import Proofs.Computability.ComputableLe2
import Proofs.General.ExpLogSqrt2
import Proofs.Measure.MeasurableMeasureFilterLe

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_5167.aux_sym_10058

theorem aux_lem_28779 : auxDef_11538 := by
  intro h_step_20283 ι _ _ dep n k aux_sym_8036 h_step_32633 hι hn
  have hnum : E.aux_sym_5792.auxDef_9982 := E.aux_sym_5792.aux_lem_2141 E.aux_sym_5792.aux_decl_994
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 aux_sym_8036) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := aux_sym_8036
    exact le_trans (h_step_32633 l).1 (h_step_32633 l).2
  have : Nonempty (aux_sym_9450.aux_sym_384 dep) := by
    obtain ⟨l⟩ := aux_sym_8036
    exact ⟨⟨(l, 0), (h_step_32633 l).1⟩⟩
  have hb1 : 1 ≤ E.aux_sym_5792.aux_sym_5 dep := Fintype.card_pos
  have h_step_2843 : E.aux_sym_5792.aux_sym_5 dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : aux_sym_9450.aux_sym_384 dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h_step_32633 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.aux_sym_5792.aux_sym_5 dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have h_step_26621 : ∀ β : aux_sym_9450.aux_sym_384 dep, aux_sym_10603 dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (h_step_32633 β.1.1).2
  obtain ⟨hε0, aux_sym_3785, h_step_24931, h_step_52735⟩ := E.aux_sym_5792.aux_decl_994.2 (E.aux_sym_5792.aux_sym_5 dep) k hk
  obtain ⟨hA1, hN, hAF, h_step_28090, h_step_119⟩ := hnum (E.aux_sym_5792.aux_sym_5 dep) n k hb1 hn1 hk
  obtain ⟨hA, aux_sym_6589, par⟩ := E.aux_sym_5792.aux_sym_5175 (aux_sym_9450.aux_sym_384 dep) (aux_sym_10603 dep) n
    (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k) hε0 h_step_24931 hn1 h_step_26621
  have core := h_step_20283 dep n k aux_sym_8036 h_step_32633 hk (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k) hε0 aux_sym_3785 h_step_24931 h_step_52735
    (E.aux_sym_5792.logSqrtDef_6 (E.aux_sym_5792.aux_sym_5 dep) n (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k))
    (E.aux_sym_5792.sqrtDef_23 (E.aux_sym_5792.aux_sym_5 dep) n (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k))
    (E.aux_sym_5792.auxDef_3513 (E.aux_sym_5792.aux_sym_5 dep) n (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k))
    (E.aux_sym_5792.auxDef_11294 (E.aux_sym_5792.aux_sym_5 dep) n (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k)) hA aux_sym_6589 par
  have hmono : (E.aux_sym_5792.aux_decl_712 (E.aux_sym_5792.aux_sym_5 dep) n k : ℝ) ≤ E.aux_sym_5792.aux_decl_896 k := by
    exact_mod_cast E.aux_sym_5792.aux_sym_2319 _ _ _ _ _ _ h_step_2843 hn le_rfl
  refine ⟨⟨E.aux_sym_5792.logSqrtDef_6 (E.aux_sym_5792.aux_sym_5 dep) n (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k), E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k, hA, hε0⟩,
    hAF.trans hmono, aux_sym_3785, ?_, ?_, ?_⟩
  · show E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k / E.aux_sym_5792.logSqrtDef_6 (E.aux_sym_5792.aux_sym_5 dep) n (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.aux_sym_5792.aux_decl_896 k : ℝ) *
      (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k / E.aux_sym_5792.logSqrtDef_6 (E.aux_sym_5792.aux_sym_5 dep) n (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, h_step_12206⟩ := core p W ζ ξ σ l Z w y hC hU hw ((h_step_119.trans hmono).trans hσ) hp
    refine ⟨?_, h_step_12206⟩
    calc (1 : ℝ) ≤ E.aux_sym_5792.aux_decl_712 (E.aux_sym_5792.aux_sym_5 dep) n k *
          (E.aux_sym_5792.auxDef_3513 (E.aux_sym_5792.aux_sym_5 dep) n (E.aux_sym_5792.auxDef_11389 (E.aux_sym_5792.aux_sym_5 dep) k) / 2) := h_step_28090
      _ ≤ E.aux_sym_5792.aux_decl_896 k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
