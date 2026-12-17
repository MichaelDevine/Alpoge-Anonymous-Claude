import Proofs.Measure.MeasureZmodPrime4

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_5792
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)

theorem aux_lem_14218 (h1 : auxDef_5509) (h2 : auxDef_9758) (h3 : auxDef_5256) (h4 : auxDef_6394) (h5 : auxDef_6464) (aux_sym_10106 : auxDef_5771)
    (h7 : auxDef_13453) (h_step_21241 : auxDef_6150) (h_step_256 : auxDef_498) (h_step_42554 : auxDef_718) (h_step_11541 : auxDef_2043) (h12 : auxDef_6027) : auxDef_12646 := by
  have aux_sym_2124 : measureCardDef := h1
  have aux_sym_741 : measureDef_8 := h3 aux_sym_2124
  have cl : measureCardDef_2 := h4 aux_sym_2124
  have la : cardDef_120 := h5 aux_sym_2124
  have cn : cardDef_19 := aux_sym_10106 la
  have tot : cardDef_122 := h7 aux_sym_741
  have h_step_39954 : auxDef_6309 := h_step_21241 cl
  have aux_sym_7112 : auxDef_13981 := h_step_256 tot h_step_39954
  have lt : auxDef_4553 := h_step_42554 aux_sym_7112 la cn
  have lc : nnrealDef_153 := h_step_11541 aux_sym_7112 tot cn
  have gen : auxDef_4928 := @h2
  intro ι _ _ dep
  exact h12 @gen @lt @lc @aux_sym_7112 @tot dep

theorem aux_lem_29030 (h0 : G.ZmodPrimeNnrealStruct) (h1 : auxDef_5509) (h2 : auxDef_9758) (h3 : auxDef_5256) (h4 : auxDef_6394) (h5 : auxDef_6464) (aux_sym_10106 : auxDef_5771)
    (h7 : auxDef_13453) (h_step_21241 : auxDef_6150) (h_step_256 : auxDef_498) (h_step_42554 : auxDef_718) (h_step_11541 : auxDef_2043) (h12 : auxDef_6027) (h13 : measureCardDef_3)
    (h_step_24143 : measureDef_12) (h_step_8262 : auxDef_987) (h_step_17156 : auxDef_10635) (h_step_16774 : auxDef_5601) (h_step_36220 : computableDef_84) : aux_sym_5167.E.computableDef_126 := by
  have h_step_23341 : auxDef_12646 := aux_lem_14218 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12
  have hnum : auxDef_9982 := h_step_17156 h_step_8262
  refine ⟨aux_decl_896, h_step_36220, fun a c hac => h_step_16774 _ _ _ _ _ _ (Nat.pow_le_pow_left hac 2) hac hac, ?_⟩
  intro ι _ _ dep n k aux_sym_8036 h_step_32633 hι hn
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 aux_sym_8036) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := aux_sym_8036
    exact le_trans (h_step_32633 l).1 (h_step_32633 l).2
  haveI : Nonempty (AuxNs4096.aux_sym_9450.aux_sym_384 dep) := by
    obtain ⟨l⟩ := aux_sym_8036
    exact ⟨⟨(l, 0), (h_step_32633 l).1⟩⟩
  have hb1 : 1 ≤ aux_sym_5 dep := Fintype.card_pos
  have h_step_2843 : aux_sym_5 dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : AuxNs4096.aux_sym_9450.aux_sym_384 dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h_step_32633 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc aux_sym_5 dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have h_step_26621 : ∀ β : AuxNs4096.aux_sym_9450.aux_sym_384 dep, AuxNs4096.AuxNs5507.aux_sym_10603 dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (h_step_32633 β.1.1).2
  obtain ⟨hε0, aux_sym_3785, h_step_24931, h_step_52735⟩ := h_step_8262.2 (aux_sym_5 dep) k hk
  obtain ⟨aux_sym_9176, -⟩ := h_step_8262.1 (aux_sym_5 dep) hb1
  obtain ⟨-, hN, hAF, h_step_28090, h_step_119⟩ := hnum (aux_sym_5 dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ logSqrtDef_6 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k) := (hnum (aux_sym_5 dep) n k hb1 hn1 hk).1
  obtain ⟨hA, aux_sym_6589, par⟩ := h13 (AuxNs4096.aux_sym_9450.aux_sym_384 dep) (AuxNs4096.AuxNs5507.aux_sym_10603 dep) n
    (auxDef_11389 (aux_sym_5 dep) k) hε0 h_step_24931 hn1 h_step_26621
  have core := h_step_24143 h0 dep n k aux_sym_8036 h_step_32633 hk (aux_sym_10846 (aux_sym_5 dep)) (auxDef_11389 (aux_sym_5 dep) k) hε0 aux_sym_9176 (h_step_23341 dep) aux_sym_3785 h_step_24931 h_step_52735
    (logSqrtDef_6 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k)) (sqrtDef_23 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k))
    (auxDef_3513 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k)) (auxDef_11294 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k)) hA aux_sym_6589 par
  have hmono : (aux_decl_712 (aux_sym_5 dep) n k : ℝ) ≤ aux_decl_896 k := by
    exact_mod_cast h_step_16774 _ _ _ _ _ _ h_step_2843 hn le_rfl
  refine ⟨⟨logSqrtDef_6 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k), auxDef_11389 (aux_sym_5 dep) k, hA, hε0⟩, hAF.trans hmono, aux_sym_3785, ?_, ?_, ?_⟩
  · show auxDef_11389 (aux_sym_5 dep) k / logSqrtDef_6 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (aux_decl_896 k : ℝ) * (auxDef_11389 (aux_sym_5 dep) k / logSqrtDef_6 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (h_step_119.trans hmono).trans hσ
    obtain ⟨hl, h_step_12206⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, h_step_12206⟩
    calc (1 : ℝ) ≤ aux_decl_712 (aux_sym_5 dep) n k * (auxDef_3513 (aux_sym_5 dep) n (auxDef_11389 (aux_sym_5 dep) k) / 2) := h_step_28090
      _ ≤ aux_decl_896 k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end aux_sym_5167.E.aux_sym_5792
