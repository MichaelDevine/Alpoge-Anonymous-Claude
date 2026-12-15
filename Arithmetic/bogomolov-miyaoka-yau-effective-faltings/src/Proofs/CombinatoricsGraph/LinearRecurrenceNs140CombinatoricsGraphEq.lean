import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Filter Topology

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140
open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52

variable {k d : ℕ}

private lemma combinatorics_graph_eq_lem_6286 {R : ArtinGaloisNs14 d} {u : CoreArithmeticNs3170 k d} {L : ℕ} {a : ℕ → ℝ} {col col' : Fin d → ℕ}
    (ha : StrictMono a) (h : IsWittSubspaceEqPred530 R u L a col) (h' : IsWittSubspaceEqPred530 R u L a col') : col = col' := by
  have key : ∀ {c c' : Fin d → ℕ}, IsWittSubspaceEqPred530 R u L a c → IsWittSubspaceEqPred530 R u L a c' → ∀ i, ¬c i < c' i := by
    intro c c' hc hc' i hlt
    have h1 := (hc.2 i).2.2
    have h2 := (hc'.2 i).2.1
    have h3 := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith
  funext i
  exact le_antisymm (not_lt.1 (key h' h i)) (not_lt.1 (key h h' i))

private lemma combinatorics_graph_prop_lem_1482 {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V} (hw : IsCombinatoricsGraphMemPred)
    (v : V) : Closed2 ε ∅ v := by
  refine ⟨1, one_pos, ?_⟩
  rw [show coreArithmeticDef_36 (∅ : Finset (Fin (d + 2))) = 1 by simp [coreArithmeticDef_36, abs_sum_exists_of_deg_lem], one_pow]
  exact (hw d V ε v).2.2.1

private lemma combinatorics_graph_prop_lem_42 {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}
    (hw : IsCombinatoricsGraphMemPred) (hε : IsCombinatoricsGraphExistsPred4 ε) {v : V} (core_arithmetic_eq_lem_15176 : Closed2 ε .univ v) (x : V) : Closed2 ε .univ x := by
  obtain ⟨n, hn, h1⟩ := core_arithmetic_eq_lem_15176
  obtain ⟨m, rfl⟩ := hε.2 v x
  have W := hw d V ε v
  refine ⟨n, hn, ?_⟩
  set c := coreArithmeticDef_36 (Finset.univ : Finset (Fin (d + 2)))
  have h_step_hyp_33272 : combinatoricsGraphDef_16 ε v (c ^ n) = v := by
    rw [← (W.2.2.2.2 (c ^ n)).2.1, h1, W.2.1]
  have ha := ((W.2.2.2.2 (c ^ m)).1 (c ^ n)).2
  have hb := ((W.2.2.2.2 (c ^ n)).1 (c ^ m)).2
  rw [h1, h_step_hyp_33272, one_mul] at hb
  rw [(Commute.pow_pow_self c m n).eq, hb] at ha
  exact mul_left_cancel (ha.symm.trans (mul_one _).symm)

private lemma combinatorics_graph_lt_lem_80 {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] (ε : Fin d → Sym2 V)
    (S : Finset (Fin d)) : 0 < cardDef_74 ε S := by
  have : Finite (Quot fun v w => combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S) = w) := Finite.of_surjective _ Quot.mk_surjective
  have : Nonempty (Quot fun v w => combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S) = w) := ⟨Quot.mk _ (Classical.arbitrary V)⟩
  exact Nat.card_pos

private lemma combinatorics_graph_not_lem_68 (core_arithmetic_eq_lem_6780 : CoreArithmeticStruct504) (Q : ArtinGaloisNs206 k (d + 2)) (w : CoreArithmeticNs3170 k (d + 2)) (v : Fin k) :
    ¬Closed2 (Q.ε w) .univ v := by
  intro core_arithmetic_eq_lem_15176
  have h_eq_hyp_4078 := (Q.edges w).1
  have core_arithmetic_eq_lem_7230 := combinatorics_graph_prop_lem_42 core_arithmetic_eq_lem_6780.sum_eq_lem_1714 h_eq_hyp_4078 core_arithmetic_eq_lem_15176
  have hf := (core_arithmetic_eq_lem_6780.val_fld_3850 d (Fin k) (Q.ε w) .univ h_eq_hyp_4078.1).2 core_arithmetic_eq_lem_7230
  have : Nonempty (Fin k) := ⟨⟨0, Q.pos⟩⟩
  have hpos := combinatorics_graph_lt_lem_80 (Q.ε w) .univ
  have hk := Q.genus
  simp only [Finset.card_univ, Fintype.card_fin] at hf
  omega

theorem combinatorics_graph_eq_lem_520 : IsCoreArithmeticEqPred2858 := by
  intro core_arithmetic_eq_lem_6780 val_fld_5382 separated k d Q u L a β v hu h_eq_hyp_4572 hcusp
  let B : ℂ → ℕ → Prop := fun s t => ∃ (w : CoreArithmeticNs3170 k (d + 2)) (col : Fin (d + 2) → ℕ), w.1 = u s ∧
    IsWittSubspaceEqPred530 Q.R w L a col ∧ (∀ j, col j ≠ t → ∀ x, Closed2 (Q.ε w) {i | col i = col j} x) ∧
    ({i | col i = t} : Finset (Fin (d + 2))).card + cardDef_74 (Q.ε w) {i | col i = t} = d + 3 ∧
    ∀ x, ∀ g ∈ core_arithmetic_prop_lem_12 {i | col i = t}, ∃ n : ℕ, combinatoricsGraphDef_16 (Q.ε w) x g = combinatoricsGraphDef_16 (Q.ε w) x (coreArithmeticDef_36 {i | col i = t} ^ n)
  by_contra h_step_hyp_23802
  rw [Filter.not_eventually] at h_step_hyp_23802
  have h1 : ∃ᶠ s in 𝓝 (0 : ℂ), ∃ t < L, B s t := by
    refine h_step_hyp_23802.mono fun s hs => ?_
    push Not at hs
    obtain ⟨w, col, hw, hcol, hoff⟩ := hs
    rcases core_arithmetic_eq_lem_6780.fix d (Fin k) (Q.ε w) col v (Q.edges w).1 hcol.1 (combinatorics_graph_not_lem_68 core_arithmetic_eq_lem_6780 Q w v) with
      ⟨n, t, h⟩ | ⟨i, polynomial_rings_eq_lem_148, hcard, hsub⟩
    · exact absurd h (hoff n t)
    · exact ⟨col i, (hcol.2 i).1, w, col, hw, hcol, polynomial_rings_eq_lem_148, hcard, hsub⟩
  have h2 : ∃ t < L, ∃ᶠ s in 𝓝 (0 : ℂ), B s t := by
    by_contra hno
    have core_arithmetic_eq_lem_7230 : ∀ t ∈ {t | t < L}, ∀ᶠ s in 𝓝 (0 : ℂ), ¬B s t :=
      fun t ht => Filter.not_frequently.1 fun hf => hno ⟨t, ht, hf⟩
    obtain ⟨s, ⟨t, ht, hB⟩, hs⟩ := (h1.and_eventually ((Set.finite_lt_nat L).eventually_all.2 core_arithmetic_eq_lem_7230)).exists
    exact hs t ht hB
  obtain ⟨t, h_step_hyp_16722, h_frequently_hyp⟩ := h2
  obtain ⟨hnorm, O, hO, h_step_hyp_32824⟩ := val_fld_5382 k d Q (u 0) L a β h_eq_hyp_4572
  obtain ⟨s, ⟨w, col, hw, hcol, polynomial_rings_eq_lem_148, hcard, -⟩, h_eq_hyp_2826⟩ := (h_frequently_hyp.and_eventually (hu hO)).exists
  obtain ⟨col', h_finrank_eq_hyp_20, h_step_hyp_52744⟩ := h_step_hyp_32824 w (by rw [hw]; exact h_eq_hyp_2826)
  obtain rfl := combinatorics_graph_eq_lem_6286 h_eq_hyp_4572.1 hcol h_finrank_eq_hyp_20
  refine hcusp ⟨β t, cardDef_74 (Q.ε w) {i | col i = t}, fun β' hβ' => ?_, (h_step_hyp_52744 t h_step_hyp_16722).2.1, ?_,
    fun b hb => separated k d Q u L a β t b hu h_eq_hyp_4572 h_step_hyp_16722 hb
      (h_frequently_hyp.mono fun s ⟨w, col, hw, hcol, _, _, hsub⟩ => ⟨w, col, hw, hcol, hsub⟩)⟩
  · by_cases hβ : ∃ t' < L, β' = β t'
    · obtain ⟨t', ht', rfl⟩ := hβ
      have h_ne_hyp_304 : t' ≠ t := fun h => hβ' (h ▸ rfl)
      refine ((h_step_hyp_52744 t' ht').2.2).2 fun x => ?_
      by_cases hj : ∃ j, col j = t'
      · obtain ⟨j, rfl⟩ := hj
        exact polynomial_rings_eq_lem_148 j h_ne_hyp_304 x
      · push Not at hj
        rw [show ({i | col i = t'} : Finset (Fin (d + 2))) = ∅ from
          Finset.filter_eq_empty_iff.2 fun j _ => hj j]
        exact combinatorics_graph_prop_lem_1482 core_arithmetic_eq_lem_6780.sum_eq_lem_1714 x
    · push Not at hβ
      exact hnorm β' hβ
  · rw [← (h_step_hyp_52744 t h_step_hyp_16722).1]
    omega

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
