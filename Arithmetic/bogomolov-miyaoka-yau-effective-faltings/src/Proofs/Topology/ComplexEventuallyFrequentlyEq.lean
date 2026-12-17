import Proofs.General.AuxLemmas957

noncomputable section

open Filter Topology

namespace aux_sym_5167.aux_sym_7962.AuxNs5779
open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102

variable {k d : ℕ}

private lemma aux_eq_lem_16382 {R : AuxNs141 d} {u : aux_sym_8606 k d} {L : ℕ} {a : ℕ → ℝ} {col col' : Fin d → ℕ}
    (ha : StrictMono a) (h : auxDef_4448 R u L a col) (h' : auxDef_4448 R u L a col') : col = col' := by
  have key : ∀ {c c' : Fin d → ℕ}, auxDef_4448 R u L a c → auxDef_4448 R u L a c' → ∀ i, ¬c i < c' i := by
    intro c c' hc hc' i hlt
    have h1 := (hc.2 i).2.2
    have h2 := (hc'.2 i).2.1
    have h3 := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith
  funext i
  exact le_antisymm (not_lt.1 (key h' h i)) (not_lt.1 (key h h' i))

private lemma aux_lem_29896 {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V} (hw : cardDef_3)
    (v : V) : aux_sym_223 ε ∅ v := by
  refine ⟨1, one_pos, ?_⟩
  rw [show aux_sym_160 (∅ : Finset (Fin (d + 2))) = 1 by simp [aux_sym_160, aux_sym_133], one_pow]
  exact (hw d V ε v).2.2.1

private lemma aux_lem_1625 {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}
    (hw : cardDef_3) (hε : auxDef_2301 ε) {v : V} (aux_sym_6589 : aux_sym_223 ε .univ v) (x : V) : aux_sym_223 ε .univ x := by
  obtain ⟨n, hn, h1⟩ := aux_sym_6589
  obtain ⟨m, rfl⟩ := hε.2 v x
  have W := hw d V ε v
  refine ⟨n, hn, ?_⟩
  set c := aux_sym_160 (Finset.univ : Finset (Fin (d + 2)))
  have h_step_29316 : auxDef_106 ε v (c ^ n) = v := by
    rw [← (W.2.2.2.2 (c ^ n)).2.1, h1, W.2.1]
  have ha := ((W.2.2.2.2 (c ^ m)).1 (c ^ n)).2
  have hb := ((W.2.2.2.2 (c ^ n)).1 (c ^ m)).2
  rw [h1, h_step_29316, one_mul] at hb
  rw [(Commute.pow_pow_self c m n).eq, hb] at ha
  exact mul_left_cancel (ha.symm.trans (mul_one _).symm)

private lemma lt_of_finset_lem_2 {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] (ε : Fin d → Sym2 V)
    (S : Finset (Fin d)) : 0 < finsetCardDef_55 ε S := by
  have : Finite (Quot fun v w => auxDef_106 ε v (aux_sym_160 S) = w) := Finite.of_surjective _ Quot.mk_surjective
  have : Nonempty (Quot fun v w => auxDef_106 ε v (aux_sym_160 S) = w) := ⟨Quot.mk _ (Classical.arbitrary V)⟩
  exact Nat.card_pos

private lemma aux_sym_8908 (aux_sym_3050 : AuxStruct327) (Q : AuxStruct41 k (d + 2)) (w : aux_sym_8606 k (d + 2)) (v : Fin k) :
    ¬aux_sym_223 (Q.ε w) .univ v := by
  intro aux_sym_6589
  have h_step_23010 := (Q.edges w).1
  have aux_sym_3246 := aux_lem_1625 aux_sym_3050.aux_sym_7360 h_step_23010 aux_sym_6589
  have hf := (aux_sym_3050.aux_sym_6439 d (Fin k) (Q.ε w) .univ h_step_23010.1).2 aux_sym_3246
  have : Nonempty (Fin k) := ⟨⟨0, Q.pos⟩⟩
  have hpos := lt_of_finset_lem_2 (Q.ε w) .univ
  have hk := Q.aux_sym_2928
  simp only [Finset.card_univ, Fintype.card_fin] at hf
  omega

theorem aux_lem_3288 : auxDef_13325 := by
  intro aux_sym_3050 aux_sym_8824 separated k d Q u L a β v hu h_step_26491 hcusp
  let B : ℂ → ℕ → Prop := fun s t => ∃ (w : aux_sym_8606 k (d + 2)) (col : Fin (d + 2) → ℕ), w.1 = u s ∧
    auxDef_4448 Q.R w L a col ∧ (∀ j, col j ≠ t → ∀ x, aux_sym_223 (Q.ε w) {i | col i = col j} x) ∧
    ({i | col i = t} : Finset (Fin (d + 2))).card + finsetCardDef_55 (Q.ε w) {i | col i = t} = d + 3 ∧
    ∀ x, ∀ g ∈ aux_sym_60 {i | col i = t}, ∃ n : ℕ, auxDef_106 (Q.ε w) x g = auxDef_106 (Q.ε w) x (aux_sym_160 {i | col i = t} ^ n)
  by_contra h_step_21078
  rw [Filter.not_eventually] at h_step_21078
  have h1 : ∃ᶠ s in 𝓝 (0 : ℂ), ∃ t < L, B s t := by
    refine h_step_21078.mono fun s hs => ?_
    push Not at hs
    obtain ⟨w, col, hw, hcol, hoff⟩ := hs
    rcases aux_sym_3050.fix d (Fin k) (Q.ε w) col v (Q.edges w).1 hcol.1 (aux_sym_8908 aux_sym_3050 Q w v) with
      ⟨n, t, h⟩ | ⟨i, aux_sym_446, hcard, hsub⟩
    · exact absurd h (hoff n t)
    · exact ⟨col i, (hcol.2 i).1, w, col, hw, hcol, aux_sym_446, hcard, hsub⟩
  have h2 : ∃ t < L, ∃ᶠ s in 𝓝 (0 : ℂ), B s t := by
    by_contra hno
    have aux_sym_3246 : ∀ t ∈ {t | t < L}, ∀ᶠ s in 𝓝 (0 : ℂ), ¬B s t :=
      fun t ht => Filter.not_frequently.1 fun hf => hno ⟨t, ht, hf⟩
    obtain ⟨s, ⟨t, ht, hB⟩, hs⟩ := (h1.and_eventually ((Set.finite_lt_nat L).eventually_all.2 aux_sym_3246)).exists
    exact hs t ht hB
  obtain ⟨t, h_step_14728, h_step_25427⟩ := h2
  obtain ⟨hnorm, O, hO, h_step_28929⟩ := aux_sym_8824 k d Q (u 0) L a β h_step_26491
  obtain ⟨s, ⟨w, col, hw, hcol, aux_sym_446, hcard, -⟩, h_step_16278⟩ := (h_step_25427.and_eventually (hu hO)).exists
  obtain ⟨col', h_step_25186, h_step_46701⟩ := h_step_28929 w (by rw [hw]; exact h_step_16278)
  obtain rfl := aux_eq_lem_16382 h_step_26491.1 hcol h_step_25186
  refine hcusp ⟨β t, finsetCardDef_55 (Q.ε w) {i | col i = t}, fun β' hβ' => ?_, (h_step_46701 t h_step_14728).2.1, ?_,
    fun b hb => separated k d Q u L a β t b hu h_step_26491 h_step_14728 hb
      (h_step_25427.mono fun s ⟨w, col, hw, hcol, _, _, hsub⟩ => ⟨w, col, hw, hcol, hsub⟩)⟩
  · by_cases hβ : ∃ t' < L, β' = β t'
    · obtain ⟨t', ht', rfl⟩ := hβ
      have h_step_36891 : t' ≠ t := fun h => hβ' (h ▸ rfl)
      refine ((h_step_46701 t' ht').2.2).2 fun x => ?_
      by_cases hj : ∃ j, col j = t'
      · obtain ⟨j, rfl⟩ := hj
        exact aux_sym_446 j h_step_36891 x
      · push Not at hj
        rw [show ({i | col i = t'} : Finset (Fin (d + 2))) = ∅ from
          Finset.filter_eq_empty_iff.2 fun j _ => hj j]
        exact aux_lem_29896 aux_sym_3050.aux_sym_7360 x
    · push Not at hβ
      exact hnorm β' hβ
  · rw [← (h_step_46701 t h_step_14728).1]
    omega

end aux_sym_5167.aux_sym_7962.AuxNs5779
