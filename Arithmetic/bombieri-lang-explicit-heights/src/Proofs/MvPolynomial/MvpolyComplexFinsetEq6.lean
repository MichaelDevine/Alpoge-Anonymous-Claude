import Proofs.MvPolynomial.MvpolyComplexComputable17

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial V.aux_sym_956 V.aux_sym_7037

namespace AuxNs1326

lemma aeval_eq_of_mvpoly_lem_73 (hC : mvpolyCoeffMultisetDef) {N : ℕ} (f : MvPolynomial (Fin N) ℤ) :
    ∃ U : AuxNs44, ∀ η, ev N U η = aeval (fun i : Fin N => η i) f := by
  obtain ⟨r, hr, -⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val f)
  refine ⟨r, fun η => ?_⟩
  unfold ev
  rw [(hC r []).2.2.2.2.2.1 ℂ (aux_sym_357 (List.range N) η), hr, aeval_rename,
    show aux_sym_357 (List.range N) η ∘ Fin.val = fun i : Fin N => η i from funext fun i => by simp [list_lem_14, i.2]]

lemma eq_zero_of_complex_lem_31 (N : ℕ) (η : ℕ → ℂ) : ev N [] η = 0 := by simp [ev, AuxNs44.val]

lemma aux_sym_3901 (N : ℕ) (η : ℕ → ℂ) : ev N [(false, [])] η = 1 := by simp [ev, AuxNs44.val]

lemma sound (h_step_41877 : MvpolyMatrixDetStruct3) (hB : AuxNs3435) (h_step_23409 : auxDef_4900) {σ : List ℕ × AuxNs5881 → ℕ}
    (hσ : ∀ G : ℕ → ℕ, AuxNs5342 G → ∀ N T c η x s, (∀ i ∈ T, i < N) → AuxNs4317 T η →
      AuxNs5881.AuxNs91 c N T η → AuxNs1162 N η x → σ (T, c) ≤ s →
        AuxNs2918 (G s + s) T x ∨ AuxNs1402 (fun d => d * G (s + d)) N x)
    {N : ℕ} {E : List AuxNs44} {T : List ℕ} {Q : List AuxNs44} {s : ℕ} (hT : ∀ i ∈ T, i < N) {w : aux_decl_874}
    (hw : auxDef_12854 σ ((((N, E), T, Q), s), w)) (G : ℕ → ℕ) (hG : AuxNs5342 G) (hnd : T.Nodup) (x : ℕ → ℂ)
    (hx : auxDef_258 E x) (hr : AuxNs141 N T Q x) : AuxNs2918 (G s + s) T x ∨ AuxNs1402 (fun d => d * G (s + d)) N x := by
  dsimp only [auxDef_12854] at hw
  obtain ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, h_step_39768⟩ := hw
  by_cases hz : ∃ L ∈ w.2.1, ∀ U ∈ L, ev N U x = 0
  · left
    have hD : w.2.2.val (aux_sym_357 T x) = 0 := by
      by_contra aux_sym_8036
      exact h_step_39768 x ⟨⟨hx, hr, hz⟩, aux_sym_8036⟩
    exact of_mvpoly_complex_lem_13 h_step_41877 hB (s := G s + s) w.2.2 (aux_sym_2416.trans (Nat.le_add_left _ _)) aux_sym_9490 hD
  · obtain ⟨η, h_step_22329, h_step_29127, h_step_49168⟩ := h_step_23409 N T Q x hnd hT hr
    have hc : ∃ c ∈ w.1, c.AuxNs91 N T η := by
      by_contra hno
      refine aux_sym_4648 η ⟨h_step_29127, fun L hL => ?_, fun c hc aux_sym_6589 => hno ⟨c, hc, aux_sym_6589⟩⟩ h_step_22329
      by_contra aux_sym_3246
      exact hz ⟨L, hL, fun U hU => by_contra fun aux_sym_8036 => aux_sym_3246 ⟨U, hU, fun h0 => aux_sym_8036 (eq_zero_of_complex_lem_86 h_step_49168 U h0)⟩⟩
    obtain ⟨c, hc, aux_sym_6589⟩ := hc
    exact hσ G hG N T c η x s hT h_step_22329 aux_sym_6589 h_step_49168 (aux_sym_3055 c hc)

lemma aux_lem_277 (hC : mvpolyCoeffMultisetDef) (hD : RingHomComplexComputableStruct) (hT : MatrixDetComputableStruct) (aux_sym_446 : auxDef_132) (hV : listDef_83)
    (h_step_33882 : auxDef_9353) (h_step_46992 : AuxNs4726) (σ : List ℕ × AuxNs5881 → ℕ) {N : ℕ} {E : List AuxNs44} {T : List ℕ}
    {Q : List AuxNs44} (hT' : ∀ i ∈ T, i < N) (aux_sym_8036 : T ≠ []) (hgen : ∀ x, auxDef_258 E x → AuxNs1889 (aux_decl_864 N x)) :
    ∃ w : aux_decl_874, ∀ s, (w.1.map fun c => σ (T, c)).sum + size w.2.2 ≤ s → auxDef_12854 σ ((((N, E), T, Q), s), w) := by
  classical
  obtain ⟨⟨Z, aux_sym_5944⟩, hiso⟩ := h_step_46992 N T Q hT'
  let good : (ℕ → ℂ) → Prop := fun ρ =>
    ∃ x, auxDef_258 E x ∧ AuxNs4317 T x ∧ AuxNs141 N T Q x ∧ AuxNs1162 N x ρ ∧ AuxNs1162 N ρ x
  obtain ⟨aux_sym_10087, -, h_step_18731⟩ := list_mem_lem_4 Z.toList (fun ζ ρ =>
      (∃ η, AuxNs4317 T η ∧ AuxNs141 N T Q η ∧ AuxNs1162 N η ζ ∧ AuxNs1162 N ζ η) →
        AuxNs4317 T ρ ∧ AuxNs141 N T Q ρ ∧ AuxNs1162 N ρ ζ ∧ AuxNs1162 N ζ ρ) fun ζ _ => by
    by_cases h : ∃ η, AuxNs4317 T η ∧ AuxNs141 N T Q η ∧ AuxNs1162 N η ζ ∧ AuxNs1162 N ζ η
    · obtain ⟨η, hη⟩ := h
      exact ⟨η, fun _ => hη⟩
    · exact ⟨ζ, fun h' => absurd h' h⟩
  have h_step_22216 : ∀ η, AuxNs4317 T η → AuxNs141 N T Q η →
      ∃ ρ ∈ aux_sym_10087, AuxNs4317 T ρ ∧ AuxNs141 N T Q ρ ∧ AuxNs1162 N ρ η ∧ AuxNs1162 N η ρ := by
    intro η hg hr
    obtain ⟨ζ, hζ, h1, h2⟩ := aux_sym_5944 η hg hr
    obtain ⟨ρ, hρ, hp⟩ := h_step_18731 ζ (Finset.mem_toList.2 hζ)
    obtain ⟨hg', hr', h3, h4⟩ := hp ⟨η, hg, hr, h1, h2⟩
    exact ⟨ρ, hρ, hg', hr', aux_lem_25538 h3 h2, aux_lem_25538 h1 h4⟩
  obtain ⟨cs, -, hcs⟩ := list_mem_lem_4 aux_sym_10087 (fun ρ (c : AuxNs5881) => good ρ →
      ∃ x, auxDef_258 E x ∧ AuxNs4317 T x ∧ AuxNs141 N T Q x ∧ AuxNs1162 N x ρ ∧ AuxNs1162 N ρ x ∧ c.AuxNs91 N T x) fun ρ _ => by
    by_cases h : good ρ
    · obtain ⟨x, hx, hg, hr, h1, h2⟩ := h
      obtain ⟨c, hc⟩ := h_step_33882 N T Q x aux_sym_8036 hT' hg hr (hgen x hx)
      exact ⟨c, fun _ => ⟨x, hx, hg, hr, h1, h2, hc⟩⟩
    · exact ⟨default, fun h' => absurd h' h⟩
  have hsep : ∀ ρ ρ', AuxNs141 N T Q ρ → ¬ good ρ → good ρ' → ∃ U : AuxNs44, ev N U ρ = 0 ∧ ¬ ev N U ρ' = 0 := by
    rintro ρ ρ' hr hb ⟨x', hx', hg', hr', h1, h2⟩
    have hnb : ¬ AuxNs1162 N ρ ρ' := by
      intro h
      obtain ⟨τ, hτ⟩ := hiso ρ x' hg' hr (aux_lem_25538 h h2)
      exact hb ⟨x', hx', hg', hr', of_ring_hom_complex_lem_30 τ hτ, aux_lem_25538 h h2⟩
    obtain ⟨f, aux_sym_706, hf1⟩ : ∃ f : MvPolynomial (Fin N) ℤ,
        aeval (fun i : Fin N => ρ i) f = 0 ∧ ¬ aeval (fun i : Fin N => ρ' i) f = 0 := by
      by_contra hno
      exact hnb fun f hf => by_contra fun h1 => hno ⟨f, hf, h1⟩
    obtain ⟨U, hU⟩ := aeval_eq_of_mvpoly_lem_73 hC f
    exact ⟨U, (hU ρ).trans aux_sym_706, fun h => hf1 ((hU ρ').symm.trans h)⟩
  obtain ⟨aux_sym_744, h_step_54620, h_step_6286⟩ := list_mem_lem_4 aux_sym_10087 (fun ρ (L : List AuxNs44) =>
      ((AuxNs141 N T Q ρ ∧ ¬ good ρ) → ∀ U ∈ L, ev N U ρ = 0) ∧
        ∀ ρ' ∈ aux_sym_10087, good ρ' → ∃ U ∈ L, ¬ ev N U ρ' = 0) fun ρ _ => by
    by_cases h : AuxNs141 N T Q ρ ∧ ¬ good ρ
    · obtain ⟨L, aux_sym_9303, hL2⟩ := list_mem_lem_4 aux_sym_10087 (fun ρ' (U : AuxNs44) =>
          ev N U ρ = 0 ∧ (good ρ' → ¬ ev N U ρ' = 0)) fun ρ' _ => by
        by_cases h' : good ρ'
        · obtain ⟨U, aux_sym_8118, aux_sym_3777⟩ := hsep ρ ρ' h.1 h.2 h'
          exact ⟨U, aux_sym_8118, fun _ => aux_sym_3777⟩
        · exact ⟨[], eq_zero_of_complex_lem_31 N ρ, fun h'' => absurd h'' h'⟩
      refine ⟨L, fun _ U hU => ?_, fun ρ' h_step_39170 hg => ?_⟩
      · obtain ⟨_, _, h1, _⟩ := aux_sym_9303 U hU
        exact h1
      · obtain ⟨U, hU, _, h2⟩ := hL2 ρ' h_step_39170
        exact ⟨U, hU, h2 hg⟩
    · refine ⟨[[(false, [])]], fun h' => absurd h' h, fun ρ' _ _ => ⟨_, List.mem_singleton_self _, ?_⟩⟩
      rw [aux_sym_3901]
      exact one_ne_zero
  obtain ⟨aux_sym_4167, -, h_step_42583⟩ := aux_lem_5623 hD hT hV
  have hB' : ∀ x, complexListDef_2 N E T Q aux_sym_744 x ↔ auxDef_258 (aux_sym_4167 ((((N, E), T, Q), 0), ([], aux_sym_744, []))) x := fun x => h_step_42583 ((((N, E), T, Q), 0), ([], aux_sym_744, [])) x
  obtain ⟨D, hD0, hDz⟩ := aux_sym_446 (aux_sym_4167 ((((N, E), T, Q), 0), ([], aux_sym_744, []))) T fun x hx hg => by
    obtain ⟨hxE, hxr, L, hL, h_step_51729⟩ := (hB' x).2 hx
    obtain ⟨ρ, hρ, _, _, h1, h2⟩ := h_step_22216 x hg hxr
    obtain ⟨aux_sym_9724, -, -, hL2⟩ := h_step_54620 L hL
    obtain ⟨U, hU, aux_sym_8036⟩ := hL2 ρ hρ ⟨x, hxE, hg, hxr, h2, h1⟩
    exact aux_sym_8036 (eq_zero_of_complex_lem_86 h2 U (h_step_51729 U hU))
  refine ⟨(cs, aux_sym_744, D), fun s hs => ?_⟩
  dsimp only at hs
  have hsum : (cs.map fun c => σ (T, c)).sum ≤ s := le_trans (Nat.le_add_right _ _) hs
  refine ⟨fun c hc => le_trans (List.le_sum_of_mem (List.mem_map_of_mem (f := fun c => σ (T, c)) hc)) hsum,
    le_trans (Nat.le_add_left _ _) hs, hD0, ?_, ?_⟩
  · rintro η ⟨hr, hU, hc⟩ hg
    obtain ⟨ρ, hρ, _, hρr, h1, _⟩ := h_step_22216 η hg hr
    by_cases hgd : good ρ
    · obtain ⟨c, hc', hgx⟩ := hcs ρ hρ
      obtain ⟨x, -, -, hxr, hx1, -, aux_sym_6589⟩ := hgx hgd
      obtain ⟨τ, hτ⟩ := hiso x η hg hxr (aux_lem_25538 hx1 h1)
      exact hc c hc' (of_ring_hom_complex_lem_58 hD hV c hT' τ hτ aux_sym_6589)
    · obtain ⟨L, hL, aux_sym_9303, -⟩ := h_step_6286 ρ hρ
      obtain ⟨U, hU', aux_sym_8036⟩ := hU L hL
      exact aux_sym_8036 (eq_zero_of_complex_lem_86 h1 U (aux_sym_9303 ⟨hρr, hgd⟩ U hU'))
  · rintro x ⟨hx, aux_sym_8036⟩
    exact aux_sym_8036 (hDz x ((hB' x).1 hx))

end AuxNs1326

open AuxNs1326 in
theorem aux_lem_6868 : AuxNs1326 := by
  intro hC hB h_step_41877 hE hD hT aux_sym_446 h_step_7437 hV h_step_20369 h_step_33882 h_step_23409 h_step_46992
  obtain ⟨σ, h_step_34771, hσ⟩ := h_step_20369
  refine ⟨fun z => ∃ w : aux_decl_874, auxDef_12854 σ (z, w), exists_of_computable_list_lem hC h_step_41877 hD hT hE h_step_7437 hV h_step_34771, fun N E T Q hT' => ⟨?_, ?_⟩⟩
  · rintro s ⟨w, hw⟩ G hG hnd x hx hr
    exact sound h_step_41877 hB h_step_23409 hσ hT' hw G hG hnd x hx hr
  · intro aux_sym_8036 hgen
    obtain ⟨w, hw⟩ := aux_lem_277 hC hD hT aux_sym_446 hV h_step_33882 h_step_46992 σ hT' aux_sym_8036 hgen
    exact ⟨_, fun s hs => ⟨w, hw s hs⟩⟩

end aux_sym_5167.AuxNs5782
