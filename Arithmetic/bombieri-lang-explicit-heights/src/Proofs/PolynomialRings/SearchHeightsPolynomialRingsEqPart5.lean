import Proofs.LinearRecurrence.SearchHeightsCoreArithmeticStruct168

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial V.SchemeSetting V.EffectiveForm

namespace PolynomialRingsNs416

lemma polynomial_rings_eq_of_mvpoly_poly_lem_462 (hC : IsMvpolyPolyDerivIffPred) {N : ℕ} (f : MvPolynomial (Fin N) ℤ) :
    ∃ U : SearchProcedure, ∀ η, ev N U η = aeval (fun i : Fin N => η i) f := by
  obtain ⟨r, hr, -⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val f)
  refine ⟨r, fun η => ?_⟩
  unfold ev
  rw [(hC r []).2.2.2.2.2.1 ℂ (IsCoreArithmeticExistsPred22 (List.range N) η), hr, aeval_rename,
    show IsCoreArithmeticExistsPred22 (List.range N) η ∘ Fin.val = fun i : Fin N => η i from funext fun i => by simp [polynomial_rings_lt_lem_208, i.2]]

lemma polynomial_rings_eq_zero_lem_122 (N : ℕ) (η : ℕ → ℂ) : ev N [] η = 0 := by simp [ev, SearchProcedure.val]

lemma witt_subspace_eq_lem_1190 (N : ℕ) (η : ℕ → ℂ) : ev N [(false, [])] η = 1 := by simp [ev, SearchProcedure.val]

lemma sound (h_eq_hyp_7304 : MvpolyPolyStruct146) (hB : CombinatoricsGraphNs518) (h_step_hyp_26470 : IsPolynomialRingsExistsPred164) {σ : List ℕ × ArtinGaloisNs2698 → ℕ}
    (hσ : ∀ G : ℕ → ℕ, CoreArithmeticNs3118 G → ∀ N T c η x s, (∀ i ∈ T, i < N) → ArtinGaloisNs1996 T η →
      ArtinGaloisNs2698.CoreArithmeticModelNs c N T η → Below N η x → σ (T, c) ≤ s →
        PolynomialRingsNs958 (G s + s) T x ∨ AbelianHeightsNs112 (fun d => d * G (s + d)) N x)
    {N : ℕ} {E : List SearchProcedure} {T : List ℕ} {Q : List SearchProcedure} {s : ℕ} (hT : ∀ i ∈ T, i < N) {w : LinearRecurrenceStruct24}
    (hw : IsMvpolyPolyIdealExistsPred180 σ ((((N, E), T, Q), s), w)) (G : ℕ → ℕ) (hG : CoreArithmeticNs3118 G) (hnd : T.Nodup) (x : ℕ → ℂ)
    (hx : IsLinearRecurrenceExistsPred2 E x) (hr : ArtinGaloisNs14 N T Q x) : PolynomialRingsNs958 (G s + s) T x ∨ AbelianHeightsNs112 (fun d => d * G (s + d)) N x := by
  dsimp only [IsMvpolyPolyIdealExistsPred180] at hw
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112⟩ := hw
  by_cases hz : ∃ L ∈ w.2.1, ∀ U ∈ L, ev N U x = 0
  · left
    have hD : w.2.2.val (IsCoreArithmeticExistsPred22 T x) = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      exact h_le_hyp_11112 x ⟨⟨hx, hr, hz⟩, coeff_ne_zero_of_val_lem⟩
    exact polynomial_rings_prop_of_mvpoly_poly_lem_140 h_eq_hyp_7304 hB (s := G s + s) w.2.2 (complexAnalyticDef_38.trans (Nat.le_add_left _ _)) complexAnalyticDef_128 hD
  · obtain ⟨η, h_step_hyp_25232, h_norm_hyp_88, h_le_hyp_13594⟩ := h_step_hyp_26470 N T Q x hnd hT hr
    have hc : ∃ c ∈ w.1, c.CoreArithmeticModelNs N T η := by
      by_contra hno
      refine complexAnalyticDef_66 η ⟨h_norm_hyp_88, fun L hL => ?_, fun c hc core_arithmetic_eq_lem_15176 => hno ⟨c, hc, core_arithmetic_eq_lem_15176⟩⟩ h_step_hyp_25232
      by_contra core_arithmetic_eq_lem_7230
      exact hz ⟨L, hL, fun U hU => by_contra fun coeff_ne_zero_of_val_lem => core_arithmetic_eq_lem_7230 ⟨U, hU, fun h0 => coeff_ne_zero_of_val_lem (polynomial_rings_eq_zero_lem_290 h_le_hyp_13594 U h0)⟩⟩
    obtain ⟨c, hc, core_arithmetic_eq_lem_15176⟩ := hc
    exact hσ G hG N T c η x s hT h_step_hyp_25232 core_arithmetic_eq_lem_15176 h_le_hyp_13594 (abelianHeightsDef_260 c hc)

lemma matrix_exists_of_lin_indep_lem (hC : IsMvpolyPolyDerivIffPred) (hD : ComputableStruct8) (hT : ComputableComputableStruct) (polynomial_rings_eq_lem_148 : IsMvpolyPolyLogHeightExistsPred) (hV : IsPolynomialRingsEqPred1444)
    (h_step_hyp_38376 : IsPolynomialRingsExistsPred336) (h_eq_hyp_8192 : MatrixLinearNs1894) (σ : List ℕ × ArtinGaloisNs2698 → ℕ) {N : ℕ} {E : List SearchProcedure} {T : List ℕ}
    {Q : List SearchProcedure} (hT' : ∀ i ∈ T, i < N) (coeff_ne_zero_of_val_lem : T ≠ []) (hgen : ∀ x, IsLinearRecurrenceExistsPred2 E x → General (matrixLinearDef_1236 N x)) :
    ∃ w : LinearRecurrenceStruct24, ∀ s, (w.1.map fun c => σ (T, c)).sum + size w.2.2 ≤ s → IsMvpolyPolyIdealExistsPred180 σ ((((N, E), T, Q), s), w) := by
  classical
  obtain ⟨⟨Z, IsConvexMeasureExistsPred82⟩, hiso⟩ := h_eq_hyp_8192 N T Q hT'
  let good : (ℕ → ℂ) → Prop := fun ρ =>
    ∃ x, IsLinearRecurrenceExistsPred2 E x ∧ ArtinGaloisNs1996 T x ∧ ArtinGaloisNs14 N T Q x ∧ Below N x ρ ∧ Below N ρ x
  obtain ⟨matrixMatrixDef_282, -, h_step_hyp_21180⟩ := polynomial_rings_exists_lem_298 Z.toList (fun ζ ρ =>
      (∃ η, ArtinGaloisNs1996 T η ∧ ArtinGaloisNs14 N T Q η ∧ Below N η ζ ∧ Below N ζ η) →
        ArtinGaloisNs1996 T ρ ∧ ArtinGaloisNs14 N T Q ρ ∧ Below N ρ ζ ∧ Below N ζ ρ) fun ζ _ => by
    by_cases h : ∃ η, ArtinGaloisNs1996 T η ∧ ArtinGaloisNs14 N T Q η ∧ Below N η ζ ∧ Below N ζ η
    · obtain ⟨η, hη⟩ := h
      exact ⟨η, fun _ => hη⟩
    · exact ⟨ζ, fun h' => absurd h' h⟩
  have h_mem_hyp_1784 : ∀ η, ArtinGaloisNs1996 T η → ArtinGaloisNs14 N T Q η →
      ∃ ρ ∈ matrixMatrixDef_282, ArtinGaloisNs1996 T ρ ∧ ArtinGaloisNs14 N T Q ρ ∧ Below N ρ η ∧ Below N η ρ := by
    intro η hg hr
    obtain ⟨ζ, hζ, h1, h2⟩ := IsConvexMeasureExistsPred82 η hg hr
    obtain ⟨ρ, hρ, hp⟩ := h_step_hyp_21180 ζ (Finset.mem_toList.2 hζ)
    obtain ⟨hg', hr', h3, h4⟩ := hp ⟨η, hg, hr, h1, h2⟩
    exact ⟨ρ, hρ, hg', hr', artin_galois_prop_lem_2382 h3 h2, artin_galois_prop_lem_2382 h1 h4⟩
  obtain ⟨cs, -, hcs⟩ := polynomial_rings_exists_lem_298 matrixMatrixDef_282 (fun ρ (c : ArtinGaloisNs2698) => good ρ →
      ∃ x, IsLinearRecurrenceExistsPred2 E x ∧ ArtinGaloisNs1996 T x ∧ ArtinGaloisNs14 N T Q x ∧ Below N x ρ ∧ Below N ρ x ∧ c.CoreArithmeticModelNs N T x) fun ρ _ => by
    by_cases h : good ρ
    · obtain ⟨x, hx, hg, hr, h1, h2⟩ := h
      obtain ⟨c, hc⟩ := h_step_hyp_38376 N T Q x coeff_ne_zero_of_val_lem hT' hg hr (hgen x hx)
      exact ⟨c, fun _ => ⟨x, hx, hg, hr, h1, h2, hc⟩⟩
    · exact ⟨default, fun h' => absurd h' h⟩
  have hsep : ∀ ρ ρ', ArtinGaloisNs14 N T Q ρ → ¬ good ρ → good ρ' → ∃ U : SearchProcedure, ev N U ρ = 0 ∧ ¬ ev N U ρ' = 0 := by
    rintro ρ ρ' hr hb ⟨x', hx', hg', hr', h1, h2⟩
    have hnb : ¬ Below N ρ ρ' := by
      intro h
      obtain ⟨τ, hτ⟩ := hiso ρ x' hg' hr (artin_galois_prop_lem_2382 h h2)
      exact hb ⟨x', hx', hg', hr', polynomial_rings_eq_lem_2416 τ hτ, artin_galois_prop_lem_2382 h h2⟩
    obtain ⟨f, core_arithmetic_eq_zero_lem_46, hf1⟩ : ∃ f : MvPolynomial (Fin N) ℤ,
        aeval (fun i : Fin N => ρ i) f = 0 ∧ ¬ aeval (fun i : Fin N => ρ' i) f = 0 := by
      by_contra hno
      exact hnb fun f hf => by_contra fun h1 => hno ⟨f, hf, h1⟩
    obtain ⟨U, hU⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_462 hC f
    exact ⟨U, (hU ρ).trans core_arithmetic_eq_zero_lem_46, fun h => hf1 ((hU ρ').symm.trans h)⟩
  obtain ⟨IsComplexAnalyticMemPred2, h_step_hyp_61722, h_le_hyp_1678⟩ := polynomial_rings_exists_lem_298 matrixMatrixDef_282 (fun ρ (L : List SearchProcedure) =>
      ((ArtinGaloisNs14 N T Q ρ ∧ ¬ good ρ) → ∀ U ∈ L, ev N U ρ = 0) ∧
        ∀ ρ' ∈ matrixMatrixDef_282, good ρ' → ∃ U ∈ L, ¬ ev N U ρ' = 0) fun ρ _ => by
    by_cases h : ArtinGaloisNs14 N T Q ρ ∧ ¬ good ρ
    · obtain ⟨L, val_fld_5668, hL2⟩ := polynomial_rings_exists_lem_298 matrixMatrixDef_282 (fun ρ' (U : SearchProcedure) =>
          ev N U ρ = 0 ∧ (good ρ' → ¬ ev N U ρ' = 0)) fun ρ' _ => by
        by_cases h' : good ρ'
        · obtain ⟨U, val_fld_4958, polynomial_rings_le_lem_644⟩ := hsep ρ ρ' h.1 h.2 h'
          exact ⟨U, val_fld_4958, fun _ => polynomial_rings_le_lem_644⟩
        · exact ⟨[], polynomial_rings_eq_zero_lem_122 N ρ, fun h'' => absurd h'' h'⟩
      refine ⟨L, fun _ U hU => ?_, fun ρ' h_le_hyp_10960 hg => ?_⟩
      · obtain ⟨_, _, h1, _⟩ := val_fld_5668 U hU
        exact h1
      · obtain ⟨U, hU, _, h2⟩ := hL2 ρ' h_le_hyp_10960
        exact ⟨U, hU, h2 hg⟩
    · refine ⟨[[(false, [])]], fun h' => absurd h' h, fun ρ' _ _ => ⟨_, List.mem_singleton_self _, ?_⟩⟩
      rw [witt_subspace_eq_lem_1190]
      exact one_ne_zero
  obtain ⟨IsPolynomialRingsExistsPred180, -, h_step_hyp_48128⟩ := linear_recurrence_eq_lem_160 hD hT hV
  have hB' : ∀ x, IsLinearRecurrenceExistsPred12 N E T Q IsComplexAnalyticMemPred2 x ↔ IsLinearRecurrenceExistsPred2 (IsPolynomialRingsExistsPred180 ((((N, E), T, Q), 0), ([], IsComplexAnalyticMemPred2, []))) x := fun x => h_step_hyp_48128 ((((N, E), T, Q), 0), ([], IsComplexAnalyticMemPred2, [])) x
  obtain ⟨D, hD0, hDz⟩ := polynomial_rings_eq_lem_148 (IsPolynomialRingsExistsPred180 ((((N, E), T, Q), 0), ([], IsComplexAnalyticMemPred2, []))) T fun x hx hg => by
    obtain ⟨hxE, hxr, L, hL, h_step_hyp_58444⟩ := (hB' x).2 hx
    obtain ⟨ρ, hρ, _, _, h1, h2⟩ := h_mem_hyp_1784 x hg hxr
    obtain ⟨IsCoreArithmeticExistsPred468, -, -, hL2⟩ := h_step_hyp_61722 L hL
    obtain ⟨U, hU, coeff_ne_zero_of_val_lem⟩ := hL2 ρ hρ ⟨x, hxE, hg, hxr, h2, h1⟩
    exact coeff_ne_zero_of_val_lem (polynomial_rings_eq_zero_lem_290 h2 U (h_step_hyp_58444 U hU))
  refine ⟨(cs, IsComplexAnalyticMemPred2, D), fun s hs => ?_⟩
  dsimp only at hs
  have hsum : (cs.map fun c => σ (T, c)).sum ≤ s := le_trans (Nat.le_add_right _ _) hs
  refine ⟨fun c hc => le_trans (List.le_sum_of_mem (List.mem_map_of_mem (f := fun c => σ (T, c)) hc)) hsum,
    le_trans (Nat.le_add_left _ _) hs, hD0, ?_, ?_⟩
  · rintro η ⟨hr, hU, hc⟩ hg
    obtain ⟨ρ, hρ, _, hρr, h1, _⟩ := h_mem_hyp_1784 η hg hr
    by_cases hgd : good ρ
    · obtain ⟨c, hc', hgx⟩ := hcs ρ hρ
      obtain ⟨x, -, -, hxr, hx1, -, core_arithmetic_eq_lem_15176⟩ := hgx hgd
      obtain ⟨τ, hτ⟩ := hiso x η hg hxr (artin_galois_prop_lem_2382 hx1 h1)
      exact hc c hc' (polynomial_rings_prop_lem_1538 hD hV c hT' τ hτ core_arithmetic_eq_lem_15176)
    · obtain ⟨L, hL, val_fld_5668, -⟩ := h_le_hyp_1678 ρ hρ
      obtain ⟨U, hU', coeff_ne_zero_of_val_lem⟩ := hU L hL
      exact coeff_ne_zero_of_val_lem (polynomial_rings_eq_zero_lem_290 h1 U (val_fld_5668 ⟨hρr, hgd⟩ U hU'))
  · rintro x ⟨hx, coeff_ne_zero_of_val_lem⟩
    exact coeff_ne_zero_of_val_lem (hDz x ((hB' x).1 hx))

end PolynomialRingsNs416

open PolynomialRingsNs416 in
theorem polynomial_rings_eq_lem_1456 : PolynomialRingsNs416 := by
  intro hC hB h_eq_hyp_7304 hE hD hT polynomial_rings_eq_lem_148 h_le_hyp_2016 hV h_le_hyp_5670 h_step_hyp_38376 h_step_hyp_26470 h_eq_hyp_8192
  obtain ⟨σ, h_cont_hyp_160, hσ⟩ := h_le_hyp_5670
  refine ⟨fun z => ∃ w : LinearRecurrenceStruct24, IsMvpolyPolyIdealExistsPred180 σ (z, w), linear_recurrence_prop_of_computable_lem hC h_eq_hyp_7304 hD hT hE h_le_hyp_2016 hV h_cont_hyp_160, fun N E T Q hT' => ⟨?_, ?_⟩⟩
  · rintro s ⟨w, hw⟩ G hG hnd x hx hr
    exact sound h_eq_hyp_7304 hB h_step_hyp_26470 hσ hT' hw G hG hnd x hx hr
  · intro coeff_ne_zero_of_val_lem hgen
    obtain ⟨w, hw⟩ := matrix_exists_of_lin_indep_lem hC hD hT polynomial_rings_eq_lem_148 hV h_step_hyp_38376 h_eq_hyp_8192 σ hT' coeff_ne_zero_of_val_lem hgen
    exact ⟨_, fun s hs => ⟨w, hw s hs⟩⟩

end Arithmetic2.SearchHeights
