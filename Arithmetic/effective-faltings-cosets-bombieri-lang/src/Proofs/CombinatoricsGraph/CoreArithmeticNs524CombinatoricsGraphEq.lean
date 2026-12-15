import Proofs.WittSubspace.CoreArithmeticNs524WittSubspaceLe

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs524
open V.PolynomialRingsNs106 Finset

variable {S : System} {Λ : Set (S.σ ⊕ S.ν)} {F : Type} [Field F] {abv : AbsoluteValue F ℝ}
  {x : S.σ ⊕ S.ν → F} {b : S.B → S.σ ⊕ S.ν}

private theorem combinatorics_graph_eq_lem_3270 (hb : ∀ s, S.β (b (S.β (.inl s))) = S.β (.inl s)) (s : S.σ) :
    mvpolyPolyIdealDef S Λ abv x b (b (S.β (.inl s))) = abv (x (b (S.β (.inl s)))) := by
  unfold mvpolyPolyIdealDef
  split_ifs
  · rfl
  · rw [hb s]

private theorem combinatorics_graph_le_lem_976 (hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (b (S.β (.inl s)))))
    {t : S.σ} {l : S.σ ⊕ S.ν} (hl : S.β l = S.β (.inl t)) : abv (x l) ≤ mvpolyPolyIdealDef S Λ abv x b l := by
  unfold mvpolyPolyIdealDef
  split_ifs
  · exact le_rfl
  · rw [hl]
    exact hmax t l hl

private theorem log_lt_of_prime_lem (hΛ : ∀ l ∈ Λ, x l ≠ 0) (hxb : ∀ s, x (b (S.β (.inl s))) ≠ 0)
    {t : S.σ} {l : S.σ ⊕ S.ν} (hl : S.β l = S.β (.inl t)) : 0 < mvpolyPolyIdealDef S Λ abv x b l := by
  unfold mvpolyPolyIdealDef
  split_ifs with h
  · exact abv.pos (hΛ l h)
  · rw [hl]
    exact abv.pos (hxb t)

private theorem prod_eq_lem_280 (J : S.σ → S.σ ⊕ S.ν) (t : S.σ) (c : S.σ ⊕ S.ν) :
    (∏ r, mvpolyPolyIdealDef S Λ abv x b (J r)) * mvpolyPolyIdealDef S Λ abv x b c =
      (∏ r, mvpolyPolyIdealDef S Λ abv x b (Function.update J t c r)) * mvpolyPolyIdealDef S Λ abv x b (J t) := by
  rw [← Finset.mul_prod_erase univ (fun r => mvpolyPolyIdealDef S Λ abv x b (J r)) (mem_univ t),
    ← Finset.mul_prod_erase univ (fun r => mvpolyPolyIdealDef S Λ abv x b (Function.update J t c r)) (mem_univ t)]
  have h_prod_mem_hyp_4 : ∏ r ∈ univ.erase t, mvpolyPolyIdealDef S Λ abv x b (Function.update J t c r) =
      ∏ r ∈ univ.erase t, mvpolyPolyIdealDef S Λ abv x b (J r) :=
    Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  simp only [Function.update_self, h_prod_mem_hyp_4]
  ring

theorem combinatorics_graph_eq_lem_1378 : IsWittSubspaceEqPred22 := by
  intro hex S Λ F _ x v h hΛ lead abv κ h_le_hyp_2576 hκ b hb hmax hxb
  classical
  set W : (S.σ → S.σ ⊕ S.ν) → ℝ := fun J => ∏ t, mvpolyPolyIdealDef S Λ abv x b (J t) with hW
  set Q : (S.σ → S.σ ⊕ S.ν) → ℝ := fun J => abv (CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v J) / W J with hQ
  have h_eq_hyp_5340 : ∀ J : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (J t) = S.β (.inl t)) → 0 < W J :=
    fun J matrix_eq_zero_lem_168 => Finset.prod_pos fun t _ => log_lt_of_prime_lem hΛ hxb (matrix_eq_zero_lem_168 t)
  set good : Finset (S.σ → S.σ ⊕ S.ν) := univ.filter fun I => (∀ t, S.β (I t) = S.β (.inl t)) ∧
    ∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s)) with h_step_hyp_58940
  have coeff_ne_zero_of_val_lem : good.Nonempty := by
    refine ⟨fun t => if lead (S.β (.inl t)) = t then b (S.β (.inl t)) else .inl t, ?_⟩
    simp only [h_step_hyp_58940, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun t => ?_, fun s hs => by simp [hs]⟩
    split_ifs
    · exact hb t
    · rfl
  obtain ⟨I, h_integrable_hyp_158, h_step_hyp_41578⟩ := Finset.exists_max_image good Q coeff_ne_zero_of_val_lem
  have h_eq_hyp_8988 := h_integrable_hyp_158
  simp only [h_step_hyp_58940, Finset.mem_filter, Finset.mem_univ, true_and] at h_eq_hyp_8988
  refine ⟨I, h_eq_hyp_8988.1, h_eq_hyp_8988.2, ?_⟩
  set schemes_curves_prop_lem_1272 : (S.σ → S.σ ⊕ S.ν) → Finset S.σ := fun J =>
    univ.filter fun r => lead (S.β (.inl r)) = r ∧ J r ≠ b (S.β (.inl r)) with h_step_hyp_23802
  have h_ne_zero_hyp_604 : 0 ≤ Q I := div_nonneg (abv.nonneg _) (h_eq_hyp_5340 I h_eq_hyp_8988.1).le
  have polynomial_rings_prop_lem_1122 : ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → schemes_curves_prop_lem_1272 J = ∅ → Q J ≤ Q I := by
    intro J matrix_eq_zero_lem_168 h_eq_hyp_5164
    apply h_step_hyp_41578
    simp only [h_step_hyp_58940, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨matrix_eq_zero_lem_168, fun s hs => ?_⟩
    by_contra coeff_ne_zero_of_val_lem
    have hmem : s ∈ schemes_curves_prop_lem_1272 J := by simp [h_step_hyp_23802, hs, coeff_ne_zero_of_val_lem]
    rw [h_eq_hyp_5164] at hmem
    simp at hmem
  have step : ∀ n : ℕ, ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → (schemes_curves_prop_lem_1272 J).card ≤ n → Q J ≤ κ ^ n * Q I := by
    intro n
    induction n with
    | zero =>
      intro J matrix_eq_zero_lem_168 hc
      simpa using polynomial_rings_prop_lem_1122 J matrix_eq_zero_lem_168 (Finset.card_eq_zero.mp (Nat.le_zero.mp hc))
    | succ n ih =>
      intro J matrix_eq_zero_lem_168 hc
      by_cases h_eq_hyp_5164 : schemes_curves_prop_lem_1272 J = ∅
      · calc Q J ≤ Q I := polynomial_rings_prop_lem_1122 J matrix_eq_zero_lem_168 h_eq_hyp_5164
          _ ≤ κ ^ (n + 1) * Q I := le_mul_of_one_le_left h_ne_zero_hyp_604 (one_le_pow₀ h_le_hyp_2576)
      obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr h_eq_hyp_5164
      have hs' : lead (S.β (.inl s)) = s ∧ J s ≠ b (S.β (.inl s)) := by simpa [h_step_hyp_23802] using hs
      obtain ⟨t, ht, hle⟩ := hex S F x v h abv κ hκ J matrix_eq_zero_lem_168 s (b (S.β (.inl s))) (hb s)
      set U : S.σ → S.σ ⊕ S.ν := Function.update J t (b (S.β (.inl s))) with hU
      set J' : S.σ → S.σ ⊕ S.ν := U ∘ Equiv.swap s t with hJ'
      have val_fld_4958 : ∀ r, S.β (U r) = S.β (.inl r) := by
        intro r
        by_cases log_height_finrank_eq_zero_of_mvpoly_poly_lem : r = t
        · rw [log_height_finrank_eq_zero_of_mvpoly_poly_lem, hU, Function.update_self, hb s, ht]
        · rw [hU, Function.update_of_ne log_height_finrank_eq_zero_of_mvpoly_poly_lem, matrix_eq_zero_lem_168 r]
      have h_le_hyp_9142 : ∀ r, S.β (J' r) = S.β (.inl r) := by
        intro r
        simp only [hJ', Function.comp_apply]
        by_cases hrs : r = s
        · rw [hrs, Equiv.swap_apply_left, hU, Function.update_self, hb s]
        by_cases log_height_finrank_eq_zero_of_mvpoly_poly_lem : r = t
        · have hst : s ≠ t := fun hh => hrs (log_height_finrank_eq_zero_of_mvpoly_poly_lem.trans hh.symm)
          rw [log_height_finrank_eq_zero_of_mvpoly_poly_lem, Equiv.swap_apply_right, hU, Function.update_of_ne hst, matrix_eq_zero_lem_168 s, ← ht]
        · rw [Equiv.swap_apply_of_ne_of_ne hrs log_height_finrank_eq_zero_of_mvpoly_poly_lem, hU, Function.update_of_ne log_height_finrank_eq_zero_of_mvpoly_poly_lem, matrix_eq_zero_lem_168 r]
      have hsub : schemes_curves_prop_lem_1272 J' ⊆ (schemes_curves_prop_lem_1272 J).erase s := by
        intro r hr
        have hr' : lead (S.β (.inl r)) = r ∧ J' r ≠ b (S.β (.inl r)) := by simpa [h_step_hyp_23802] using hr
        have hrs : r ≠ s := by
          intro hh
          apply hr'.2
          rw [hh, hJ', Function.comp_apply, Equiv.swap_apply_left, hU, Function.update_self]
        have log_height_finrank_eq_zero_of_mvpoly_poly_lem : r ≠ t := by
          intro hh
          apply hrs
          rw [← hr'.1, hh, ht, hs'.1]
        have h_step_hyp_31638 : J' r = J r := by
          rw [hJ', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hrs log_height_finrank_eq_zero_of_mvpoly_poly_lem, hU, Function.update_of_ne log_height_finrank_eq_zero_of_mvpoly_poly_lem]
        rw [Finset.mem_erase]
        refine ⟨hrs, ?_⟩
        simp only [h_step_hyp_23802, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hr'.1, h_step_hyp_31638 ▸ hr'.2⟩
      have hc' : (schemes_curves_prop_lem_1272 J').card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hs] at h1
        omega
      have matrix_eq_zero_lem_90 : Q J' = Q U := by
        simp only [hQ, hW, hJ', CombinatoricsGraphNs144.combinatorics_graph_eq_lem_526 S]
        congr 1
        exact Equiv.prod_comp (Equiv.swap s t) fun r => mvpolyPolyIdealDef S Λ abv x b (U r)
      have hwb : 0 < mvpolyPolyIdealDef S Λ abv x b (b (S.β (.inl s))) := by
        rw [combinatorics_graph_eq_lem_3270 hb s]
        exact abv.pos (hxb s)
      have hWU := h_eq_hyp_5340 U val_fld_4958
      have h_le_hyp_8676 := h_eq_hyp_5340 J matrix_eq_zero_lem_168
      have h_le_hyp_15262 : Q J ≤ κ * Q U := by
        have mvpoly_poly_tot_deg_le_lem_206 := prod_eq_lem_280 (Λ := Λ) (abv := abv) (x := x) (b := b) J t (b (S.β (.inl s)))
        have hJt := combinatorics_graph_le_lem_976 (Λ := Λ) hmax (matrix_eq_zero_lem_168 t)
        rw [combinatorics_graph_eq_lem_3270 hb s] at mvpoly_poly_tot_deg_le_lem_206 hwb
        rw [hQ]
        simp only
        rw [div_le_iff₀ h_le_hyp_8676]
        apply le_of_mul_le_mul_right _ hwb
        calc abv (CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v J) * abv (x (b (S.β (.inl s))))
            = abv (x (b (S.β (.inl s)))) * abv (CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v J) := by ring
          _ ≤ κ * abv (x (J t)) * abv (CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v U) := hle
          _ ≤ κ * mvpolyPolyIdealDef S Λ abv x b (J t) * abv (CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v U) := by
            gcongr
          _ = κ * (abv (CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v U) / W U) * (W U * mvpolyPolyIdealDef S Λ abv x b (J t)) := by
            field_simp
          _ = κ * (abv (CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v U) / W U) * W J * abv (x (b (S.β (.inl s)))) := by
            have h_step_hyp_43992 : W J * abv (x (b (S.β (.inl s)))) = W U * mvpolyPolyIdealDef S Λ abv x b (J t) := mvpoly_poly_tot_deg_le_lem_206
            rw [mul_assoc _ (W J), h_step_hyp_43992]
      calc Q J ≤ κ * Q U := h_le_hyp_15262
        _ = κ * Q J' := by rw [matrix_eq_zero_lem_90]
        _ ≤ κ * (κ ^ n * Q I) := mul_le_mul_of_nonneg_left (ih J' h_le_hyp_9142 hc') (by linarith)
        _ = κ ^ (n + 1) * Q I := by ring
  intro J matrix_eq_zero_lem_168
  have h_le_hyp_10838 := step _ J matrix_eq_zero_lem_168 (Finset.card_le_univ _)
  have h_le_hyp_8676 := h_eq_hyp_5340 J matrix_eq_zero_lem_168
  have h_step_hyp_44304 := h_eq_hyp_5340 I h_eq_hyp_8988.1
  change abv (CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v J) * W I ≤
    κ ^ Fintype.card S.σ * abv (CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v I) * W J
  simp only [hQ] at h_le_hyp_10838
  rw [div_le_iff₀ h_le_hyp_8676] at h_le_hyp_10838
  calc abv (CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v J) * W I
      ≤ κ ^ Fintype.card S.σ * (abv (CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v I) / W I) * W J * W I :=
        mul_le_mul_of_nonneg_right h_le_hyp_10838 h_step_hyp_44304.le
    _ = κ ^ Fintype.card S.σ * abv (CombinatoricsGraphNs144.mvpolyPolyMvpolyDef S v I) * W J := by
      field_simp

end Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs524
