import Mathlib
import Proofs.MvPolynomial.MvpolySubmoduleComplex2
import Proofs.Metric.ComplexDistFinset
import Proofs.General.AuxLemmas266

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.H.AuxNs602

open Metric Finset

noncomputable section

variable {n : ℕ}

theorem card_le_lem_117 (aux_sym_7331 : ℕ) : Fintype.card (finsetCardDef_90 aux_sym_7331) ≤ 2 ^ 8 :=
  (Fintype.card_subtype_le _).trans (by simp [Fintype.card_finset])

theorem finset_card_le_lem_64 (J : Finset (Fin 8)) (d : ℕ) :
    Fintype.card (finsetDef_436 J d) ≤ (Finset.Nat.antidiagonalTuple 8 d).card := by
  rw [Fintype.card_coe]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem log_le_lem_800 (T η : ℝ) (hT : 2 ≤ T) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 4) :
    0 ≤ Real.log (1 / η) ∧ Real.log (1 / η) ≤ Real.log (T / η) ^ 2 := by
  have h_step_21241 : 8 ≤ T / η := by
    rw [le_div_iff₀ hη]; nlinarith
  have aux_sym_9303 : 1 ≤ Real.log (T / η) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h0 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have h1 : Real.log (1 / η) ≤ Real.log (T / η) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hη.le)
  exact ⟨h0, by nlinarith⟩

open scoped Classical in
theorem AuxNs334 (P : AuxStruct203 n) (S₀ : Finset (Fin n)) (hI : Indep P S₀) (E d : ℕ) :
    ∃ aux_sym_2428 : ℝ, 0 ≤ aux_sym_2428 ∧ ∀ (aux_sym_7331 : ℕ) (Q : finsetCardDef_90 aux_sym_7331 → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ),
      (∀ J' α s, (Q J' α).degreeOf s ≤ E) → (∀ J' : finsetCardDef_90 aux_sym_7331, ∃ α ∈ finsetDef_62 J'.1 d, Q J' α ≠ 0) →
      ∀ (aux_sym_4990 : Finset ℂ) (T r η : ℝ), (aux_sym_4990 : Set ℂ) ⊆ R → 2 ≤ T → 0 < r → r ≤ 1 / 4 → 0 < η →
      η ≤ 1 / 4 → ((∀ s ∈ S₀, P.e s = 0) ∨ ∀ u ∈ aux_sym_4990, u.im ≤ T) →
      ∃ (m : ℕ) (W : Fin m → Set ℂ), (m : ℝ) ≤ aux_sym_2428 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 ∧
        (∀ u ∈ aux_sym_4990, ∃ j, u ∈ W j) ∧
        ∀ j, aux_sym_371 (aux_sym_5078 P d Q) r η (W j ∩ aux_sym_4990) ∨ ((aux_sym_4990.filter (fun u => u ∈ W j)).card : ℝ) ≤ 3 := by
  obtain ⟨C0, aux_sym_9176⟩ := aux_sym_1422.A.aux_lem_15648 (aux_sym_349 S₀ E) (aux_sym_10862 P S₀ E)
    (Finset.Nat.antidiagonalTuple 8 d).card (2 ^ 8) (complex_deriv_of_finset_lem P S₀ E)
  obtain ⟨C1, aux_sym_9197⟩ := aux_sym_1422.A.aux_lem_21460 (aux_sym_349 S₀ E) (n * E) (aux_sym_10862 P S₀ E)
    (Finset.Nat.antidiagonalTuple 8 d).card (2 ^ 8) (complex_deriv_of_finset_lem P S₀ E)
  refine ⟨max C0 0 + max C1 0, by positivity, ?_⟩
  intro aux_sym_7331 Q aux_sym_8921 aux_sym_8036 aux_sym_4990 T r η h_step_52683 hT hr hr' hη aux_sym_600 h_step_49023
  have hp := card_le_lem_117 aux_sym_7331
  have hm : ∀ J' : finsetCardDef_90 aux_sym_7331, Fintype.card (finsetDef_436 J'.1 d) ≤ (Finset.Nat.antidiagonalTuple 8 d).card :=
    fun J' => finset_card_le_lem_64 J'.1 d
  obtain ⟨h_step_14704, hL⟩ := log_le_lem_800 T η hT hη aux_sym_600
  have hA : 0 ≤ r⁻¹ ^ 2 := by positivity
  have aux_sym_7333 : C0 ≤ max C0 0 := le_max_left _ _
  have hM1 : C1 ≤ max C1 0 := le_max_left _ _
  have h_step_47355 : 0 ≤ max C0 0 := le_max_right _ _
  have h_step_47676 : 0 ≤ max C1 0 := le_max_right _ _
  have hL2 : 0 ≤ Real.log (T / η) ^ 2 := by positivity
  rcases h_step_49023 with h0 | aux_sym_8976
  ·
    let aux_sym_1771 : (J' : finsetCardDef_90 aux_sym_7331) → ℂ → finsetDef_436 J'.1 d → ℂ :=
      fun J' q α => MvPolynomial.eval (fun s : S₀ => P.φ s q) (Q J' α.1)
    have hct : ∀ J' u, aux_sym_5078 P d Q J' u = aux_sym_1771 J' (aux_sym_2758 u) := by
      intro J' u
      funext α
      have hf : (fun s : S₀ => P.β u s) = (fun s : S₀ => P.φ s (aux_sym_2758 u)) := by
        funext s
        simp [AuxStruct203.β, h0 s.1 s.2]
      simp only [aux_sym_5078, aux_sym_1771, hf]
    choose w hw using fun (J' : finsetCardDef_90 aux_sym_7331) (α : finsetDef_436 J'.1 d) => mvpoly_complex_exists_of_finset_lem P S₀ E (Q J' α.1) (aux_sym_8921 J' α.1)
    have hnz : ∀ J' : finsetCardDef_90 aux_sym_7331, ∃ α, ∃ q ∈ ball (0 : ℂ) 1, aux_sym_1771 J' q α ≠ 0 := by
      intro J'
      obtain ⟨α, hα, hQ⟩ := aux_sym_8036 J'
      obtain ⟨u, hu, aux_sym_6589⟩ := mvpoly_eval_ne_zero_of_complex_lem_5 P S₀ hI _ hQ
      refine ⟨⟨α, hα⟩, aux_sym_2758 u, complex_dist_mem_lem_7 hu, ?_⟩
      have := congrFun (hct J' u) ⟨α, hα⟩
      rw [← this]
      exact aux_sym_6589
    obtain ⟨m, W, hmN, hcov, hW⟩ := aux_sym_9176 (finsetCardDef_90 aux_sym_7331) (fun J' => finsetDef_436 J'.1 d) aux_sym_1771 w r η hp hm
      (fun J' α q _ => hw J' α q) hnz hr hr' hη aux_sym_600
    refine ⟨m, fun j => aux_sym_2758 ⁻¹' W j, ?_, ?_, ?_⟩
    · calc (m : ℝ) ≤ C0 * r⁻¹ ^ 2 * Real.log (1 / η) := hmN
        _ ≤ max C0 0 * r⁻¹ ^ 2 * Real.log (1 / η) := by gcongr
        _ ≤ max C0 0 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr
        _ ≤ (max C0 0 + max C1 0) * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr; linarith
    · intro u hu
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov (complex_dist_mem_lem_3 (h_step_52683 hu)))
      exact ⟨j, hj⟩
    · intro j
      rcases hW j with hc | hs
      · left
        obtain ⟨t, ch, h1, h2, h3, h4, h5⟩ := hc
        refine ⟨t ∘ aux_sym_2758, ch, fun u hu => h1 _ hu.1, h2, h3, h4, fun u hu a => ?_⟩
        obtain ⟨l, hl⟩ := h5 _ hu.1 a
        refine ⟨l, ?_⟩
        rw [hct a u]
        exact hl
      · right
        have : (aux_sym_4990.filter (fun u => u ∈ aux_sym_2758 ⁻¹' W j)).card ≤ 3 := by
          apply card_le_of_complex_finset_lem_4
          · intro u hu
            exact h_step_52683 (Finset.mem_filter.1 hu).1
          · intro u hu v aux_sym_6589
            exact hs (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 aux_sym_6589).2
        exact_mod_cast this
  ·
    choose w hw using fun (J' : finsetCardDef_90 aux_sym_7331) (α : finsetDef_436 J'.1 d) => mvpoly_complex_eq_of_finset_lem P S₀ E (Q J' α.1) (aux_sym_8921 J' α.1)
    have hnz : ∀ J' : finsetCardDef_90 aux_sym_7331, ∃ α, ∃ u ∈ AuxNs14, aux_sym_5078 P d Q J' u α ≠ 0 := by
      intro J'
      obtain ⟨α, hα, hQ⟩ := aux_sym_8036 J'
      obtain ⟨u, hu, aux_sym_6589⟩ := mvpoly_eval_ne_zero_of_complex_lem_5 P S₀ hI _ hQ
      exact ⟨⟨α, hα⟩, u, hu, aux_sym_6589⟩
    obtain ⟨m, W, hmN, hcov, hW⟩ := aux_sym_9197 (finsetCardDef_90 aux_sym_7331) (fun J' => finsetDef_436 J'.1 d) (aux_sym_5078 P d Q) w r η T hp hm
      (fun J' α u _ => hw J' α u) hnz hr hr' hη aux_sym_600 hT
    refine ⟨m, W, ?_, ?_, ?_⟩
    · calc (m : ℝ) ≤ C1 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := hmN
        _ ≤ max C1 0 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr
        _ ≤ (max C0 0 + max C1 0) * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr; linarith
    · intro u hu
      exact Set.mem_iUnion.1 (hcov ⟨h_step_52683 hu, aux_sym_8976 u hu⟩)
    · intro j
      rcases hW j with hc | hs
      · left
        exact aux_sym_1422.A.aux_lem_4479 (finsetCardDef_90 aux_sym_7331) _ (aux_sym_5078 P d Q) r r η η (W j) (W j ∩ aux_sym_4990) le_rfl le_rfl
          Set.inter_subset_left hc
      · right
        have : (aux_sym_4990.filter (fun u => u ∈ W j)).card ≤ 1 :=
          Finset.card_le_one.2 (fun a ha b hb =>
            hs (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2)
        have h' : ((aux_sym_4990.filter (fun u => u ∈ W j)).card : ℝ) ≤ 1 := by exact_mod_cast this
        linarith

end

end aux_sym_1422.H.AuxNs602
