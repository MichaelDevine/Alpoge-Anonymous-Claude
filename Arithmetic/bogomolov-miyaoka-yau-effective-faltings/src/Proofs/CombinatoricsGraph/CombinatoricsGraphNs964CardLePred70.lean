import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140.CombinatoricsGraphNs964

open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52 Arithmetic2.MilnorWood.LinearRecurrenceNs140 Complex

open Classical in
private def IsCardLePred70 {d : ℕ} (c : Fin d → ℂ) (a : ℂ) : ℕ :=
  ((Finset.univ.filter fun k => (c k).re < a.re).image c).card

private lemma combinatorics_graph_le_lem_1626 {d : ℕ} (c : Fin d → ℂ) {a b : ℂ} (h : a.re ≤ b.re) :
    IsCardLePred70 c a ≤ IsCardLePred70 c b := by
  classical
  unfold IsCardLePred70
  apply Finset.card_le_card
  apply Finset.image_subset_image
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_lt_of_le hk h

private lemma combinatorics_graph_lt_lem_104 {d : ℕ} (c : Fin d → ℂ) (k : Fin d) {b : ℂ} (h : (c k).re < b.re) :
    IsCardLePred70 c (c k) < IsCardLePred70 c b := by
  classical
  unfold IsCardLePred70
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨c k, Finset.mem_image.mpr ⟨k, by simp [h], rfl⟩, ?_⟩
    intro hk
    obtain ⟨k', hk', he⟩ := Finset.mem_image.mp hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
    rw [he] at hk'
    exact lt_irrefl _ hk'
  · apply Finset.image_subset_image
    intro k' hk'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
    exact lt_trans hk' h

private lemma norm_le_lem_558 (w c : ℂ) : c.re - ‖w - c‖ ≤ w.re ∧ w.re ≤ c.re + ‖w - c‖ := by
  have h := Complex.abs_re_le_norm (w - c)
  rw [Complex.sub_re] at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> linarith

private lemma combinatorics_graph_le_lem_1462 {d : ℕ} (R : ArtinGaloisNs14 d) (b : ConvexMeasureNs18 d) {p q : Fin d} (h : p ≤ q) :
    (R.y b p).re ≤ (R.y b q).re := by
  have h' := (R.sorted b).monotone h
  rcases Prod.Lex.toLex_le_toLex.mp h' with h'' | ⟨h'', -⟩
  exacts [h''.le, h''.le]

theorem mono_prop_of_cont_inj_lem (hB : IsContMonoNormLtPred) {d : ℕ} (R : ArtinGaloisNs14 d) (x : ℝ → ConvexMeasureNs18 d)
    (z c : Fin d → ℂ) (m : ℕ) (g : MulAut (Order.CoreArithmeticNs212 d)) (hx : Continuous x) (hz : Function.Injective z)
    (hsep : ∀ i j, c i ≠ c j → (c i).re + ‖z i - c i‖ < (c j).re - ‖z j - c j‖ ∨
      (c j).re + ‖z j - c j‖ < (c i).re - ‖z i - c i‖)
    (h_step_hyp_17298 : ∀ θ : ℝ, coeff_le_lem_2 (x θ).1 = ∏ i, (X - C (c i + exp (m * θ * I) * (z i - c i))))
    (hg : ComplexAnalyticNs154 R.K x g) : ∃ col : Fin d → ℕ, Monotone col ∧ IsCombinatoricsGraphEqPred20 col m g ∧
      ∀ p q i j, R.y (x 0) p = z i → R.y (x 0) q = z j → (col p = col q ↔ c i = c j) := by
  classical
  have h0 : coeff_le_lem_2 (x 0).1 = ∏ i, (X - C (z i)) := by
    rw [h_step_hyp_17298 0]
    simp
  have hmem : ∀ p, ∃ i, z i = R.y (x 0) p := by
    intro p
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (coeff_le_lem_2 (x 0).1).eval (R.y (x 0) p) = 0 := by
      rw [R.prod (x 0), Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
    rw [h0, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at matrix_linear_eq_of_mvpoly_poly_lem_12
    obtain ⟨i, -, hi⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12
    refine ⟨i, ?_⟩
    simp only [eval_sub, eval_X, eval_C] at hi
    exact (sub_eq_zero.mp hi).symm
  choose σ hσ using hmem
  have h_inj_hyp_160 : Function.Injective σ := by
    intro p q h
    apply (R.sorted (x 0)).injective
    show toLex ((R.y (x 0) p).re, (R.y (x 0) p).im) = toLex ((R.y (x 0) q).re, (R.y (x 0) q).im)
    rw [← hσ p, ← hσ q, h]
  have h_bij_hyp_8 : Function.Bijective σ := Finite.injective_iff_bijective.mp h_inj_hyp_160
  have hstrict : ∀ i j, c i ≠ c j → (c i).re < (c j).re ∨ (c j).re < (c i).re := by
    intro i j hij
    rcases hsep i j hij with h | h
    · left; linarith [norm_nonneg (z i - c i), norm_nonneg (z j - c j)]
    · right; linarith [norm_nonneg (z i - c i), norm_nonneg (z j - c j)]
  have h_step_hyp_27712 : ∀ p q, IsCardLePred70 c (c (σ p)) = IsCardLePred70 c (c (σ q)) → c (σ p) = c (σ q) := by
    intro p q h
    by_contra coeff_ne_zero_of_val_lem
    rcases hstrict _ _ coeff_ne_zero_of_val_lem with hl | hl
    · exact (combinatorics_graph_lt_lem_104 c _ hl).ne h
    · exact (combinatorics_graph_lt_lem_104 c _ hl).ne' h
  have hmono : Monotone fun p => IsCardLePred70 c (c (σ p)) := by
    intro p q hpq
    apply combinatorics_graph_le_lem_1626
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have coeff_ne_zero_of_val_lem : c (σ p) ≠ c (σ q) := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have h_step_hyp_37882 := combinatorics_graph_le_lem_1462 R (x 0) hpq
    rw [← hσ p, ← hσ q] at h_step_hyp_37882
    have bp := norm_le_lem_558 (z (σ p)) (c (σ p))
    have sumProdDef_16 := norm_le_lem_558 (z (σ q)) (c (σ q))
    rcases hsep _ _ coeff_ne_zero_of_val_lem with h | h
    · linarith [norm_nonneg (z (σ p) - c (σ p)), norm_nonneg (z (σ q) - c (σ q))]
    · linarith
  have h_step_hyp_18816 : ∀ p q, IsCardLePred70 c (c (σ p)) < IsCardLePred70 c (c (σ q)) →
      (c (σ p)).re + ‖R.y (x 0) p - c (σ p)‖ < (c (σ q)).re - ‖R.y (x 0) q - c (σ q)‖ := by
    intro p q hpq
    have coeff_ne_zero_of_val_lem : c (σ p) ≠ c (σ q) := fun h => by rw [h] at hpq; exact lt_irrefl _ hpq
    rw [← hσ p, ← hσ q]
    rcases hsep _ _ coeff_ne_zero_of_val_lem with h | h
    · exact h
    · exfalso
      have core_arithmetic_eq_of_has_deriv_lem_2 : (c (σ q)).re < (c (σ p)).re := by
        linarith [norm_nonneg (z (σ p) - c (σ p)), norm_nonneg (z (σ q) - c (σ q))]
      exact absurd (combinatorics_graph_lt_lem_104 c _ core_arithmetic_eq_of_has_deriv_lem_2) (not_lt.mpr hpq.le)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ θ : ℝ, coeff_le_lem_2 (x θ).1 =
      ∏ p, (X - C (c (σ p) + exp (m * θ * I) * (R.y (x 0) p - c (σ p)))) := by
    intro θ
    rw [h_step_hyp_17298 θ]
    exact (Fintype.prod_bijective σ h_bij_hyp_8 _ _ (fun p => by rw [← hσ p])).symm
  refine ⟨fun p => IsCardLePred70 c (c (σ p)), hmono,
    hB d R x (fun p => IsCardLePred70 c (c (σ p))) (fun p => c (σ p)) m g hx hmono h_step_hyp_27712 h_step_hyp_18816 mvpoly_poly_tot_deg_le_lem_206 hg, ?_⟩
  intro p q i j hp hq
  have hi : i = σ p := hz (hp.symm.trans (hσ p).symm)
  have hj : j = σ q := hz (hq.symm.trans (hσ q).symm)
  subst hi hj
  exact ⟨h_step_hyp_27712 p q, fun h => by simp only [h]⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs140.CombinatoricsGraphNs964
