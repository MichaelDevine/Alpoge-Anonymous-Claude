import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs5779.PolyComplexNs17

open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102 aux_sym_5167.aux_sym_7962.AuxNs5779 Complex

open Classical in
private def complexFinsetCardDef_7 {d : ℕ} (c : Fin d → ℂ) (a : ℂ) : ℕ :=
  ((Finset.univ.filter fun k => (c k).re < a.re).image c).card

private lemma le_of_complex_lem_63 {d : ℕ} (c : Fin d → ℂ) {a b : ℂ} (h : a.re ≤ b.re) :
    complexFinsetCardDef_7 c a ≤ complexFinsetCardDef_7 c b := by
  classical
  unfold complexFinsetCardDef_7
  apply Finset.card_le_card
  apply Finset.image_subset_image
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_lt_of_le hk h

private lemma lt_of_complex_lem_4 {d : ℕ} (c : Fin d → ℂ) (k : Fin d) {b : ℂ} (h : (c k).re < b.re) :
    complexFinsetCardDef_7 c (c k) < complexFinsetCardDef_7 c b := by
  classical
  unfold complexFinsetCardDef_7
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

private lemma norm_le_of_complex_lem_98 (w c : ℂ) : c.re - ‖w - c‖ ≤ w.re ∧ w.re ≤ c.re + ‖w - c‖ := by
  have h := Complex.abs_re_le_norm (w - c)
  rw [Complex.sub_re] at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> linarith

private lemma aux_le_lem_5050 {d : ℕ} (R : AuxNs141 d) (b : AuxNs46 d) {p q : Fin d} (h : p ≤ q) :
    (R.y b p).re ≤ (R.y b q).re := by
  have h' := (R.sorted b).monotone h
  rcases Prod.Lex.toLex_le_toLex.mp h' with h'' | ⟨h'', -⟩
  exacts [h''.le, h''.le]

theorem iff_of_complex_continuous_lem (hB : complexContinuousNormDef_3) {d : ℕ} (R : AuxNs141 d) (x : ℝ → AuxNs46 d)
    (z c : Fin d → ℂ) (m : ℕ) (g : MulAut (Order.aux_sym_348 d)) (hx : Continuous x) (hz : Function.Injective z)
    (hsep : ∀ i j, c i ≠ c j → (c i).re + ‖z i - c i‖ < (c j).re - ‖z j - c j‖ ∨
      (c j).re + ‖z j - c j‖ < (c i).re - ‖z i - c i‖)
    (h_step_15263 : ∀ θ : ℝ, aux_decl_332 (x θ).1 = ∏ i, (X - C (c i + exp (m * θ * I) * (z i - c i))))
    (hg : aux_sym_8435 R.K x g) : ∃ col : Fin d → ℕ, Monotone col ∧ auxDef_9720 col m g ∧
      ∀ p q i j, R.y (x 0) p = z i → R.y (x 0) q = z j → (col p = col q ↔ c i = c j) := by
  classical
  have h0 : aux_decl_332 (x 0).1 = ∏ i, (X - C (z i)) := by
    rw [h_step_15263 0]
    simp
  have hmem : ∀ p, ∃ i, z i = R.y (x 0) p := by
    intro p
    have aux_sym_398 : (aux_decl_332 (x 0).1).eval (R.y (x 0) p) = 0 := by
      rw [R.prod (x 0), Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
    rw [h0, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at aux_sym_398
    obtain ⟨i, -, hi⟩ := aux_sym_398
    refine ⟨i, ?_⟩
    simp only [eval_sub, eval_X, eval_C] at hi
    exact (sub_eq_zero.mp hi).symm
  choose σ hσ using hmem
  have h_step_25961 : Function.Injective σ := by
    intro p q h
    apply (R.sorted (x 0)).injective
    show toLex ((R.y (x 0) p).re, (R.y (x 0) p).im) = toLex ((R.y (x 0) q).re, (R.y (x 0) q).im)
    rw [← hσ p, ← hσ q, h]
  have h_step_30532 : Function.Bijective σ := Finite.injective_iff_bijective.mp h_step_25961
  have hstrict : ∀ i j, c i ≠ c j → (c i).re < (c j).re ∨ (c j).re < (c i).re := by
    intro i j hij
    rcases hsep i j hij with h | h
    · left; linarith [norm_nonneg (z i - c i), norm_nonneg (z j - c j)]
    · right; linarith [norm_nonneg (z i - c i), norm_nonneg (z j - c j)]
  have h_step_24498 : ∀ p q, complexFinsetCardDef_7 c (c (σ p)) = complexFinsetCardDef_7 c (c (σ q)) → c (σ p) = c (σ q) := by
    intro p q h
    by_contra aux_sym_8036
    rcases hstrict _ _ aux_sym_8036 with hl | hl
    · exact (lt_of_complex_lem_4 c _ hl).ne h
    · exact (lt_of_complex_lem_4 c _ hl).ne' h
  have hmono : Monotone fun p => complexFinsetCardDef_7 c (c (σ p)) := by
    intro p q hpq
    apply le_of_complex_lem_63
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have aux_sym_8036 : c (σ p) ≠ c (σ q) := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have h_step_33460 := aux_le_lem_5050 R (x 0) hpq
    rw [← hσ p, ← hσ q] at h_step_33460
    have bp := norm_le_of_complex_lem_98 (z (σ p)) (c (σ p))
    have aux_sym_9084 := norm_le_of_complex_lem_98 (z (σ q)) (c (σ q))
    rcases hsep _ _ aux_sym_8036 with h | h
    · linarith [norm_nonneg (z (σ p) - c (σ p)), norm_nonneg (z (σ q) - c (σ q))]
    · linarith
  have h_step_16621 : ∀ p q, complexFinsetCardDef_7 c (c (σ p)) < complexFinsetCardDef_7 c (c (σ q)) →
      (c (σ p)).re + ‖R.y (x 0) p - c (σ p)‖ < (c (σ q)).re - ‖R.y (x 0) q - c (σ q)‖ := by
    intro p q hpq
    have aux_sym_8036 : c (σ p) ≠ c (σ q) := fun h => by rw [h] at hpq; exact lt_irrefl _ hpq
    rw [← hσ p, ← hσ q]
    rcases hsep _ _ aux_sym_8036 with h | h
    · exact h
    · exfalso
      have aux_sym_8919 : (c (σ q)).re < (c (σ p)).re := by
        linarith [norm_nonneg (z (σ p) - c (σ p)), norm_nonneg (z (σ q) - c (σ q))]
      exact absurd (lt_of_complex_lem_4 c _ aux_sym_8919) (not_lt.mpr hpq.le)
  have aux_sym_8200 : ∀ θ : ℝ, aux_decl_332 (x θ).1 =
      ∏ p, (X - C (c (σ p) + exp (m * θ * I) * (R.y (x 0) p - c (σ p)))) := by
    intro θ
    rw [h_step_15263 θ]
    exact (Fintype.prod_bijective σ h_step_30532 _ _ (fun p => by rw [← hσ p])).symm
  refine ⟨fun p => complexFinsetCardDef_7 c (c (σ p)), hmono,
    hB d R x (fun p => complexFinsetCardDef_7 c (c (σ p))) (fun p => c (σ p)) m g hx hmono h_step_24498 h_step_16621 aux_sym_8200 hg, ?_⟩
  intro p q i j hp hq
  have hi : i = σ p := hz (hp.symm.trans (hσ p).symm)
  have hj : j = σ q := hz (hq.symm.trans (hσ q).symm)
  subst hi hj
  exact ⟨h_step_24498 p q, fun h => by simp only [h]⟩

end aux_sym_5167.aux_sym_7962.AuxNs5779.PolyComplexNs17
