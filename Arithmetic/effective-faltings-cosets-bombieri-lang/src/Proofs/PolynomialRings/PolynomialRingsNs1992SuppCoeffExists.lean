import Proofs.PolynomialRings.PolynomialRingsNs1992PolynomialRingsNs1378

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992

variable {σ φ K : Type} [Field K] {w : σ → ℕ} {u : φ → ℕ}

private lemma supp_coeff_exists_of_mvpoly_poly_lem_12 {c d : Polynomial (MvPolynomial σ K)} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ ((c * d).coeff i).support) :
    ∃ j k, ∃ m₁ ∈ (c.coeff j).support, ∃ m₂ ∈ (d.coeff k).support, m = m₁ + m₂ := by
  classical
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  exact ⟨x.1, x.2, m₁, hm₁, m₂, hm₂, rfl⟩

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_332 {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : IsMvpolyPolyPropPred156 w u F y) (hF' : IsMvpolyPolyPropPred156 w u F' y) : IsMvpolyPolyPropPred156 w u (F + F') y := by
  classical
  intro β i m hm
  have matrix_linear_le_lem_250 : ((F + F').coeff β).coeff i = (F.coeff β).coeff i + (F'.coeff β).coeff i := by simp
  rw [matrix_linear_le_lem_250] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  exacts [hF β i m hm, hF' β i m hm]

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_444 {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : IsMvpolyPolyPropPred156 w u F y) : IsMvpolyPolyPropPred156 w u (-F) y := by
  intro β i m hm
  rw [coeff_neg, Polynomial.coeff_neg, support_neg] at hm
  exact hF β i m hm

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_668 {β : φ →₀ ℕ} {c : Polynomial (MvPolynomial σ K)} {y : ℕ}
    (hc : ∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) :
    IsMvpolyPolyPropPred156 w u (monomial β c) y := by
  classical
  intro γ i m hm
  rw [coeff_monomial] at hm
  split_ifs at hm with h
  · exact h ▸ hc i m hm
  · simp at hm

private def PolynomialRingsNs1546 (w : σ → ℕ) (u a : φ → ℕ) (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (y : ℕ) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))) : Prop :=
  ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ IsMvpolyPolyPropPred156 w u R y

variable {a : φ → ℕ} {G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}

private lemma mvpoly_poly_eq_lem_1992 : PolynomialRingsNs1546 w u a G y 0 :=
  ⟨0, by simp, by simp, fun β i m hm => by simp at hm⟩

private lemma PolynomialRingsNs1546.add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : PolynomialRingsNs1546 w u a G y F) (hF' : PolynomialRingsNs1546 w u a G y F') : PolynomialRingsNs1546 w u a G y (F + F') := by
  classical
  obtain ⟨R, hR, h_step_hyp_46990, h_le_hyp_2508⟩ := hF
  obtain ⟨R', hR', h_mem_hyp_2924, h_step_hyp_29616⟩ := hF'
  refine ⟨R + R', fun β hβ => ?_, ?_, polynomial_rings_prop_of_mvpoly_poly_lem_332 h_le_hyp_2508 h_step_hyp_29616⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ | hβ
    exacts [hR β hβ, hR' β hβ]
  · rw [add_sub_add_comm]
    exact add_mem h_step_hyp_46990 h_mem_hyp_2924

private lemma PolynomialRingsNs1546.mvpoly_poly_eq_lem_14 {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : PolynomialRingsNs1546 w u a G y F) : PolynomialRingsNs1546 w u a G y (-F) := by
  obtain ⟨R, hR, h_step_hyp_46990, h_le_hyp_2508⟩ := hF
  refine ⟨-R, fun β hβ => hR β (by rwa [support_neg] at hβ), ?_, polynomial_rings_prop_of_mvpoly_poly_lem_444 h_le_hyp_2508⟩
  rw [neg_sub_neg, ← neg_sub]
  exact neg_mem h_step_hyp_46990

private lemma PolynomialRingsNs1546.polynomial_rings_prop_of_mvpoly_poly_lem_1022 {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF' : PolynomialRingsNs1546 w u a G y F') (h : F - F' ∈ Ideal.span (Set.range G)) : PolynomialRingsNs1546 w u a G y F := by
  obtain ⟨R, hR, h_step_hyp_46990, h_le_hyp_2508⟩ := hF'
  refine ⟨R, hR, ?_, h_le_hyp_2508⟩
  rw [← sub_add_sub_cancel F F' R]
  exact add_mem h h_step_hyp_46990

private lemma sum_mem_of_mvpoly_poly_lem_104 {ι : Type} (s : Finset ι) (F : ι → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (hF : ∀ i ∈ s, PolynomialRingsNs1546 w u a G y (F i)) : PolynomialRingsNs1546 w u a G y (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => PolynomialRingsNs1546.add) mvpoly_poly_eq_lem_1992 hF

private lemma mvpoly_poly_supp_le_lem_12 {g : ℕ} (hG : IsSuppMvpolyPolyLtPred u a g G) (h_le_hyp_724 : ∀ v, IsMvpolyPolyPropPred156 w u (G v) g)
    (n : ℕ) : ∀ (β : φ →₀ ℕ) (c : Polynomial (MvPolynomial σ K)), weight u β = n →
      (∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) → PolynomialRingsNs1546 w u a G y (monomial β c) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β c h_le_hyp_8284 hc
  by_cases prod_prop_lem : ∀ v, β v < a v
  · refine ⟨monomial β c, fun γ hγ => ?_, by simp, polynomial_rings_prop_of_mvpoly_poly_lem_668 hc⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact prod_prop_lem
  push Not at prod_prop_lem
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := prod_prop_lem
  obtain ⟨hav, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := hG.2 v
  set β' := β - Finsupp.single v (a v)
  have hβ : β = β' + Finsupp.single v (a v) := (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr core_arithmetic_eq_lem_15176)).symm
  have h_step_hyp_55350 : weight u β = weight u β' + g := by
    rw [hβ, map_add, weight_single, smul_eq_mul, hav]
  set H := G v - X v ^ a v
  have hsplit : monomial β c = monomial β' c * G v - ∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ) := by
    simp_rw [← monomial_mul_monomial, ← Finset.mul_sum, ← as_sum, H, mul_sub, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      ← hβ, sub_sub_cancel]
  have hsum : PolynomialRingsNs1546 w u a G y (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) := by
    refine sum_mem_of_mvpoly_poly_lem_104 _ _ fun γ hγ => ?_
    have h_step_hyp_10646 := polynomial_rings_le_of_mvpoly_poly_lem_152 γ hγ
    have coeff_ne_zero_of_val_lem : Finsupp.single v (a v) ≠ γ := by
      rintro rfl
      rw [weight_single, smul_eq_mul, hav] at h_step_hyp_10646
      exact lt_irrefl _ h_step_hyp_10646
    have h_coeff_hyp_36 : H.coeff γ = (G v).coeff γ := by
      simp [H, coeff_X_pow, coeff_ne_zero_of_val_lem]
    refine ih _ ?_ _ _ rfl fun i m hm => ?_
    · rw [← h_le_hyp_8284, map_add, h_step_hyp_55350]
      omega
    obtain ⟨j, k, m₁, hm₁, m₂, hm₂, rfl⟩ := supp_coeff_exists_of_mvpoly_poly_lem_12 hm
    have h₁ := hc j m₁ hm₁
    have h₂ := h_le_hyp_724 v γ k m₂ (h_coeff_hyp_36 ▸ hm₂)
    rw [map_add, map_add]
    omega
  rw [hsplit]
  refine hsum.mvpoly_poly_eq_lem_14.polynomial_rings_prop_of_mvpoly_poly_lem_1022 ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

theorem polynomial_rings_eq_lem_6972 : IsMvpolyPolyIdealExistsPred146 := by
  intro σ φ K _ _ w u a g y G F hG h_le_hyp_724 hF
  classical
  rw [as_sum F]
  exact sum_mem_of_mvpoly_poly_lem_104 _ _ fun β _ => mvpoly_poly_supp_le_lem_12 hG h_le_hyp_724 _ β _ rfl fun i m hm => hF β i m hm

end Arithmetic2.PolynomialRingsNs1992
