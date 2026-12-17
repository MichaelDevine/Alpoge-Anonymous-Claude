import Proofs.MvPolynomial.MvpolyPolyFinrank14

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444

variable {σ φ K : Type} [Field K] {w : σ → ℕ} {u : φ → ℕ}

private lemma coeff_eq_of_mvpoly_poly_lem_8 {c d : Polynomial (MvPolynomial σ K)} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ ((c * d).coeff i).support) :
    ∃ j k, ∃ m₁ ∈ (c.coeff j).support, ∃ m₂ ∈ (d.coeff k).support, m = m₁ + m₂ := by
  classical
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  exact ⟨x.1, x.2, m₁, hm₁, m₂, hm₂, rfl⟩

private lemma of_mvpoly_poly_lem_30 {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : mvpolyPolyCoeffDef_19 w u F y) (hF' : mvpolyPolyCoeffDef_19 w u F' y) : mvpolyPolyCoeffDef_19 w u (F + F') y := by
  classical
  intro β i m hm
  have aux_sym_1264 : ((F + F').coeff β).coeff i = (F.coeff β).coeff i + (F'.coeff β).coeff i := by simp
  rw [aux_sym_1264] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  exacts [hF β i m hm, hF' β i m hm]

private lemma of_mvpoly_poly_lem_39 {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : mvpolyPolyCoeffDef_19 w u F y) : mvpolyPolyCoeffDef_19 w u (-F) y := by
  intro β i m hm
  rw [coeff_neg, Polynomial.coeff_neg, support_neg] at hm
  exact hF β i m hm

private lemma of_mvpoly_poly_lem_68 {β : φ →₀ ℕ} {c : Polynomial (MvPolynomial σ K)} {y : ℕ}
    (hc : ∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) :
    mvpolyPolyCoeffDef_19 w u (monomial β c) y := by
  classical
  intro γ i m hm
  rw [coeff_monomial] at hm
  split_ifs at hm with h
  · exact h ▸ hc i m hm
  · simp at hm

private def AuxNs4490 (w : σ → ℕ) (u a : φ → ℕ) (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (y : ℕ) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))) : Prop :=
  ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ mvpolyPolyCoeffDef_19 w u R y

variable {a : φ → ℕ} {G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}

private lemma aux_lem_25363 : AuxNs4490 w u a G y 0 :=
  ⟨0, by simp, by simp, fun β i m hm => by simp at hm⟩

private lemma AuxNs4490.add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : AuxNs4490 w u a G y F) (hF' : AuxNs4490 w u a G y F') : AuxNs4490 w u a G y (F + F') := by
  classical
  obtain ⟨R, hR, h_step_41516, h_step_9160⟩ := hF
  obtain ⟨R', hR', h_step_37832, h_step_26168⟩ := hF'
  refine ⟨R + R', fun β hβ => ?_, ?_, of_mvpoly_poly_lem_30 h_step_9160 h_step_26168⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ | hβ
    exacts [hR β hβ, hR' β hβ]
  · rw [add_sub_add_comm]
    exact add_mem h_step_41516 h_step_37832

private lemma AuxNs4490.aux_sym_191 {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : AuxNs4490 w u a G y F) : AuxNs4490 w u a G y (-F) := by
  obtain ⟨R, hR, h_step_41516, h_step_9160⟩ := hF
  refine ⟨-R, fun β hβ => hR β (by rwa [support_neg] at hβ), ?_, of_mvpoly_poly_lem_39 h_step_9160⟩
  rw [neg_sub_neg, ← neg_sub]
  exact neg_mem h_step_41516

private lemma AuxNs4490.of_mvpoly_poly_lem_111 {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF' : AuxNs4490 w u a G y F') (h : F - F' ∈ Ideal.span (Set.range G)) : AuxNs4490 w u a G y F := by
  obtain ⟨R, hR, h_step_41516, h_step_9160⟩ := hF'
  refine ⟨R, hR, ?_, h_step_9160⟩
  rw [← sub_add_sub_cancel F F' R]
  exact add_mem h h_step_41516

private lemma sum_mem_of_mvpoly_poly_lem_3 {ι : Type} (s : Finset ι) (F : ι → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (hF : ∀ i ∈ s, AuxNs4490 w u a G y (F i)) : AuxNs4490 w u a G y (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => AuxNs4490.add) aux_lem_25363 hF

private lemma mvpoly_poly_le_lem_2 {g : ℕ} (hG : mvpolyDef_264 u a g G) (h_step_2695 : ∀ v, mvpolyPolyCoeffDef_19 w u (G v) g)
    (n : ℕ) : ∀ (β : φ →₀ ℕ) (c : Polynomial (MvPolynomial σ K)), weight u β = n →
      (∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) → AuxNs4490 w u a G y (monomial β c) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β c h_step_29713 hc
  by_cases aux_sym_903 : ∀ v, β v < a v
  · refine ⟨monomial β c, fun γ hγ => ?_, by simp, of_mvpoly_poly_lem_68 hc⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact aux_sym_903
  push Not at aux_sym_903
  obtain ⟨v, aux_sym_6589⟩ := aux_sym_903
  obtain ⟨hav, aux_sym_8976⟩ := hG.2 v
  set β' := β - Finsupp.single v (a v)
  have hβ : β = β' + Finsupp.single v (a v) := (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr aux_sym_6589)).symm
  have h_step_49006 : weight u β = weight u β' + g := by
    rw [hβ, map_add, weight_single, smul_eq_mul, hav]
  set H := G v - X v ^ a v
  have hsplit : monomial β c = monomial β' c * G v - ∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ) := by
    simp_rw [← monomial_mul_monomial, ← Finset.mul_sum, ← as_sum, H, mul_sub, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      ← hβ, sub_sub_cancel]
  have hsum : AuxNs4490 w u a G y (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) := by
    refine sum_mem_of_mvpoly_poly_lem_3 _ _ fun γ hγ => ?_
    have h_step_9361 := aux_sym_8976 γ hγ
    have aux_sym_8036 : Finsupp.single v (a v) ≠ γ := by
      rintro rfl
      rw [weight_single, smul_eq_mul, hav] at h_step_9361
      exact lt_irrefl _ h_step_9361
    have h_step_27416 : H.coeff γ = (G v).coeff γ := by
      simp [H, coeff_X_pow, aux_sym_8036]
    refine ih _ ?_ _ _ rfl fun i m hm => ?_
    · rw [← h_step_29713, map_add, h_step_49006]
      omega
    obtain ⟨j, k, m₁, hm₁, m₂, hm₂, rfl⟩ := coeff_eq_of_mvpoly_poly_lem_8 hm
    have h₁ := hc j m₁ hm₁
    have h₂ := h_step_2695 v γ k m₂ (h_step_27416 ▸ hm₂)
    rw [map_add, map_add]
    omega
  rw [hsplit]
  refine hsum.aux_sym_191.of_mvpoly_poly_lem_111 ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

theorem aux_lem_31380 : mvpolyPolyIdealDef_19 := by
  intro σ φ K _ _ w u a g y G F hG h_step_2695 hF
  classical
  rw [as_sum F]
  exact sum_mem_of_mvpoly_poly_lem_3 _ _ fun β _ => mvpoly_poly_le_lem_2 hG h_step_2695 _ β _ rfl fun i m hm => hF β i m hm

end aux_sym_5167.aux_sym_9444
