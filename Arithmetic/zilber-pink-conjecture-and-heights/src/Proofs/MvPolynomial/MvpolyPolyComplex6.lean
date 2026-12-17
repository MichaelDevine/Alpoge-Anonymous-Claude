module
public import Proofs.Measure.MeasureMvpolyPoly9

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {ι : Type} {d : ℕ}

public theorem aux_lem_21464 : auxDef_531 := by
  intro hN hF ι _ P h d 𝒢 hP hpres g p hg
  obtain ⟨N, aux_sym_6804, h_step_21100⟩ := hN ι P h d 𝒢 hP hpres g hg
  choose E h_step_7437 h_step_9502 using hpres.2.2.2.2.1
  filter_upwards [hF ι d 𝒢.coord E N h_step_7437 aux_sym_6804 p] with a ha
  intro x hx hgx
  exact ha x ⟨fun i => h_step_9502 i x hx.1, h_step_21100 x hx.1 hgx⟩ hx.2

private lemma continuous_of_mvpoly_poly_lem_2 {Z : Type} [TopologicalSpace Z]
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) {s : Z → Fin d → ℂ} {y : Z → ℂ}
    (hs : Continuous s) (hy : Continuous y) : Continuous fun z => auxDef_8561 F (s z) (y z) := by
  have : (fun z => auxDef_8561 F (s z) (y z)) = fun z =>
      ∑ k ∈ Finset.range (F.natDegree + 1), eval (s z) (F.coeff k) * y z ^ k := by
    funext z
    rw [auxDef_8561, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [this]
  exact continuous_finsetSum _ fun k _ =>
    ((MvPolynomial.continuous_eval _).comp hs).mul (hy.pow k)

private lemma of_mvpoly_poly_lem_114 (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) :
    IsClosed (mvpolyPolyComplexDef_29 coord E N) := by
  have hs : Continuous fun x : ι → ℂ => fun j => eval x (coord j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have : mvpolyPolyComplexDef_29 coord E N =
      (⋂ i, {x | auxDef_8561 (E i) (fun j => eval x (coord j)) (x i) = 0}) ∩
        {x | eval (fun j => eval x (coord j)) N = 0} := by
    ext x
    simp [mvpolyPolyComplexDef_29]
  rw [this]
  exact (isClosed_iInter fun i =>
    isClosed_eq (continuous_of_mvpoly_poly_lem_2 (E i) hs (continuous_apply i)) continuous_const).inter
    (isClosed_eq ((MvPolynomial.continuous_eval N).comp hs) continuous_const)

public theorem aux_lem_1719 :
    auxDef_13599 := by
  intro hA hB ι _ d coord E N hE hN p
  exact hA ι d _ p (of_mvpoly_poly_lem_114 coord E N)
    fun i₀ b => hB ι d coord E N hE hN p i₀ b

end aux_sym_5167.aux_sym_6953
