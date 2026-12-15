module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPoly954

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {ι : Type} {d : ℕ}

public theorem polynomial_rings_eq_lem_4754 : IsPolynomialRingsEqPred32 := by
  intro hN hF ι _ P h d 𝒢 hP hpres g p hg
  obtain ⟨N, val_fld_4070, h_abs_le_hyp_118⟩ := hN ι P h d 𝒢 hP hpres g hg
  choose E h_le_hyp_2016 h_step_hyp_10822 using hpres.2.2.2.2.1
  filter_upwards [hF ι d 𝒢.coord E N h_le_hyp_2016 val_fld_4070 p] with a ha
  intro x hx hgx
  exact ha x ⟨fun i => h_step_hyp_10822 i x hx.1, h_abs_le_hyp_118 x hx.1 hgx⟩ hx.2

private lemma cont_eq_of_mvpoly_poly_lem_6 {Z : Type} [TopologicalSpace Z]
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) {s : Z → Fin d → ℂ} {y : Z → ℂ}
    (hs : Continuous s) (hy : Continuous y) : Continuous fun z => mvpolyPolyMvpolyDef_266 F (s z) (y z) := by
  have : (fun z => mvpolyPolyMvpolyDef_266 F (s z) (y z)) = fun z =>
      ∑ k ∈ Finset.range (F.natDegree + 1), eval (s z) (F.coeff k) * y z ^ k := by
    funext z
    rw [mvpolyPolyMvpolyDef_266, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [this]
  exact continuous_finsetSum _ fun k _ =>
    ((MvPolynomial.continuous_eval _).comp hs).mul (hy.pow k)

private lemma closed_prop_of_mvpoly_poly_lem_8 (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) :
    IsClosed (mvpolyPolyDef_954 coord E N) := by
  have hs : Continuous fun x : ι → ℂ => fun j => eval x (coord j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have : mvpolyPolyDef_954 coord E N =
      (⋂ i, {x | mvpolyPolyMvpolyDef_266 (E i) (fun j => eval x (coord j)) (x i) = 0}) ∩
        {x | eval (fun j => eval x (coord j)) N = 0} := by
    ext x
    simp [mvpolyPolyDef_954]
  rw [this]
  exact (isClosed_iInter fun i =>
    isClosed_eq (cont_eq_of_mvpoly_poly_lem_6 (E i) hs (continuous_apply i)) continuous_const).inter
    (isClosed_eq ((MvPolynomial.continuous_eval N).comp hs) continuous_const)

public theorem polynomial_rings_prop_lem_114 :
    IsPolynomialRingsEqPred1626 := by
  intro hA hB ι _ d coord E N hE hN p
  exact hA ι d _ p (closed_prop_of_mvpoly_poly_lem_8 coord E N)
    fun i₀ b => hB ι d coord E N hE hN p i₀ b

end Arithmetic2.AbelianHeights
