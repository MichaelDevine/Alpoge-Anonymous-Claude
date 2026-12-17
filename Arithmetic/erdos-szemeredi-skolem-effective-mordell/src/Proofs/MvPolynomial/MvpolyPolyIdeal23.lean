module
public import Proofs.MvPolynomial.MvpolyPolySubmoduleLe3
public import Proofs.Measure.MeasureMvpolyPoly2

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial Cardinal

variable {ι : Type} {P : Ideal (MvPolynomial ι ℂ)} {d : ℕ}

private lemma eval_of_mvpoly_poly_lem_2 (E : Polynomial (MvPolynomial (Fin d) ℂ))
    (coord : Fin d → MvPolynomial ι ℂ) (i : ι) (x : ι → ℂ) :
    eval x ((E.map (eval₂Hom C coord)).eval (X i)) =
      auxDef_8561 E (fun j => eval x (coord j)) (x i) := by
  have hcomp : (eval x).comp (eval₂Hom C coord) =
      eval (fun j => eval x (coord j)) := by
    ext <;> simp
  rw [auxDef_8561, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, hcomp, eval_X]

private lemma eval_mem_of_mvpoly_poly_lem_2 [Fintype ι] (hP : P.IsPrime)
    (E : Polynomial (MvPolynomial (Fin d) ℂ))
    (coord : Fin d → MvPolynomial ι ℂ) (i : ι)
    (hE : ∀ x ∈ zeroLocus ℂ P, auxDef_8561 E (fun j => eval x (coord j)) (x i) = 0) :
    (E.map (eval₂Hom C coord)).eval (X i) ∈ P := by
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P, mem_vanishingIdeal_iff]
  intro x hx
  change eval x _ = 0
  rw [eval_of_mvpoly_poly_lem_2]
  exact hE x hx

private lemma ideal_aeval_eq_of_mvpoly_lem_11 (coord : Fin d → MvPolynomial ι ℂ)
    (R : MvPolynomial (Fin d) ℂ) :
    aeval (fun j => Ideal.Quotient.mk P (coord j)) R = Ideal.Quotient.mk P (aeval coord R) :=
  (DFunLike.congr_fun (comp_aeval coord (Ideal.Quotient.mkₐ ℂ P)) R).symm

private lemma mvpoly_ideal_lem_4 [Fintype ι] (hP : P.IsPrime)
    (coord : Fin d → MvPolynomial ι ℂ) (hint : mvpolyPolyIdealDef_2 P coord) :
    Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range fun j => Ideal.Quotient.mk P (coord j)))
      (MvPolynomial ι ℂ ⧸ P) := by
  set S := Algebra.adjoin ℂ (Set.range fun j => Ideal.Quotient.mk P (coord j))
  let φ : MvPolynomial (Fin d) ℂ →+* S := eval₂Hom (algebraMap ℂ S) fun j =>
    ⟨Ideal.Quotient.mk P (coord j), Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hφ : (algebraMap S (MvPolynomial ι ℂ ⧸ P)).comp φ =
      (Ideal.Quotient.mk P).comp (eval₂Hom C coord) := by
    ext
    · simp [φ]
      rfl
    · simp [φ]
  have hX : ∀ i, IsIntegral S (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, h_step_7437, hE⟩ := hint i
    refine ⟨E.map φ, h_step_7437.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ, ← Polynomial.hom_eval₂, ← Polynomial.eval_map,
      Ideal.Quotient.eq_zero_iff_mem]
    exact eval_mem_of_mvpoly_poly_lem_2 hP E coord i hE
  constructor
  intro a
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hc : Ideal.Quotient.mk P (C c) = algebraMap S _ (algebraMap ℂ S c) := by
      rw [← IsScalarTower.algebraMap_apply]; rfl
    rw [hc]
    exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul]; exact hp.mul (hX i)

private theorem aux_lem_26509 : mvpolyIdealComplexDef_62 := by
  intro ι _ P h d 𝒢 coord hP h𝒢 hint R hR hmem
  have := hP
  have : FaithfulSMul ℂ (MvPolynomial ι ℂ ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).mpr (algebraMap ℂ _).injective
  have hind : AlgebraicIndependent ℂ fun j => Ideal.Quotient.mk P (𝒢.coord j) := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro R' hR'
    by_contra aux_sym_8036
    apply h𝒢.2.2.2.1 R' aux_sym_8036
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← ideal_aeval_eq_of_mvpoly_lem_11]
    exact hR'
  have hle : #(Fin d) ≤ Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ P) := hind.cardinalMk_le_trdeg
  have := mvpoly_ideal_lem_4 hP coord hint
  have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ
    (fun j => Ideal.Quotient.mk P (coord j)) hle
  have aux_sym_6647 : aeval (fun j => Ideal.Quotient.mk P (coord j)) R = 0 :=
    (ideal_aeval_eq_of_mvpoly_lem_11 coord R).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  exact hR (hbasis.1 (aux_sym_6647.trans (map_zero _).symm))

public theorem aux_lem_17384 : mvpolyIdealComplexDef_61 := by
  intro ι _ P h d 𝒢 hP h𝒢
  filter_upwards [aux_lem_11263 ι P h d 𝒢 hP h𝒢] with a ha
  have hint := aux_lem_8643 ι P d a ha
  exact ⟨aux_lem_26509 ι P h d 𝒢 (mvpolyComplexSumDef a) hP h𝒢 hint, hint⟩

end aux_sym_5167.aux_sym_6953
