module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart22
public import Proofs.ConvexMeasure.AbelianHeightsConvexMeasurePred6

@[expose] public section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Cardinal

variable {ι : Type} {P : Ideal (MvPolynomial ι ℂ)} {d : ℕ}

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_906 (E : Polynomial (MvPolynomial (Fin d) ℂ))
    (coord : Fin d → MvPolynomial ι ℂ) (i : ι) (x : ι → ℂ) :
    eval x ((E.map (eval₂Hom C coord)).eval (X i)) =
      mvpolyPolyMvpolyDef_266 E (fun j => eval x (coord j)) (x i) := by
  have hcomp : (eval x).comp (eval₂Hom C coord) =
      eval (fun j => eval x (coord j)) := by
    ext <;> simp
  rw [mvpolyPolyMvpolyDef_266, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, hcomp, eval_X]

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_200 [Fintype ι] (hP : P.IsPrime)
    (E : Polynomial (MvPolynomial (Fin d) ℂ))
    (coord : Fin d → MvPolynomial ι ℂ) (i : ι)
    (hE : ∀ x ∈ zeroLocus ℂ P, mvpolyPolyMvpolyDef_266 E (fun j => eval x (coord j)) (x i) = 0) :
    (E.map (eval₂Hom C coord)).eval (X i) ∈ P := by
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P, mem_vanishingIdeal_iff]
  intro x hx
  change eval x _ = 0
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_906]
  exact hE x hx

private lemma ideal_eq_of_mvpoly_poly_lem_70 (coord : Fin d → MvPolynomial ι ℂ)
    (R : MvPolynomial (Fin d) ℂ) :
    aeval (fun j => Ideal.Quotient.mk P (coord j)) R = Ideal.Quotient.mk P (aeval coord R) :=
  (DFunLike.congr_fun (comp_aeval coord (Ideal.Quotient.mkₐ ℂ P)) R).symm

private lemma mvpoly_poly_ideal_eq_lem_22 [Fintype ι] (hP : P.IsPrime)
    (coord : Fin d → MvPolynomial ι ℂ) (hint : IsMvpolyPolyPropPred18 P coord) :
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
    obtain ⟨E, h_le_hyp_2016, hE⟩ := hint i
    refine ⟨E.map φ, h_le_hyp_2016.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ, ← Polynomial.hom_eval₂, ← Polynomial.eval_map,
      Ideal.Quotient.eq_zero_iff_mem]
    exact polynomial_rings_mem_of_mvpoly_poly_lem_200 hP E coord i hE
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

private theorem polynomial_rings_eq_lem_5944 : MvpolyPolyIdealStruct200 := by
  intro ι _ P h d 𝒢 coord hP h𝒢 hint R hR hmem
  have := hP
  have : FaithfulSMul ℂ (MvPolynomial ι ℂ ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).mpr (algebraMap ℂ _).injective
  have hind : AlgebraicIndependent ℂ fun j => Ideal.Quotient.mk P (𝒢.coord j) := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro R' hR'
    by_contra coeff_ne_zero_of_val_lem
    apply h𝒢.2.2.2.1 R' coeff_ne_zero_of_val_lem
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← ideal_eq_of_mvpoly_poly_lem_70]
    exact hR'
  have hle : #(Fin d) ≤ Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ P) := hind.cardinalMk_le_trdeg
  have := mvpoly_poly_ideal_eq_lem_22 hP coord hint
  have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ
    (fun j => Ideal.Quotient.mk P (coord j)) hle
  have witt_subspace_eq_zero_lem_174 : aeval (fun j => Ideal.Quotient.mk P (coord j)) R = 0 :=
    (ideal_eq_of_mvpoly_poly_lem_70 coord R).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  exact hR (hbasis.1 (witt_subspace_eq_zero_lem_174.trans (map_zero _).symm))

public theorem polynomial_rings_eq_lem_3862 : MvpolyPolyIdealStruct192 := by
  intro ι _ P h d 𝒢 hP h𝒢
  filter_upwards [convex_measure_eq_lem_2598 ι P h d 𝒢 hP h𝒢] with a ha
  have hint := matrix_linear_eq_lem_3642 ι P d a ha
  exact ⟨polynomial_rings_eq_lem_5944 ι P h d 𝒢 (mvpolyPolyIdealDef_82 a) hP h𝒢 hint, hint⟩

end Arithmetic2.AbelianHeights
