import Proofs.LinearRecurrence.WittSubspaceLawsNs2AbelianHeights36
import Proofs.LinearRecurrence.WittSubspaceLawsNs2LinearRecurrenceMvpoly

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2)

variable {B Y : Type} [TopologicalSpace Y] {n : ℕ}

def polynomialRingsDef_202 (l : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 Y n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) : Subalgebra ℂ (Y → ℂ) where
  carrier := {f | U.MatrixLinearNs1264 f}
  mul_mem' hf hg := ((l n Y U hU).2.1 _ _ hf hg).2
  add_mem' hf hg := ((l n Y U hU).2.1 _ _ hf hg).1
  algebraMap_mem' c := (l n Y U hU).2.2.1 _ _ ((l n Y U hU).1 (MvPolynomial.C c)) fun _ _ => MvPolynomial.eval_C c

theorem polynomial_rings_eq_lem_2412 {T : MatrixLinearNs626 Y n} {S : Subalgebra ℂ (B → ℂ)} {q : Y → B} {t : Y → ℂ}
    (hS : ∀ f ∈ S, T.ComplexAnalyticNs154 fun z => f (q z)) (ht : T.ComplexAnalyticNs154 t) (Q : S[X]) :
    T.ComplexAnalyticNs154 fun z => Q.eval₂ (abelianHeightsDef_36 S (q z)) (t z) := fun O σ hσ => by
  simp only [eval₂_eq_sum_range, Function.comp_def]
  exact DifferentiableOn.fun_sum fun i _ => (hS _ (Q.coeff i).2 O σ hσ).mul ((ht O σ hσ).pow i)

theorem polynomial_rings_lt_lem_140 : IsLinearRecurrenceEqPred118 := by
  intro l e polynomial_rings_iff_lem_218 du tensorPower fb matrixLinearDef_666 g B _ U C G hg hU hC hc
  have hk : 0 < 2 * g := by omega
  obtain ⟨u, E, Q, N, hu, H⟩ := submodule_exists_lem_74 e polynomial_rings_iff_lem_218 du hg (polynomialRingsDef_202 l.matrix_linear_prop_of_norm_lem_16 hU)
    (fun x => ⟨(hC x).1, (hC x).2.1, (hC x).2.2.1⟩) hc
  choose φ f a D matrix_linear_eq_lem_8968 ha hE H using H
  have hsum : ∀ x t, ∑ i : Fin (E.natDegree + 1), (E.coeff i).1 x * t ^ (i : ℕ) = E.eval₂ (abelianHeightsDef_36 _ x) t := fun x t => by
    rw [eval₂_eq_sum_range, Finset.sum_range]
    rfl
  obtain ⟨T, hT, hp, hY, hB, coeff_ne_zero_of_val_lem, h_step_hyp_61992⟩ := matrixLinearDef_666 _ _ E.natDegree B U u (fun i => (E.coeff i).1) hk hU hu
    (fun i => (E.coeff i).2) fun x _ => ⟨by
      obtain ⟨t, ht⟩ := hE x
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum x t ▸ ht)
      exact ⟨i, left_ne_zero_of_mul hi⟩, fun t ht => (H x t (hsum x t ▸ ht)).1⟩
  replace H := fun (z : B × ℂ × ℂ) (hz : z ∈ T.Ω) => H z.1 z.2.1 (hsum z.1 z.2.1 ▸ coeff_ne_zero_of_val_lem z hz)
  have ht : T.ComplexAnalyticNs154 fun z => z.2.1 := by simpa [hp] using ((l.matrix_linear_prop_of_norm_lem_16 2 _ T hT.2.1).1 (MvPolynomial.X 1)).1
  have hQ := polynomial_rings_eq_lem_2412 (S := polynomialRingsDef_202 l.matrix_linear_prop_of_norm_lem_16 hU) (fun f hf => hB f hf.1) ht
  let h (i : Fin g) (z : B × ℂ × ℂ) : ℂ :=
    (∑ j, (N i j).eval₂ (abelianHeightsDef_36 _ z.1) z.2.1 * z.2.2 ^ (j : ℕ)) / (Q i).eval₂ (abelianHeightsDef_36 _ z.1) z.2.1
  have hh : ∀ i, T.ComplexAnalyticNs154 (h i) := fun i O σ hσ =>
    (DifferentiableOn.fun_sum fun j _ => (hQ (N i j) O σ hσ).mul ((hY.1 O σ hσ).pow j)).mul
      ((hQ (Q i) O σ hσ).inv fun ξ hξ => ((H _ (hσ.2.2 ξ hξ).1).2 i).1)
  refine ⟨T, h, hT, hh, fun x hx M hM => ?_⟩
  have hF := ((tensorPower 0 B _ U T Prod.fst hT).2.2 x hx).1
  obtain ⟨w, hw, hbij⟩ := linear_recurrence_prop_of_mvpoly_poly_lem_6 e.val_fld_3280 e.wittSubspaceDef_970 (e.val_fld_2382.1 g _ (hC x).1) hk (matrix_linear_eq_lem_8968 x).1
    (matrix_linear_eq_lem_8968 x).2.1 (hC x).2.2.2 hx (matrix_linear_eq_lem_8968 x).2.2.1 hp h_step_hyp_61992 fun z hz => (H z hz).1
  refine fb g _ (C x) (φ x) (f x) (a x) (D x) M _ _ w h (hC x).1 (hC x).2.2.2 hk (matrix_linear_eq_lem_8968 x).1 (matrix_linear_eq_lem_8968 x).2.1 (ha x) hM hF hbij
    ((l.matrix_linear_prop_of_norm_lem_16 1 _ _ hF).2.2.1 _ _ (hT.polynomial_rings_prop_lem_224 l.slice hx hY) fun z hz => (hw z hz).2.symm)
    fun i => ⟨hT.polynomial_rings_prop_lem_498 l.slice hx (hh i), fun z hz => ?_⟩
  obtain rfl : z.1 = x := hz.2
  have hz' : (mvpolyPolyAbsDef_26 U T Prod.fst z.1).p z 0 = z.2.1 := by simp [mvpolyPolyAbsDef_26, hp]
  rw [hz', ← ((H z hz.1).2 i).2 (w z) (hw z hz).1, (hw z hz).2]

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
