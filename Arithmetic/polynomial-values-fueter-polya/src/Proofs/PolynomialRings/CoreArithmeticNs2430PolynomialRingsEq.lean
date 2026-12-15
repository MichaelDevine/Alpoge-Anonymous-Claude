module
public import Proofs.PolynomialRings.CoreArithmeticNs2430MvpolyPolyNat

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
open Polynomial

namespace PolynomialRingsNs2124

theorem polynomial_rings_eq_lem_3790 (G : ℚ[X][X]) (s t : ℚ) :
    G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ) s) t = G.evalEval s t := by
  rw [show G.evalEval s t = evalRingHom s (G.eval₂ (RingHom.id _) (C t)) from rfl, hom_eval₂, coe_evalRingHom,
    eval_C]
  congr 1

theorem poly_ne_zero_lem_60 {G : ℚ[X][X]} (hG : IsIrredEqPred G) : G ≠ 0 := by
  rintro rfl
  exact hG.ne_zero (Polynomial.map_zero _)

def polynomialRingsDef_1058 (a b : ℤ) (p : ℤ × ℤ) : Fin 2 → ℤ := ![p.1 - a, p.2 - b]

theorem inj_eq_lem_98 (a b : ℤ) : Function.Injective (polynomialRingsDef_1058 a b) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [polynomialRingsDef_1058, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (by omega) (by omega)

end PolynomialRingsNs2124

open PolynomialRingsNs2124 in
theorem polynomial_rings_le_lem_1576 : PolynomialRingsNs2124 := by
  intro V bound core_arithmetic_eq_lem_10088 core_arithmetic_le_lem_2438 h_step_hyp_6152 artin_galois_eq_lem_6676 polynomial_rings_eq_lem_3262 mvpoly_poly_supp_eq_lem_8 matrix_linear_exists_of_mvpoly_poly_lem_62 h_step_hyp_412 r g h_step_hyp_53530
    hg G a b N hG IsPolyCoeffNatDegLePred6 ⟨e, he, h_step_hyp_43076⟩ hN
  have hrhs : (0 : ℝ) ≤ V g * N ^ (1 / (g + 1) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)
  by_cases hfin : (IsAbsEqZeroPred10 G a b N).Finite
  swap
  · rw [Set.Infinite.ncard hfin]
    simpa using hrhs
  set G₁ := shift G (a : ℚ) (b : ℚ) with hG₁
  have h_step_hyp_22846 : IsIrredEqPred G₁ := h_step_hyp_6152 G a b hG
  have h_step_hyp_35956 : IsFinrankEventuallyPred G₁ e := artin_galois_eq_lem_6676 G a b e h_step_hyp_43076
  have h_step_hyp_32330 : IsCoeffEqZeroPred2 G₁ r := core_arithmetic_le_lem_2438 G a b r IsPolyCoeffNatDegLePred6
  have h_eq_hyp_6328 := hfin.image (polynomialRingsDef_1058 a b)
  have hcard : (IsAbsEqZeroPred10 G a b N).ncard = h_eq_hyp_6328.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ h_eq_hyp_6328, Set.ncard_image_of_injective _ (inj_eq_lem_98 a b)]
  rw [hcard]
  refine bound g 2 hg N hN {zmodDef_404 G₁} h_eq_hyp_6328.toFinset ?_ ?_ ?_
  · intro F hF
    rw [Set.mem_singleton_iff.mp hF]
    exact (mvpoly_poly_supp_eq_lem_8 G₁ r h_step_hyp_32330).trans h_step_hyp_53530
  · exact matrix_linear_exists_of_mvpoly_poly_lem_62 G₁ (poly_ne_zero_lem_60 h_step_hyp_22846)
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨p, ⟨hpa, h_le_hyp_4774, hpb, h_step_hyp_972, hp0⟩, rfl⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · show |((p.1 - a : ℤ) : ℝ)| ≤ N
        have : (0 : ℝ) ≤ ((p.1 - a : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hpa
        rw [abs_of_nonneg this]
        exact h_le_hyp_4774
      · show |((p.2 - b : ℤ) : ℝ)| ≤ N
        have : (0 : ℝ) ≤ ((p.2 - b : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hpb
        rw [abs_of_nonneg this]
        exact h_step_hyp_972
    · intro F hF
      rw [Set.mem_singleton_iff.mp hF]
      have matrix_linear_exists_lem_288 : (fun i => ((polynomialRingsDef_1058 a b p i : ℤ) : ℚ)) = ![((p.1 - a : ℤ) : ℚ), ((p.2 - b : ℤ) : ℚ)] := by
        funext i
        fin_cases i <;> rfl
      rw [matrix_linear_exists_lem_288, polynomial_rings_eq_lem_3262 ℚ G₁, polynomial_rings_eq_lem_3790, hG₁, core_arithmetic_eq_lem_10088]
      push_cast
      simpa using hp0
    · rintro ⟨q, ⟨i, hi⟩, -, hq⟩
      have polynomial_rings_eq_lem_1442 : MvPolynomial.aeval q (zmodDef_404 G₁) = 0 := hq _ (Set.mem_singleton _)
      have hqv : q = ![q 0, q 1] := by
        funext j
        fin_cases j <;> rfl
      rw [hqv, polynomial_rings_eq_lem_3262 ℚ[X] G₁] at polynomial_rings_eq_lem_1442
      obtain ⟨h0, h1⟩ := h_step_hyp_412 G₁ e (q 0) (q 1) h_step_hyp_22846 h_step_hyp_35956 he polynomial_rings_eq_lem_1442
      fin_cases i
      · exact absurd h0 (Nat.pos_iff_ne_zero.mp hi)
      · exact absurd h1 (Nat.pos_iff_ne_zero.mp hi)

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
