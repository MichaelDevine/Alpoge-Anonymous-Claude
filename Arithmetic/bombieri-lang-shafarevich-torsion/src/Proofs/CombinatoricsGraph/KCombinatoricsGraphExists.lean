import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.CoreArithmetic.KCoreArithmeticEq
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRings94
import Proofs.CoreArithmetic.KConvexMeasureNs1594

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : PolynomialRingsStruct384 n → k} {a a' b b' : PolynomialRingsStruct384 n}
open PolynomialRingsNs410.PolynomialRingsNs458

theorem combinatorics_graph_exists_lem_46 (E : ℚ → k) {β : PolynomialRingsStruct384 n} (h : 4 • β ∈ MatrixLinearNs2444 n) : ∃ (i : MatrixLinearNs1568 n 4) (t : ℚ),
    ∀ θ, PolynomialRingsNs1700 2 E θ → ∀ A, T E θ A β = E t * T E θ A (polynomialRingsDef_1072 i) := by
  obtain ⟨z, hz⟩ := polynomial_rings_iff_lem_140.1 h
  obtain ⟨i, hl, -⟩ := polynomial_rings_mem_lem_600 four_ne_zero hz
  obtain ⟨l, rfl⟩ : ∃ l, β = polynomialRingsDef_1072 i + l := ⟨β - polynomialRingsDef_1072 i, by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨i, l.1 ⬝ᵥ l.2 + IsMatrixSumEqPred2 (polynomialRingsDef_1072 i) l, fun θ h A => ?_⟩
  rw [T, T, ← add_assoc, h.convex_measure_exists_lem_240 _ l hl, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  simp only [polynomial_rings_eq_lem_4414, map_add, LinearMap.add_apply, polynomial_rings_eq_lem_3086 l A]
  congr 2
  ring

theorem combinatorics_graph_mem_lem_358 {β : PolynomialRingsStruct384 n} (h : 2 • β ∈ MatrixLinearNs2444 n) : 4 • β ∈ MatrixLinearNs2444 n := polynomial_rings_exists_lem_588 h

theorem combinatorics_graph_eq_lem_4824 (h : PolynomialRingsNs1700 2 E θ) (h' : PolynomialRingsNs1700 2 E θ') {c : k} (p : polynomialRingsDef_1212 4 E θ a = c • polynomialRingsDef_1212 4 E θ' a')
    {β : PolynomialRingsStruct384 n} (m : 4 • β ∈ MatrixLinearNs2444 n) : T E θ (4 • a) β = c * T E θ' (4 • a') β := by
  obtain ⟨i, t, e⟩ := combinatorics_graph_exists_lem_46 E m
  rw [e θ h, e θ' h', show T E θ (4 • a) (polynomialRingsDef_1072 i) = c * T E θ' (4 • a') (polynomialRingsDef_1072 i) from congrFun p i]
  ring

theorem combinatorics_graph_eq_lem_5744 (d : CoreArithmeticNs834 a) (d' : CoreArithmeticNs834 b) : CoreArithmeticNs834 (a + b) ∧ CoreArithmeticNs834 (a - b) ∧ CoreArithmeticNs834 (4 • a) := by
  obtain ⟨i, p⟩ := d
  obtain ⟨j, q⟩ := d'
  have p' : 2 ^ (i + j) • a ∈ MatrixLinearNs2444 n := by rw [add_comm, pow_add, mul_smul]; exact nsmul_mem p _
  have q' : 2 ^ (i + j) • b ∈ MatrixLinearNs2444 n := by rw [pow_add, mul_smul]; exact nsmul_mem q _
  exact ⟨⟨_, by rw [smul_add]; exact add_mem p' q'⟩, ⟨_, by rw [smul_sub]; exact sub_mem p' q'⟩,
    i, by rw [smul_comm]; exact nsmul_mem p 4⟩

theorem combinatorics_graph_exists_lem_180 (h : PolynomialRingsNs1700 2 E θ) (s : IsMultiplicativeSpectrumPoint θ) (d : CoreArithmeticNs834 a) : ∃ i, polynomialRingsDef_1212 4 E θ a i ≠ 0 := by
  obtain ⟨b, b₁, b₂⟩ := s _ (combinatorics_graph_eq_lem_5744 d d).2.2
  obtain ⟨i, t, e⟩ := combinatorics_graph_exists_lem_46 E (combinatorics_graph_mem_lem_358 b₁)
  exact ⟨i, right_ne_zero_of_mul ((e θ h (4 • a)).symm.trans_ne (mul_ne_zero (convex_measure_ne_zero_lem_100 h _) b₂))⟩

theorem core_arithmetic_prop_of_sum_lem_62 (E : ℚ → k) (β : Fin 4 → PolynomialRingsStruct384 n) (h₁ : ∀ j, 4 • β j ∈ MatrixLinearNs2444 n) (h₂ : 2 • ∑ j, β j ∈ MatrixLinearNs2444 n) :
    ∃ (κ : MatrixLinearNs1568 n 2 → k) (ι : MatrixLinearNs1568 n 2 → Fin 4 → MatrixLinearNs1568 n 4), ∀ θ, CombinatoricsGraphNs470 E θ → ∀ (A : Fin 4 → PolynomialRingsStruct384 n) (B : PolynomialRingsStruct384 n),
      ∑ j, A j = 2 • B → 2 ^ Fintype.card n * ∏ j, T E θ (A j) (β j) =
        ∑ b, κ b * ∏ j, T E θ (A j - B) (polynomialRingsDef_1072 (ι b j)) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = 2 • δ := ⟨(2 : ℚ)⁻¹ • ∑ j, β j, by module⟩
  choose ι u hu using fun (b : MatrixLinearNs1568 n 2) j => combinatorics_graph_exists_lem_46 E (β := β j - δ + polynomialRingsDef_1072 b) (by
    rw [smul_add, smul_sub]
    exact add_mem (sub_mem (h₁ j) (by rwa [show 4 • δ = 2 • 2 • δ by module, ← hδ]))
      (combinatorics_graph_mem_lem_358 (polynomial_rings_ne_zero_lem_242 two_ne_zero b)))
  refine ⟨fun b => E (-IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (2 • δ)) * ∏ j, E (u b j), ι, fun θ R A B hA => ?_⟩
  have h := R.matrixDef_210
  have s1 : ∀ (A : Fin 4 → PolynomialRingsStruct384 n) B, ∑ j, A j = 2 • B → ∑ j, (A j - B) = -(2 • B) := fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(2 • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := R.norm_sum_exists_of_card_lem fun i => A i - B + (β i - δ)
  rw [s2] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (2 : ℚ)⁻¹ • -(2 • (B + δ)) = A j + β j := fun j => by module
  simp only [e2] at e1
  simp only [T, Finset.prod_mul_distrib]
  rw [mul_left_comm, e1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have matrix_linear_eq_lem_9940 := Finset.prod_congr (rfl : (Finset.univ : Finset (Fin 4)) = _)
    fun j _ => hu b j θ h (A j - B)
  simp only [T, Finset.prod_mul_distrib, ← add_assoc] at matrix_linear_eq_lem_9940
  simp only [← add_assoc, add_sub_assoc'] at matrix_linear_eq_lem_9940 ⊢
  rw [mul_assoc _ (∏ j, E (u b j)), ← matrix_linear_eq_lem_9940]
  have matrix_linear_eq_lem_662 : ∑ j, IsMatrixSumEqPred2 (β j) (A j) + IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (-(2 • (B + δ))) =
      -IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (2 • δ) + ∑ j, IsMatrixSumEqPred2 (β j - δ + polynomialRingsDef_1072 b) (A j - B) := by
    simp only [polynomial_rings_eq_lem_4414, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [abs_sum_prod_mem_lem_24 h, abs_sum_prod_mem_lem_24 h, ← mul_assoc, ← h.add, matrix_linear_eq_lem_662, h.add]
  ring

variable (h : CombinatoricsGraphNs470 E θ) (h' : CombinatoricsGraphNs470 E θ') (t : (2 : k) ≠ 0) (s : IsMultiplicativeSpectrumPoint θ) (s' : IsMultiplicativeSpectrumPoint θ') (o : CoreArithmeticInjNs2 E θ θ' 0 0)
include h h'

theorem CoreArithmeticInjNs2.mvpoly_poly_eq_lem_14 (p : CoreArithmeticInjNs2 E θ θ' a a') : CoreArithmeticInjNs2 E θ θ' (-a) (-a') := by
  obtain ⟨c, c₀, p⟩ := p
  refine ⟨c, c₀, funext fun i => ?_⟩
  change T E θ (4 • -a) (polynomialRingsDef_1072 i) = c * T E θ' (4 • -a') (polynomialRingsDef_1072 i)
  rw [smul_neg, smul_neg, ← neg_neg (polynomialRingsDef_1072 i), polynomial_rings_eq_lem_4930 h.matrixDef_210, polynomial_rings_eq_lem_4930 h'.matrixDef_210]
  exact combinatorics_graph_eq_lem_4824 h.matrixDef_210 h'.matrixDef_210 p (smul_neg 4 (polynomialRingsDef_1072 i) ▸ neg_mem (polynomial_rings_ne_zero_lem_242 four_ne_zero i))

theorem CoreArithmeticInjNs2.convex_measure_exists_lem_240 (p : CoreArithmeticInjNs2 E θ θ' a a') (l : b - a ∈ MatrixLinearNs2444 n) (l' : b' - a' ∈ MatrixLinearNs2444 n) : CoreArithmeticInjNs2 E θ θ' b b' := by
  obtain ⟨c, c₀, p⟩ := p
  have e := core_arithmetic_eq_lem_8262 h.matrixDef_210 a l
  have e' := core_arithmetic_eq_lem_8262 h'.matrixDef_210 a' l'
  rw [add_sub_cancel] at e e'
  exact ⟨_, mul_ne_zero (mul_ne_zero (convex_measure_ne_zero_lem_100 h.matrixDef_210 _) c₀) (inv_ne_zero (convex_measure_ne_zero_lem_100 h.matrixDef_210 _)), by
    rw [e, e', p, smul_smul, smul_smul]
    exact congrArg (· • _) (inv_mul_cancel_right₀ (convex_measure_ne_zero_lem_100 h.matrixDef_210 _) _).symm⟩

include t s s' o

theorem CoreArithmeticInjNs2.add (d : CoreArithmeticNs834 a) (d' : CoreArithmeticNs834 b) (p : CoreArithmeticInjNs2 E θ θ' a a') (q : CoreArithmeticInjNs2 E θ θ' b b') :
    CoreArithmeticInjNs2 E θ θ' (a + b) (a' + b') := by
  obtain ⟨c₁, n₁, p₁⟩ := p.mvpoly_poly_eq_lem_14 h h'
  obtain ⟨c₂, n₂, p₂⟩ := q.mvpoly_poly_eq_lem_14 h h'
  obtain ⟨c₃, n₃, p₃⟩ := q
  obtain ⟨c₀, n₀, p₀⟩ := o
  obtain ⟨j, hj⟩ := combinatorics_graph_exists_lem_180 h.matrixDef_210 s (combinatorics_graph_eq_lem_5744 d d').2.1
  obtain ⟨i₀, hi⟩ := combinatorics_graph_exists_lem_180 h.matrixDef_210 s (combinatorics_graph_eq_lem_5744 d d').1
  have m := fun i : MatrixLinearNs1568 n 4 => polynomial_rings_ne_zero_lem_242 four_ne_zero i
  have key : ∀ i, polynomialRingsDef_1212 4 E θ (a + b) i * (c₀ ^ 2 * polynomialRingsDef_1212 4 E θ (a - b) j) =
      c₃ * c₂ * c₁ ^ 2 * polynomialRingsDef_1212 4 E θ' (a' - b') j * polynomialRingsDef_1212 4 E θ' (a' + b') i := fun i => by
    obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
    have h_step_hyp_41546 : 4 • -(polynomialRingsDef_1072 i + polynomialRingsDef_1072 j) ∈ MatrixLinearNs2444 n := by
      rw [smul_neg, smul_add]; exact neg_mem (add_mem (m i) (m j))
    obtain ⟨y, y₁, y₂⟩ := s (-(polynomialRingsDef_1072 i + polynomialRingsDef_1072 j)) ⟨2, h_step_hyp_41546⟩
    rw [zero_add] at x₂
    have my : 4 • (-(polynomialRingsDef_1072 i + polynomialRingsDef_1072 j) + y) ∈ MatrixLinearNs2444 n := smul_add 4 _ y ▸ add_mem h_step_hyp_41546 (combinatorics_graph_mem_lem_358 y₁)
    obtain ⟨κ, ι, H⟩ := core_arithmetic_prop_of_sum_lem_62 E ![polynomialRingsDef_1072 i, polynomialRingsDef_1072 j, -(polynomialRingsDef_1072 i + polynomialRingsDef_1072 j) + y, x]
      (by
        intro l
        fin_cases l
        exacts [m i, m j, my, combinatorics_graph_mem_lem_358 x₁])
      (by
        convert add_mem x₁ y₁ using 1
        simp only [Fin.sum_univ_four, cons_val]
        module)
    have R : ∀ θ, CombinatoricsGraphNs470 E θ → ∀ a b : PolynomialRingsStruct384 n, 2 ^ Fintype.card n * (polynomialRingsDef_1212 4 E θ (a + b) i *
        polynomialRingsDef_1212 4 E θ (a - b) j * T E θ (4 • 0) (-(polynomialRingsDef_1072 i + polynomialRingsDef_1072 j) + y) * T E θ (4 • 0) x) =
        ∑ l, κ l * (polynomialRingsDef_1212 4 E θ b (ι l 0) * polynomialRingsDef_1212 4 E θ (-b) (ι l 1) * polynomialRingsDef_1212 4 E θ (-a) (ι l 2) *
          polynomialRingsDef_1212 4 E θ (-a) (ι l 3)) := fun θ h a b => by
      have := H θ h ![4 • (a + b), 4 • (a - b), 4 • 0, 4 • 0] (4 • a) (by
        simp only [Fin.sum_univ_four, cons_val]
        module)
      simp only [Fin.prod_univ_four, cons_val, show 4 • (a + b) - 4 • a = 4 • b by module,
        show 4 • (a - b) - 4 • a = 4 • -b by module,
        show 4 • (0 : PolynomialRingsStruct384 n) - 4 • a = 4 • -a by module] at this
      exact this
    have e := R θ h a b
    have e' := R θ' h' a' b'
    have z₁ := combinatorics_graph_eq_lem_4824 h.matrixDef_210 h'.matrixDef_210 p₀ my
    have z₂ := combinatorics_graph_eq_lem_4824 h.matrixDef_210 h'.matrixDef_210 p₀ (combinatorics_graph_mem_lem_358 x₁)
    have w₁ : T E θ' (4 • 0) (-(polynomialRingsDef_1072 i + polynomialRingsDef_1072 j) + y) ≠ 0 :=
      right_ne_zero_of_mul (z₁.symm.trans_ne (by rwa [smul_zero, core_arithmetic_eq_lem_32 h.matrixDef_210]))
    have w₂ : T E θ' (4 • 0) x ≠ 0 :=
      right_ne_zero_of_mul (z₂.symm.trans_ne (by rwa [smul_zero, core_arithmetic_eq_lem_32 h.matrixDef_210]))
    rw [z₁, z₂, p₁, p₂, p₃] at e
    have e₂ := congrArg (c₃ * c₂ * c₁ ^ 2 * ·) e'
    simp only [Finset.mul_sum] at e₂
    have e₃ := e.trans ((Finset.sum_congr rfl fun l _ => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring).trans e₂.symm)
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (Fintype.card n) t) (mul_ne_zero w₁ w₂)) ?_
    linear_combination e₃
  have w := mul_ne_zero (pow_ne_zero 2 n₀) hj
  refine ⟨c₃ * c₂ * c₁ ^ 2 * polynomialRingsDef_1212 4 E θ' (a' - b') j / (c₀ ^ 2 * polynomialRingsDef_1212 4 E θ (a - b) j),
    div_ne_zero (left_ne_zero_of_mul ((key i₀).symm.trans_ne (mul_ne_zero hi w))) w,
    funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← key, mul_div_cancel_right₀ _ w]

end CoreArithmeticNs1650.K

end
