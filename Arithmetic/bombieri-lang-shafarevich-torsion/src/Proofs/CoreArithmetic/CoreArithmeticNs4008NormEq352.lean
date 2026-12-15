import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.CoreArithmetic.CoreArithmeticNs4008CoreArithmeticExists
import Proofs.CoreArithmetic.KCoreArithmeticExistsPart2

set_option linter.unusedSectionVars false
open Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 ArtinGaloisNs790 PolynomialRingsNs410.PolynomialRingsNs458 Polynomial
noncomputable section
namespace CoreArithmeticNs1650.K.CoreArithmeticNs4008

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type}

theorem norm_eq_lem_352 [NormedField k] [IsUltrametricDist k] {E : ℚ → k} {θ : PolynomialRingsStruct384 n → k} (h : CombinatoricsGraphNs470 E θ) (t : ‖(2 : k)‖ = 1)
    (u : ∀ s, ‖E s‖ = 1) (le : ∀ a, ‖θ a‖ ≤ 1) (s : ∀ a, CoreArithmeticNs834 a → ∃ b, 2 • b ∈ MatrixLinearNs2444 n ∧ ‖θ (a + b)‖ = 1)
    (ne : ∀ a, ∃ b : MatrixLinearNs1568 n 4, θ (a + polynomialRingsDef_1072 b) ≠ 0) (a : PolynomialRingsStruct384 n) : ∃ b : MatrixLinearNs1568 n 4, ‖θ (a + polynomialRingsDef_1072 b)‖ = 1 := by
  choose ν hν using fun A => Finite.exists_max fun i : MatrixLinearNs1568 n 4 => ‖θ (A + polynomialRingsDef_1072 i)‖
  have IsMatrixLinearLePred76 (A β) (m : 4 • β ∈ MatrixLinearNs2444 n) : ‖θ (A + β)‖ ≤ ‖θ (A + polynomialRingsDef_1072 (ν A))‖ := by
    obtain ⟨i, w, e⟩ := combinatorics_graph_exists_lem_46 E m
    simpa [T, u] using (congrArg norm (e θ h.matrixDef_210 A)).trans_le (by simpa [T, u] using hν A i)
  have m := fun i : MatrixLinearNs1568 n 4 => polynomial_rings_ne_zero_lem_242 four_ne_zero i
  have up {A A'} (l : A - A' ∈ MatrixLinearNs2444 n) : ‖θ (A + polynomialRingsDef_1072 (ν A))‖ ≤ ‖θ (A' + polynomialRingsDef_1072 (ν A'))‖ := by
    convert IsMatrixLinearLePred76 A' (A - A' + polynomialRingsDef_1072 (ν A)) (smul_add 4 (A - A') _ ▸ add_mem (nsmul_mem l 4) (m _)) using 3
    abel
  obtain ⟨N, z, o⟩ := combinatorics_graph_ne_zero_lem_508 a
  have := NeZero.mk z
  obtain ⟨c, hc⟩ := Finite.exists_min fun c : MatrixLinearNs1568 n N => ‖θ (polynomialRingsDef_1072 c + polynomialRingsDef_1072 (ν (polynomialRingsDef_1072 c)))‖
  have lo (A) (o : N • A ∈ MatrixLinearNs2444 n) : ‖θ (polynomialRingsDef_1072 c + polynomialRingsDef_1072 (ν (polynomialRingsDef_1072 c)))‖ ≤ ‖θ (A + polynomialRingsDef_1072 (ν A))‖ :=
    (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_412 z o).elim fun b l => (hc b).trans (up (neg_sub A _ ▸ neg_mem l))
  refine ⟨ν a, (le _).antisymm (le_trans ?_ (lo a o))⟩
  have l := lo (2 • polynomialRingsDef_1072 c) (smul_comm N 2 (polynomialRingsDef_1072 c) ▸ nsmul_mem (polynomial_rings_ne_zero_lem_242 z c) 2)
  generalize polynomialRingsDef_1072 c = B at l ⊢
  obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
  obtain ⟨y, y₁, y₂⟩ := s (-polynomialRingsDef_1072 (ν (2 • B))) (CoreArithmeticNs834.mvpoly_poly_eq_lem_14 ⟨2, m _⟩)
  have m₁ := m (ν (2 • B))
  generalize polynomialRingsDef_1072 (ν (2 • B)) = β at l y₂ m₁
  obtain ⟨δ, rfl⟩ : ∃ δ, y = 2 • δ := ⟨(2 : ℚ)⁻¹ • y, by module⟩
  replace y₁ : 4 • δ ∈ MatrixLinearNs2444 n := by rwa [smul_smul] at y₁
  have e := congrArg norm (h.norm_sum_exists_of_card_lem ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)])
  rw [show ∑ j, ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)] j = (2 : ℚ) • -(B + δ + x) by
    simp only [Fin.sum_univ_four, cons_val]; module, inv_smul_smul₀ two_ne_zero] at e
  simp only [Fin.prod_univ_four, cons_val, norm_mul, norm_pow, t, show B + (β - δ - x) - -(B + δ + x) = 2 • B + β by module,
    show -(B + (β - δ + x)) - -(B + δ + x) = -β + 2 • δ by module, show -(B + δ) - -(B + δ + x) = 0 + x by module,
    x₂, y₂, one_pow, mul_one, one_mul] at e
  have p : 0 < ‖θ (B + polynomialRingsDef_1072 (ν B))‖ := (ne B).elim fun b o => (norm_pos_iff.2 o).trans_le (hν B b)
  have : ‖θ (2 • B + β)‖ ≤ ‖θ (B + polynomialRingsDef_1072 (ν B))‖ ^ 4 := e.trans_le
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => by
      have b₁ := combinatorics_graph_mem_lem_358 (polynomial_rings_ne_zero_lem_242 two_ne_zero b)
      have x₃ := combinatorics_graph_mem_lem_358 x₁
      have matrix_linear_eq_lem_8260 (γ) (o : 4 • γ ∈ MatrixLinearNs2444 n) : ‖θ (-(B + γ) + polynomialRingsDef_1072 b)‖ ≤ ‖θ (B + polynomialRingsDef_1072 (ν B))‖ := by
        rw [← h.matrixDef_210.even, show -(-(B + γ) + polynomialRingsDef_1072 b) = B + (γ - polynomialRingsDef_1072 b) by abel]
        exact IsMatrixLinearLePred76 _ _ (smul_sub 4 γ _ ▸ sub_mem o b₁)
      have a₁ := IsMatrixLinearLePred76 B (β - δ - x + polynomialRingsDef_1072 b) (by simpa only [smul_add, smul_sub] using add_mem (sub_mem (sub_mem m₁ y₁) x₃) b₁)
      have a₂ := matrix_linear_eq_lem_8260 (β - δ + x) (by simpa only [smul_add, smul_sub] using add_mem (sub_mem m₁ y₁) x₃)
      have a₃ := matrix_linear_eq_lem_8260 δ y₁
      simp only [norm_mul, u, one_mul, add_assoc B, pow_succ, pow_zero]
      gcongr)
  by_contra! o
  exact (l.trans this).not_gt (pow_lt_self_of_lt_one₀ p o (by decide))

theorem core_arithmetic_prop_lem_1272 [Field k] {E : ℚ → k} {θ : PolynomialRingsStruct384 n → k} (h : CombinatoricsGraphNs470 E θ) (t : (2 : k) ≠ 0) (s : IsMultiplicativeSpectrumPoint θ)
    (ne : ∀ a, ∃ b : MatrixLinearNs1568 n 4, θ (a + polynomialRingsDef_1072 b) ≠ 0) : CombinatoricsGraphNs422 2 θ := fun a => by
  obtain ⟨i, o⟩ := ne (-a)
  obtain ⟨x, x₁, x₂⟩ := s (polynomialRingsDef_1072 i) ⟨2, polynomial_rings_ne_zero_lem_242 four_ne_zero i⟩
  obtain ⟨b, b₁, b₂⟩ := sum_exists_lem_72 h t ![-a + polynomialRingsDef_1072 i, -a + polynomialRingsDef_1072 i, polynomialRingsDef_1072 i + x, -(polynomialRingsDef_1072 i + x)] (fun j => by
    fin_cases j
    exacts [o, o, x₂, (h.matrixDef_210.even _).trans_ne x₂]) 2
  refine ⟨x + b, smul_add 2 x b ▸ add_mem x₁ b₁, ?_⟩
  convert b₂ using 2
  simp only [Fin.sum_univ_four, cons_val]
  module

end CoreArithmeticNs1650.K.CoreArithmeticNs4008

end
