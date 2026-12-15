import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs2372AbsLeMatrixPart2
import Proofs.CoreArithmetic.MatrixLinearNs2372CoreArithmeticEqPart4
import Proofs.MatrixLinear.MatrixLinearNs1854MatrixLinearExists
import Proofs.CombinatoricsGraph.TMatrixAbsLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs872
open MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854 Polynomial IntermediateField
theorem IsPolynomialRingsLePred180 (k R : ℕ) : CoreArithmeticNs1418.E k R ≤ A k R := by
  have t : ∀ x j, CoreArithmeticNs1418.absDef_436 j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [CoreArithmeticNs1418.artin_galois_eq_lem_8892, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [CoreArithmeticNs1418.core_arithmetic_eq_lem_20330, A, Function.iterate_succ_apply']
    exact (t _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 (A k R) by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem combinatorics_graph_eq_lem_26 {z : ℂ} {n : ℕ} (h : IsPrimitiveRoot z n) (p : 0 < n) : Module.finrank ℚ ℚ⟮z⟯ ≤ n := by
  rw [adjoin.finrank (h.isIntegral p).tower_top]
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ z (p := X ^ n - C 1) (by simp [h.pow_eq_one])) (X_pow_sub_C_ne_zero p 1)).trans_eq
    natDegree_X_pow_sub_C
theorem combinatoricsGraphDef_24 (g M : ℕ) : Fintype.card (Equiv.Perm (MatrixLinearNs1568 g M)) ≤ (M ^ (g + g)).factorial := by simp [Fintype.card_perm]
theorem matrixLinearDef_28 {g R : ℕ} (h : g + g ≤ R) : Fintype.card (artinGaloisDef_1040 g) ≤ R := by simpa using h
variable [Sc]
theorem abelianHeightsDef_230 {S : CoreArithmeticNs2664} {β : Type} {F : β → CoreArithmeticNs2664} {P : β → Prop} (j : ℕ) (o : ∃ c, P c)
    (h : ∀ R, ContainsSpecialLinear R → S.p R → ∃ c, (F c).p (CoreArithmeticNs1418.E j R) ∧ P c) : WittSubspaceNs304 S (Nat.add j 2) F P :=
  .abelianHeightsDef_120 o fun R b s => (h R b s).imp fun c x => ⟨(F c).mono x.1 (IsPolynomialRingsLePred180 j R), x.2⟩
theorem witt_subspace_eq_lem_3180 (g : ℕ) (c : ℝ) (hc : 0 < c) : WittSubspaceNs304 ((CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (CoreArithmeticNs3500 c)) 4 CoreArithmeticNs3500 (IsMvpolyPolyCardExistsPred10 fun h : PolynomialRingsNs136 => h g c hc) :=
  abelianHeightsDef_230 2 (combinatorics_graph_eq_lem_1990 g c hc) fun R b s => (combinatorics_graph_eq_lem_3918 g c hc R b s.1 ((le_abs_self _).trans s.2)).imp fun _ h =>
    ⟨(abs_of_pos (inv_pos.2 h.2.1)).trans_le h.1, h.2⟩
theorem witt_subspace_le_lem_560 (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) (hc : 0 < c) :
    WittSubspaceNs304 ((CoreArithmeticNs3798 (Fintype.card κ)).core_arithmetic_eq_lem_264 (CoreArithmeticNs3500 c)) 7 CoreArithmeticNs3798 (IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs1934 => h κ c hc) :=
  abelianHeightsDef_230 5 (matrix_linear_eq_lem_1390 κ c hc) fun R b s => let ⟨C, l, h⟩ := matrix_linear_eq_lem_5724 κ c hc R b s.1 ((le_abs_self _).trans s.2)
    ⟨max C 0, (abs_of_nonneg (le_max_right _ _)).trans_le (max_le l (Nat.cast_nonneg _)), fun Q χ ν 𝒜 w n a A m e i j =>
      (h Q χ ν 𝒜 w n a A m e i j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) n.le)⟩
theorem matrix_linear_ne_zero_lem_38 (κ : Type) [Fintype κ] [DecidableEq κ] : WittSubspaceNs304 (CoreArithmeticNs3798 (Fintype.card κ)) 4 CoreArithmeticNs3798 (IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs790.ArtinGaloisNs2428 => h κ) :=
  abelianHeightsDef_230 2 (MatrixLinearNs790.Z.matrix_linear_ne_zero_lem_38 MatrixLinearNs790.matrixDef_4 MatrixLinearNs790.Z.matrix_linear_mem_lem_1776 κ) (MatrixLinearNs790.Z.matrix_linear_eq_lem_838 MatrixLinearNs790.matrixDef_4 κ)
theorem artin_galois_eq_lem_4184 (o : MatrixLinearNs628) (g : ℕ) (c : ℝ) (hc : 0 < c) : WittSubspaceNs304 ((CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (CoreArithmeticNs3500 c)) 15 CoreArithmeticNs3798 (IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs628 => h g c hc) :=
  abelianHeightsDef_230 13 (o g c hc) fun R b s => matrix_linear_exists_lem_66 matrix_linear_eq_lem_1458 core_arithmetic_eq_lem_24072 g c hc R b s.1 ((le_abs_self _).trans s.2)
theorem matrix_linear_lt_lem_352 (h2 : ArtinGaloisNs94) (d : IsArtinGaloisMemPred32) (f : MatrixLinearNs790.PolynomialRingsNs1186) (g M c 𝒯) (b : Base g M c 𝒯) (hM : 0 < M) :
    WittSubspaceNs304 ((CoreArithmeticNs3798 M).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 (M ^ (2 * g)))) 3 CoreArithmeticNs3798 (IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs1854.PolynomialRingsNs736 => h g M c 𝒯 b hM) :=
  abelianHeightsDef_230 1 (T.matrix_linear_lt_lem_352 h2 d f g M c 𝒯 b hM) fun R B s => T.combinatorics_graph_lt_lem_716 h2 d f g M c 𝒯 b hM R B s.1 s.2
theorem polynomial_rings_le_lem_12 (g : ℕ) (c : ℝ) (hc : 0 < c) : WittSubspaceNs304 ((CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (CoreArithmeticNs3500 c)) 6 CoreArithmeticNs3500 (IsMvpolyPolyCardExistsPred10 fun h : CombinatoricsGraphNs6 => h g c hc) :=
  abelianHeightsDef_230 4 (matrix_linear_le_lem_136 g c hc) fun R b s => let ⟨x, η, l, h⟩ := core_arithmetic_eq_lem_740.2.2.2.2.1 g c hc R b s.1 ((le_abs_self _).trans s.2)
    ⟨x, (abs_of_pos (inv_pos.2 h.1)).trans_le l, η, h⟩
theorem polynomial_rings_prop_lem_952 (poly_prop_of_coeff_lem_4 : CoreArithmeticNs3752.IsConvexMeasureEqPred2) (matrix_linear_exists_lem_470 : CoreArithmeticNs3752.IsArtinGaloisExistsPred504) (g : ℕ) : CoreArithmeticNs3752.ConvexMeasureNs412 (convex_measure_le_lem_54 2) (CoreArithmeticNs3798 g) fun M => ∃ 𝒯, MatrixLinearNs2372.ConvexMeasureCellNs8 g M 𝒯 := by
  obtain ⟨c, hc, mv⟩ := matrix_linear_exists_lem_470 g
  obtain ⟨c', η, h1, h2, h3, h4⟩ := polynomial_rings_le_lem_12 g c hc
  obtain ⟨M₀, m0, l⟩ := poly_prop_of_coeff_lem_4 g c' h1
  exact ⟨M₀, m0, fun M hM d => let ⟨f, 𝒯, b⟩ := l M hM d; ⟨𝒯, hM, f, c, c', η, h1, h2, h3, mv, h4, b⟩⟩
end PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs872
