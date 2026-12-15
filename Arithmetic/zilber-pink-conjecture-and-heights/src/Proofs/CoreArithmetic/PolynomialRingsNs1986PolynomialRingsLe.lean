import Proofs.CombinatoricsGraph.MatrixLinearNs2372CombinatoricsGraphEq
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.CombinatoricsGraph.PolynomialRingsNs1986NormEq428

set_option autoImplicit false
namespace PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1986
theorem IsPolynomialRingsLePred180 (k R : ℕ) : CoreArithmeticNs1418.E k R ≤ PureShimuraBounds.A k R := by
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
    rw [CoreArithmeticNs1418.core_arithmetic_eq_lem_20330, PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_eq_lem_4466]
    refine ((t _ _).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 _))).trans (ack_mono_right 6 i)
    rw [ack_succ_succ 4]
    exact ack_mono_right 4 (le_trans (show _ ≤ ack 2 (CoreArithmeticNs1418.E k R) by rw [ack_two]; omega) (ack_mono_left _ (by norm_num : 2 ≤ 5)))
variable [Sc] {c x : ℝ} {k R : ℕ}
omit [Sc] in
theorem lo (h : 0 < x) (l : x⁻¹ ≤ CoreArithmeticNs1418.E k R) : (CoreArithmeticNs3500 x).p (A k R) := (abs_of_pos (inv_pos.2 h)).trans_le (l.trans (Nat.cast_le.2 (IsPolynomialRingsLePred180 k R)))
theorem witt_subspace_eq_lem_3180 (o : MatrixLinearNs2372.PolynomialRingsNs136) (g : ℕ) (h : 0 < c) : WittSubspaceNs304 ((CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (CoreArithmeticNs3500 c)) 4 CoreArithmeticNs3500 (IsMvpolyPolyCardExistsPred10 fun _ : True => o g c h) :=
  .abelianHeightsDef_120 (j := 2) (o g c h) fun R b s => (MatrixLinearNs2372.combinatorics_graph_eq_lem_3918 g c h R b s.1 ((le_abs_self _).trans s.2)).imp fun _ t => ⟨lo t.2.1 t.1, t.2⟩
theorem idealDef_4 (o : MatrixLinearNs2372.ArtinGaloisNs46) (g : ℕ) (h : 0 < c) : WittSubspaceNs304 ((CoreArithmeticNs3798 (g + g)).core_arithmetic_eq_lem_264 (CoreArithmeticNs3500 c)) 3 CoreArithmeticNs3500 (IsMvpolyPolyCardExistsPred10 fun _ : True => o (MatrixLinearNs2372.artinGaloisDef_1040 g) c h) :=
  .abelianHeightsDef_120 (j := 1) (o _ c h) fun R b s => (MatrixLinearNs2372.tensor_liouville_eq_lem_382 (MatrixLinearNs2372.artinGaloisDef_1040 g) c h R b (le_trans (by simp) s.1) ((le_abs_self _).trans s.2)).imp
    fun _ t => ⟨lo t.2.1 t.1, t.2⟩
end PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1986
