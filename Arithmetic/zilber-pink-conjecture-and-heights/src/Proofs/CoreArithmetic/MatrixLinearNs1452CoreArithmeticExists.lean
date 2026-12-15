import Proofs.CombinatoricsGraph.MatrixLinearNs1452MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticNs458

set_option autoImplicit false
namespace PureShimuraBounds.MatrixLinearNs1452
open Matrix PureShimura PureShimura.MatrixLinearNs1452
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (CoreArithmeticNs654)
variable {n l R : ℕ} {H : ArtinGaloisNs1828 n l} (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R)
include σ s h
theorem core_arithmetic_exists_lem_1140 : ∃ c ≤ CombinatoricsGraphNs618 R 3, 0 < c ∧ (∀ {i j m ν}, MatrixLinearNs510 H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → MatrixLinearNs2206 H A :=
  ⟨_, le_rfl, Nat.pow_pos (by omega), combinatorics_graph_le_lem_680 s h, fun _ e A _ u => (combinatorics_graph_eq_lem_4614 σ s h e A u).1⟩
theorem core_arithmetic_exists_lem_1098 : ∃ c ≤ CombinatoricsGraphNs618 R 3, 0 < c ∧ ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → MatrixLinearNs2206 H A ∧ CoreArithmeticNs654 H A :=
  ⟨_, le_rfl, Nat.pow_pos (by omega), fun _ e A _ u => (combinatorics_graph_eq_lem_4614 σ s h e A u).imp_right And.left⟩
theorem core_arithmetic_exists_lem_1030 : ∃ c ≤ CombinatoricsGraphNs618 R 3, ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → CoreArithmeticNs654 H A :=
  ⟨_, le_rfl, fun _ e A _ u => (combinatorics_graph_eq_lem_4614 σ s h e A u).2.1⟩
theorem core_arithmetic_exists_lem_1168 : ∃ c ≤ CombinatoricsGraphNs618 R 3, ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → MatrixLinearNs556 H A :=
  ⟨_, le_rfl, fun _ e A _ u => (combinatorics_graph_eq_lem_4614 σ s h e A u).2.2⟩
omit s in
theorem core_arithmetic_le_lem_168 {i j m ν} (c : MatrixLinearNs510 H i j m ν) (k) : MatrixLinearNs1892 R 1 (ν k) := by
  obtain ⟨a, e⟩ := σ.base.1 k
  have := c.IsMvpolyPolyCardExistsPred10 a
  rw [e, single_one_dotProduct] at this
  rw [MatrixLinearNs1892, pow_one]; omega
theorem det_le_of_matrix_lem_24 {c} {V : Matrix (Fin l) (Fin l) ℤ} (a : c ≤ CombinatoricsGraphNs618 R 3) (b : ∀ k, ∃ i j m, H.wt i = Pi.single k 1 ∧ MatrixLinearNs510 H i j m (V k)) :
    c * V.det.natAbs ≤ CombinatoricsGraphNs618 R 4 := (Nat.mul_le_mul a ((matrix_det_prop_of_mvpoly_poly_lem h ((card_le_lem_6 σ).trans s.1) fun k j => let ⟨_, _, _, _, d⟩ := b k; core_arithmetic_le_lem_168 σ h d j).absDef_436 h
      (by nlinarith [Nat.mul_le_mul h h]))).trans ((sq _).symm.trans_le (matrix_linear_le_lem_1564 (e := 1) h (by rw [pow_one]; omega)))

end PureShimuraBounds.MatrixLinearNs1452
