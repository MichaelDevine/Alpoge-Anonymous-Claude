import Proofs.PolynomialRings.PolynomialRingsNs632PolyAbsLe
import Proofs.MatrixLinear.CoreArithmeticNs300MatrixLinearLe
import Proofs.MatrixLinear.ArtinGaloisNs1354ContEq10

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.ArtinGaloisNs1354.Q
open Matrix PureShimura PureShimura.L
open CoreArithmeticNs1418 (ContainsSpecialLinear E Le)

variable {B j R : ℕ} {q : ℚ}
theorem log_height_eq_lem_14 (h : AbelianHeightsNs252 B q) : AbelianHeightsNs252 B q⁻¹ := by
  rcases eq_or_ne q 0 with rfl | z
  · rwa [_root_.inv_zero]
  exact ⟨by simpa [Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 z)] using h.2,
    by rw [Rat.den_inv_of_ne_zero z]; exact h.1⟩
theorem log_height_prod_le_lem_4 {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, AbelianHeightsNs252 B (f i)) : AbelianHeightsNs252 (B ^ s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact combinatorics_graph_eq_lem_3564 (h a) ih
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ} (g : ContainsSpecialLinear R) (l : Fintype.card κ ≤ R) (h : MatrixLinearNs206 j R M)
include g l h
theorem det_card_eq_lem_8 : CombinatoricsGraphNs332 (j + 5) R M.det := by
  rw [det_apply]
  refine CombinatoricsGraphNs332.core_arithmetic_prop_lem_8 g (Fintype.card_perm (α := κ) ▸ (Le.coreArithmeticDef_56 l).core_arithmetic_eq_lem_178) fun σ => ?_
  have : CombinatoricsGraphNs332 (j + 2) R (∏ i, M (σ i) i) := ⟨_, log_height_prod_le_lem_4 _ fun i => (h _ i).core_arithmetic_eq_zero_lem_8 g, Le.pow (fun _ => le_rfl) (.coreArithmeticDef_56 l)⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact this.mvpoly_poly_eq_lem_14
theorem combinatorics_graph_eq_lem_72 : MatrixLinearNs206 (j + 6) R M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine MatrixLinearNs206.smul ((det_card_eq_lem_8 g l h).imp fun _ a => ⟨log_height_eq_lem_14 a.1, a.2⟩) fun x y => adjugate_apply M x y ▸ det_card_eq_lem_8 g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [CombinatoricsGraphNs332.mvpoly_poly_eq_lem, CombinatoricsGraphNs332.computable_eq_lem_50 False CombinatoricsGraphNs332.mvpoly_poly_eq_lem, h u v]
end
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 : PureShimura.CoreArithmeticNs300.MatrixCardStruct8 := fun a b _ _ R A g la lb h => by
  classical
  obtain ⟨κ, _, _, f, l, e⟩ := cont_eq_lem_10 A
  have m : ∀ j, MatrixLinearNs206 j R (A.submatrix id f) := fun j x y => .coreArithmeticDef_56 (h _ _) le_rfl
  have t : ∀ j, MatrixLinearNs206 j R (A.submatrix id f)ᵀ := fun j x y => m j y x
  exact ⟨_, e, fun x y => CombinatoricsGraphNs332.matrix_linear_eq_lem_192 (k := 0) g (MatrixLinearNs206.mul g (l.trans lb) (MatrixLinearNs206.mul g (l.trans lb) (fun x y => MatrixLinearNs206.mvpoly_poly_eq_lem x (f y))
    (combinatorics_graph_eq_lem_72 g (l.trans lb) (MatrixLinearNs206.mul g la (t 0) (m 0)))) (t _) x y)⟩
end PureShimuraBounds.B.ArtinGaloisNs1354.Q
