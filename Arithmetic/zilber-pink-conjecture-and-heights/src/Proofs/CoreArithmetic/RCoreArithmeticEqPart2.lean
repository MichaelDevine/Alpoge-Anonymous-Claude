import Proofs.MatrixLinear.RMatrixLinearNs1586
import Proofs.MatrixLinear.LTMatrixLinearEq
import Proofs.MatrixLinear.BinaryPolynomialFinrankSubmoduleMatrix

set_option autoImplicit false
namespace PureShimura.LT.R
open Matrix PureShimura.Lie LieAlgebra Finset

theorem core_arithmetic_eq_lem_10850 : BinaryPolynomial.IsFinrankSubmoduleMatrixExistsPred := fun 𝔤 _ _ _ _ H r b 𝔲 ty red _ ⟨μ, ⟨m, z, a, p⟩, m0⟩ n => by
  obtain ⟨κ, _, B, w, W⟩ := MatrixLinearStruct62 b
  obtain ⟨R, rfl, va⟩ := matrix_linear_eq_of_sum_lem_14 b B W.norm_le_of_matrix_abs_lem_2 W.tor W.inj (fun i => W.ex (matrix_linear_eq_zero_lem_142 i)) (matrix_linear_eq_lem_384 b) fun _ => W.matrix_linear_eq_of_mvpoly_poly_lem_8
  have is : ∀ {n d : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {L g}, Is b.A M → Mᵀ = M → AbelianHeightsNs136 M L g d →
      g = 24 ∧ d = 16 ∧ n + L.length = 78 ∨ g = 36 ∧ d = 27 ∧ n + L.length = 133 → ∃ g d, WittSubspaceNs304 R.ω g d := fun {_ _ M _ _} ⟨e, q⟩ s t c => by
    have q' : b.A = M.submatrix e e := (reindex e e).eq_symm_apply.2 q
    obtain ⟨N, tensorLiouvilleDef_126⟩ := core_arithmetic_exists_lem_578 (matrix_linear_eq_lem_4722 b) (by rw [q']; exact congrArg (submatrix · e e) s)
    exact ⟨_, _, matrix_linear_prop_of_matrix_abs_lem_10 (ρ := ComplexAnalyticNs2 b.A) t e (by rw [← q']; exact ⟨tensorLiouvilleDef_126.matrix_linear_le_lem_378.two, tensorLiouvilleDef_126.pos, ⟨tensorLiouvilleDef_126.core_arithmetic_lt_lem_548, tensorLiouvilleDef_126.abs_sum_eq_lem⟩⟩)
      (by rw [← q']; exact fun P a c v => core_arithmetic_eq_lem_19530 a c) W.IsMvpolyPolyCoeffNeZeroPred (fun _ => W.ex) W.inj
      (W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))) c⟩
  obtain ⟨g, d, E⟩ := ty.elim (is · (by decide) matrix_eq_lem_2828.1 (.inl ⟨rfl, rfl, by rw [matrix_eq_lem_2828.2]⟩))
    (is · (by decide) matrix_eq_lem_606.1 (.inr ⟨rfl, rfl, by rw [matrix_eq_lem_606.2]⟩))
  exact ArtinGaloisNs2632.matrix_linear_mem_of_mvpoly_poly_lem_134 red.1 (fun z a c => red.2.1 z a fun y k => by rw [← lie_skew, c y k, neg_zero]) E
    ⟨show R.complexAnalyticDef_58 μ ∈ 𝔲 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ μ fun i => smul_left_injective ℂ (b.sl2 i).e_ne_zero
      ((b.baseSupp_apply_smul_e i _).trans ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1,
      (schemes_curves_iff_lem_194 W.IsMvpolyPolyCoeffNeZeroPred fun _ => W.ex).2 m, m0⟩ n

end PureShimura.LT.R
