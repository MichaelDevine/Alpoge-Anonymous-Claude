import Proofs.MatrixLinear.RDet22
import Proofs.CoreArithmetic.RCoreArithmeticEqPart6
import Proofs.MatrixLinear.LTMatrixLinearEq
import Proofs.CoreArithmetic.LTLinIndepExists
import Proofs.MatrixLinear.BinaryPolynomialLinIndepAbs

set_option autoImplicit false
namespace PureShimura.LT.R
open Matrix PureShimura.Lie LieAlgebra Finset

theorem matrix_exists_lem_212 : IsMatrixLinearPropPred20 fun {_ _ _ H r} b => Is b.A CartanMatrix.E₆ ∨ Is b.A CartanMatrix.E₇ → ∃ (κ : Type) (_ : Fintype κ)
    (R : ArtinGaloisNs2632 H (Fin r) κ) (g d : ℤ), WittSubspaceNs304 R.ω g d ∧ (r = 6 ∧ g = 24 ∧ d = 16 ∨ r = 7 ∧ g = 36 ∧ d = 27) ∧
      ∀ 𝔲, ∀ μ ∈ convexMeasureDef_14 b 𝔲, μ ∈ R.T 𝔲 ∧ MatrixLinearNs2886 R.ω μ := fun 𝔤 _ _ _ _ H r b ty => by
  obtain ⟨κ, _, B, w, W⟩ := MatrixLinearStruct62 b
  obtain ⟨R, rfl, va⟩ := matrix_linear_eq_of_sum_lem_14 b B W.norm_le_of_matrix_abs_lem_2 W.tor W.inj (fun i => W.ex (matrix_linear_eq_zero_lem_142 i)) (matrix_linear_eq_lem_384 b) fun _ => W.matrix_linear_eq_of_mvpoly_poly_lem_8
  have is : ∀ {n d : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {L g}, Is b.A M → Mᵀ = M → AbelianHeightsNs136 M L g d →
      g = 24 ∧ d = 16 ∧ n + L.length = 78 ∨ g = 36 ∧ d = 27 ∧ n + L.length = 133 → WittSubspaceNs304 R.ω g d ∧ r = n := fun {_ _ M _ _} ⟨e, q⟩ s t c => by
    have q' : b.A = M.submatrix e e := (reindex e e).eq_symm_apply.2 q
    obtain ⟨N, tensorLiouvilleDef_126⟩ := core_arithmetic_exists_lem_578 (matrix_linear_eq_lem_4722 b) (by rw [q']; exact congrArg (submatrix · e e) s)
    exact ⟨matrix_linear_prop_of_matrix_abs_lem_10 (ρ := ComplexAnalyticNs2 b.A) t e (by rw [← q']; exact ⟨tensorLiouvilleDef_126.matrix_linear_le_lem_378.two, tensorLiouvilleDef_126.pos, ⟨tensorLiouvilleDef_126.core_arithmetic_lt_lem_548, tensorLiouvilleDef_126.abs_sum_eq_lem⟩⟩)
      (by rw [← q']; exact fun P a c v => core_arithmetic_eq_lem_19530 a c) W.IsMvpolyPolyCoeffNeZeroPred (fun _ => W.ex) W.inj
      (W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))) c, Fin.equiv_iff_eq.1 ⟨e⟩⟩
  have matrix_linear_mem_lem_2576 : ∀ 𝔲, ∀ μ ∈ convexMeasureDef_14 b 𝔲, μ ∈ R.T 𝔲 ∧ MatrixLinearNs2886 R.ω μ := fun 𝔲 μ ⟨m, z, a, p⟩ =>
    ⟨show R.complexAnalyticDef_58 μ ∈ 𝔲 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ μ fun i => smul_left_injective ℂ (b.sl2 i).e_ne_zero
      ((b.baseSupp_apply_smul_e i _).trans ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1, (schemes_curves_iff_lem_194 W.IsMvpolyPolyCoeffNeZeroPred fun _ => W.ex).2 m⟩
  rcases ty with q | q
  · have := is q (by decide) matrix_eq_lem_2828.1 (.inl ⟨rfl, rfl, by rw [matrix_eq_lem_2828.2]⟩)
    exact ⟨κ, _, R, _, _, this.1, .inl ⟨this.2, rfl, rfl⟩, matrix_linear_mem_lem_2576⟩
  have := is q (by decide) matrix_eq_lem_606.1 (.inr ⟨rfl, rfl, by rw [matrix_eq_lem_606.2]⟩)
  exact ⟨κ, _, R, _, _, this.1, .inr ⟨this.2, rfl, rfl⟩, matrix_linear_mem_lem_2576⟩
theorem core_arithmetic_eq_lem_16146 : BinaryPolynomial.IsAbsExistsPred112 := fun 𝔤 _ _ _ _ H r b ty _ a _ c =>
  let ⟨_, _, _, _, _, E, _⟩ := matrix_exists_lem_212 𝔤 H r b ty; matrix_linear_eq_lem_5210 E a c
theorem matrix_linear_eq_lem_4466 : BinaryPolynomial.LinIndepAbsStruct := fun 𝔤 _ _ _ _ H r b 𝔲 ty red _ ⟨μ, m, m0⟩ nm => by
  obtain ⟨κ, _, R, g, d, E, num, matrix_linear_mem_lem_2576⟩ := matrix_exists_lem_212 𝔤 H r b ty
  have sc : ∀ z ∈ 𝔲, (∀ x ∈ 𝔲 ⊓ H, ⁅x, z⁆ = 0) → z ∈ H := fun z a c => red.2.1 z a fun y k => by rw [← lie_skew, c y k, neg_zero]
  obtain ⟨n, ⟨b'⟩⟩ := matrix_linear_eq_of_mvpoly_poly_lem (R := R) red.1 sc
  obtain ⟨s, l⟩ := sym red.1 sc E nm b'
  refine (lt_or_ge _ _).imp (matrix_linear_le_of_submodule_card_lem red.1 sc E nm b') fun l' => ?_
  simp only [Fintype.card_fin] at l l'
  have k : ∀ {j} {X : Matrix (Fin (j + 1)) (Fin (j + 1)) ℤ}, Is b'.A X → (n = j + 1 → Xᵀ = X → WittSubspaceNs580 X g d) → _ := fun ⟨e, q⟩ t =>
    matrix_linear_eq_zero_lem_1076 red.1 sc E nm (detDef_22 b' e.symm) (q ▸ t (Fin.equiv_iff_eq.1 ⟨e⟩) (q ▸ congrArg (submatrix · e.symm e.symm) s) :)
      ⟨(matrix_linear_mem_lem_2576 𝔲 μ m).1, (matrix_linear_mem_lem_2576 𝔲 μ m).2, m0⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ : j = 4 ∧ g = 24 ∧ d = 16 ∨ j = 5 ∧ g = 24 ∧ d = 16 ∨
    j = 5 ∧ g = 36 ∧ d = 27 ∨ j = 6 ∧ g = 36 ∧ d = 27 := by omega
  all_goals
    rcases core_arithmetic_exists_lem_226 _ b'.A (matrix_linear_eq_lem_4722 b') with q | q | q | ⟨-, q⟩ | q | q | q | q | q <;> refine k q fun o s => ?_ <;>
      first | omega | exact absurd s (by decide) | skip
  exacts [core_arithmetic_eq_lem_5682, core_arithmetic_eq_lem_8656, core_arithmetic_eq_lem_470.1, core_arithmetic_eq_lem_21754.1, core_arithmetic_eq_lem_10458.1, core_arithmetic_eq_lem_470.2, core_arithmetic_eq_lem_21754.2, core_arithmetic_eq_lem_10458.2, core_arithmetic_eq_lem_3790, core_arithmetic_eq_lem_13378, core_arithmetic_eq_lem_17430]

end PureShimura.LT.R
