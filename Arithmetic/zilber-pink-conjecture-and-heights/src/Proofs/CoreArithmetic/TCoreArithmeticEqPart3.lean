import Proofs.MatrixLinear.MatrixLinearNs1342CoreArithmeticNs2402
import Proofs.MatrixLinear.TLam
import Proofs.CoreArithmetic.LTNormLe972
import Proofs.CoreArithmetic.LieCoreArithmeticMatrix

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs1342.T
open Matrix Finset PureShimura.Lie PureShimura.LT
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {x y z : IsMvpolyPolyEqPred104 r}

theorem core_arithmetic_eq_lem_986 (x : IsMvpolyPolyEqPred104 r) (i : Fin r) : IsMatrixLinearExistsPred280 A x (x - A *ᵥ Pi.single i (x i)) :=
  ⟨_, AbsVariant.z.s 0 i, by rw [zero_vecMul, sub_zero, zero_add]⟩
theorem core_arithmetic_eq_lem_11626 (a : IsMatrixLinearExistsPred280 A x y) (b : IsMatrixLinearExistsPred280 A y z) : IsMatrixLinearExistsPred280 A x z := by
  obtain ⟨m, o, rfl⟩ := a
  obtain ⟨m', o', rfl⟩ := b
  refine ⟨m + m', ?_, by rw [mulVec_add, sub_sub]⟩
  induction o' with
  | z => rwa [add_zero]
  | s k i _ h => rw [← add_assoc, sub_sub, ← vecMul_transpose, ← add_vecMul]; exact h.s _ i
theorem mvpoly_poly_nat_deg_le_lem : IsSubmoduleMatrixExistsPred := fun r A 𝓜 matrix_linear_le_lem_378 sym l m z => by
  obtain ⟨N, tensorLiouvilleDef_126⟩ := core_arithmetic_exists_lem_578 matrix_linear_le_lem_378 sym
  have h : ComplexAnalyticNs18 A := ⟨sym, matrix_linear_le_lem_378.two, matrix_linear_le_lem_378.neg, tensorLiouvilleDef_126.pos, by simpa using l, fun S _ n c =>
    coe_eq_univ.1 (matrix_linear_le_lem_378.con S n fun i a j => c i a j (mem_univ j))⟩
  have polynomial_rings_eq_lem : ∀ μ ∈ 𝓜, MatrixLinearNs36 A μ := fun μ a v q => m μ a v (tensorLiouvilleDef_126.abs_sum_eq_lem q.1)
  suffices IsValExistsPred50 A 𝓜 by
    obtain ⟨e, f, a, t⟩ := this
    refine ⟨e, f, fun μ k => (h.linear_recurrence_eq_of_computable_lem e).matrixLinearDef_902 (fun x => ⟨0, .z, by rw [mulVec_zero, sub_zero]⟩) (fun x _ i => core_arithmetic_eq_lem_11626 (core_arithmetic_eq_lem_986 x i))
      (fun x y i p => ?_) ((polynomial_rings_eq_lem μ k).linear_recurrence_eq_of_computable_lem e) ?_ (a μ k), t⟩
    · convert core_arithmetic_eq_lem_11626 p (core_arithmetic_eq_lem_986 _ i) using 1
      rw [sub_sub, ← mulVec_add, ← Pi.single_add, Pi.sub_apply, show (A.submatrix e e *ᵥ Pi.single i (y i)) i = 2 * y i from
        (dotProduct_single _ _ _).trans (congrArg (· * _) (matrix_linear_le_lem_378.two _)), show y i + (y i - 2 * y i) = 0 by ring, Pi.single_zero,
        mulVec_zero, sub_zero]
    obtain ⟨_, _, _, _, _, _, t⟩ := t
    exact (t.mu _ ⟨μ, k, rfl⟩).1
  have k : ∀ {n} {X : Matrix (Fin n) (Fin n) ℤ}, Is A X →
      (∀ {𝓝}, ComplexAnalyticNs18 X → (∀ μ ∈ 𝓝, MatrixLinearNs36 X μ) → (∃ x ∈ 𝓝, x ≠ 0) → IsValExistsPred50 X 𝓝) → IsValExistsPred50 A 𝓜 := fun ⟨e, q⟩ t => by
    obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
    subst q
    obtain ⟨x, a, d⟩ := z
    exact polynomial_rings_prop_lem_444 e.symm (t (h.linear_recurrence_eq_of_computable_lem _) (Set.forall_mem_image.2 fun x a => (polynomial_rings_eq_lem x a).linear_recurrence_eq_of_computable_lem _)
      ⟨_, ⟨x, a, rfl⟩, fun o => d (funext fun i => by simpa using congrFun o (e i))⟩)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 + 1 := ⟨r - 2, by omega⟩
  rcases core_arithmetic_exists_lem_226 _ A matrix_linear_le_lem_378 with q | q | q | ⟨l, q⟩ | q | q | q | q | q
  · exact k q matrix_prop_lem_44
  · exact k q fun h => (matrix_eq_lem_1952 h).elim
  · exact k q fun h => (core_arithmetic_eq_of_matrix_lem_314 h).elim
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact k q matrix_prop_lem_32
  exacts [k q core_arithmetic_eq_lem_18460, k q core_arithmetic_eq_lem_14878, k q matrix_prop_lem_6, k q fun h => absurd h.sym (by decide), k q fun h => absurd h.sym (by decide)]

end PureShimura.MatrixLinearNs1342.T
