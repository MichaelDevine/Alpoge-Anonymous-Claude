import Proofs.MatrixLinear.OptimalSubvarietiesCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem polynomial_rings_lt_lem_146 (l1 : coefficientNorm) (h1 : IsMatrixLinearIffPred110) (h3 : IsMatrixLinearIffPred138) (h5 : IsMatrixLinearIffPred6) (hp : IsMatrixLePred6) (sl : SL) : MatrixLinearStruct122 := by
  have key : ∀ g r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → ∃ 𝔭 T₀, T₀ ∈ absDef_574 g r ∧ subsetEqualIndicator g 𝔲 ≤ 𝔭 ∧ ∀ T ∈ absDef_574 g r, ConvexMeasureNs1540 𝔭 T := by
    intro g r 𝔲 hs
    obtain ⟨𝔭, p1, p2⟩ := (h5 g r).2.1
    obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
    refine ⟨𝔭, _, ((h3 g r).2.1 τ hτ 0 0 isSymm_zero).1, fun A hA => (p1 A).2 ?_, fun T hT => (p2 T hT).1⟩
    obtain ⟨S, hS, e⟩ := ((h1 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨x, y⟩ := ((h1 g r).2.1 ℚ A 0).2 ⟨0, 0, S, by simp [PolynomialRingsNs660], hs S hS, e⟩
    exact ⟨x, _, y⟩
  intro g r M 𝔲 V _ hs
  refine ⟨fun _ _ => trivial, ?_, fun 𝔮 h_ideal_hyp_114 𝔟 T a _ _ _ b c d => ?_, fun n h_step_hyp_2372 hu => ?_⟩
  · obtain ⟨𝔭, T, a, b, c⟩ := key g r 𝔲 hs
    exact ⟨𝔭, T, c T a, b, fun x hx => artin_galois_mem_lem_1248 _ ((c T a).artin_galois_iff_lem_678.2 (c x hx.2)), trivial⟩
  · obtain ⟨val_fld_1926, val_fld_1400, -, s, -⟩ := sl g r h_ideal_hyp_114 𝔟 𝔲 T a b c d
    exact ⟨val_fld_1926, val_fld_1400, s, trivial⟩
  · obtain ⟨𝔭, T, a, b, c⟩ := key g (r + n) h_step_hyp_2372 fun S' h => by
      obtain ⟨S, hS, rfl⟩ := (hu S').1 h
      have e : Sᵀ = S := hs S hS
      simp only [Matrix.IsSymm, transpose_mul, transpose_transpose, e, Matrix.mul_assoc]
    refine ⟨𝔭, T, c T a, b, trivial, fun x hx => ⟨1, one_mem _, fun w => c _ ?_⟩⟩
    have m := ((hp g r (r + n) (convex_measure_eq_zero_lem_18 r n)).1 x hx.2).1
    obtain ⟨-, core_arithmetic_le_lem_1694, -, y2⟩ := (h3 g (r + n)).1 _ m
    rw [core_arithmetic_eq_lem_248, IsCoreArithmeticEqPred10, y2]
    exact ((h3 g (r + n)).2.1 _ m.2 _ _ (core_arithmetic_le_lem_1694.add (isSymm_diagonal _))).1

end OptimalSubvarieties
