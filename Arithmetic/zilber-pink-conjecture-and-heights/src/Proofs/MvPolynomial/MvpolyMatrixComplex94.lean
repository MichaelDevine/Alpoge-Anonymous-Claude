import Proofs.MvPolynomial.MvpolyPolyMatrixEq74

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem aux_lem_18037 (l1 : AuxNs382) (h1 : auxDef_11792) (h3 : auxDef_13014) (h5 : finrankComplexIInfDef) (hp : auxDef_1957) (sl : SL) : auxDef_4493 := by
  have key : ∀ g r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → ∃ 𝔭 T₀, T₀ ∈ aux_sym_10858 g r ∧ aux_decl_215 g 𝔲 ≤ 𝔭 ∧ ∀ T ∈ aux_sym_10858 g r, aux_sym_7570 𝔭 T := by
    intro g r 𝔲 hs
    obtain ⟨𝔭, p1, p2⟩ := (h5 g r).2.1
    obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
    refine ⟨𝔭, _, ((h3 g r).2.1 τ hτ 0 0 isSymm_zero).1, fun A hA => (p1 A).2 ?_, fun T hT => (p2 T hT).1⟩
    obtain ⟨S, hS, e⟩ := ((h1 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨x, y⟩ := ((h1 g r).2.1 ℚ A 0).2 ⟨0, 0, S, by simp [aux_sym_2941], hs S hS, e⟩
    exact ⟨x, _, y⟩
  intro g r M 𝔲 V _ hs
  refine ⟨fun _ _ => trivial, ?_, fun 𝔮 h_step_41492 𝔟 T a _ _ _ b c d => ?_, fun n h_step_2034 hu => ?_⟩
  · obtain ⟨𝔭, T, a, b, c⟩ := key g r 𝔲 hs
    exact ⟨𝔭, T, c T a, b, fun x hx => aux_mem_lem_2483 _ ((c T a).aux_lem_26489.2 (c x hx.2)), trivial⟩
  · obtain ⟨h_step_15204, aux_sym_2540, -, s, -⟩ := sl g r h_step_41492 𝔟 𝔲 T a b c d
    exact ⟨h_step_15204, aux_sym_2540, s, trivial⟩
  · obtain ⟨𝔭, T, a, b, c⟩ := key g (r + n) h_step_2034 fun S' h => by
      obtain ⟨S, hS, rfl⟩ := (hu S').1 h
      have e : Sᵀ = S := hs S hS
      simp only [Matrix.IsSymm, transpose_mul, transpose_transpose, e, Matrix.mul_assoc]
    refine ⟨𝔭, T, c T a, b, trivial, fun x hx => ⟨1, one_mem _, fun w => c _ ?_⟩⟩
    have m := ((hp g r (r + n) (aux_decl_271 r n)).1 x hx.2).1
    obtain ⟨-, aux_sym_2778, -, y2⟩ := (h3 g (r + n)).1 _ m
    rw [aux_sym_324, aux_sym_240, y2]
    exact ((h3 g (r + n)).2.1 _ m.2 _ _ (aux_sym_2778.add (isSymm_diagonal _))).1

end aux_sym_2832
