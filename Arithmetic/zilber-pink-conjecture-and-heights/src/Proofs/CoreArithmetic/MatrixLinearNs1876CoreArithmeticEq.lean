import Mathlib
import Proofs.CoreArithmetic.MatrixLinearNs1876ArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1876
open PureShimura PureShimura.MatrixLinearNs1232 Matrix

theorem core_arithmetic_eq_lem_11540 {K : Type} [CommRing K] {R R' : ℕ} {x : K} (h : PolynomialRingsNs410 R x) (l : R ≤ R') : PolynomialRingsNs410 R' x := by
  obtain ⟨P, p0, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h
  exact ⟨P, p0, p1.trans l, fun i => (p2 i).trans (by exact_mod_cast l), core_arithmetic_ne_zero_lem_70⟩

theorem core_arithmetic_le_lem_3830 (R : ℕ) : 2 * R + 3 ≤ A 1 R := by
  show 2 * R + 3 ≤ ack 6 R
  rw [← ack_two]
  exact ack_le_ack (by norm_num) le_rfl

theorem core_arithmetic_eq_lem_2084 : IsCoreArithmeticExistsPred32 := by
  intro D D' R ⟨b, ⟨n1, c1⟩, a1⟩ ⟨_, ⟨polynomial_rings_not_lem_24, c2⟩, a2⟩
  have l := core_arithmetic_le_lem_3830 R
  unfold ContainsSpecialLinear at b
  have hR : ((R : ℤ)) ≤ ((A 1 R : ℕ) : ℤ) := by exact_mod_cast (by omega : R ≤ A 1 R)
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · show 65536 ≤ A 1 R
    omega
  · show D.n + D'.n ≤ A 1 R
    omega
  · intro i j k
    show |(contDef_4 D.L D'.L).c i j k| ≤ ((A 1 R : ℕ) : ℤ)
    obtain ⟨i, rfl⟩ := (complexAnalyticDef_42 D.n D'.n).surjective i
    obtain ⟨j, rfl⟩ := (complexAnalyticDef_42 D.n D'.n).surjective j
    obtain ⟨k, rfl⟩ := (complexAnalyticDef_42 D.n D'.n).surjective k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp only [contDef_4, core_arithmetic_eq_lem_24196, Sum.elim_inl, Sum.elim_inr, core_arithmetic_eq_lem_25100, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, abs_zero] <;>
      first | exact (c1 _ _ _).trans hR | exact (c2 _ _ _).trans hR | positivity
  · rintro ⟨p, u⟩
    obtain ⟨i, rfl⟩ := (complexAnalyticDef_42 D.n D'.n).surjective (p : Fin (D.n + D'.n))
    rcases i with i | i
    · have e : MatrixLinearNs44.e (K := ℝ) (coeffDef_22 D D').y₀ (complexAnalyticDef_42 D.n D'.n (.inl i), u) = MatrixLinearNs44.e (K := ℝ) D.y₀ (i, u) := by
        show tendstoDef_18 D.y₀ D'.y₀ (complexAnalyticDef_42 D.n D'.n (.inl i)) = D.y₀ i
        rw [core_arithmetic_eq_lem_24196]; rfl
      rw [e]
      exact core_arithmetic_eq_lem_11540 (a1 (i, u)) (by omega)
    · have e : MatrixLinearNs44.e (K := ℝ) (coeffDef_22 D D').y₀ (complexAnalyticDef_42 D.n D'.n (.inr i), u) = MatrixLinearNs44.e (K := ℝ) D'.y₀ (i, u) := by
        show tendstoDef_18 D.y₀ D'.y₀ (complexAnalyticDef_42 D.n D'.n (.inr i)) = D'.y₀ i
        rw [core_arithmetic_eq_lem_24196]; rfl
      rw [e]
      exact core_arithmetic_eq_lem_11540 (a2 (i, u)) (by omega)

end PureShimuraBounds.MatrixLinearNs1876
