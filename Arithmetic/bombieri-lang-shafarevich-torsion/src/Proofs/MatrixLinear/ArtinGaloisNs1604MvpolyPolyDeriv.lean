import Proofs.MatrixLinear.UniformBoundsDerivDvd
import Proofs.MatrixLinear.ArtinGaloisNs1604ComplexAnalytic6

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs1604
open Submodule Set
theorem mvpoly_poly_deriv_eq_lem_24 : UniformBounds.FinrankSubmoduleStruct2 := by
  intro Ω R _ _ _ _ _ κ _ _ y D polynomial_rings_iff_lem_218 M x θ e N finrankDef_12 τ _ δ V m ρ hδ fg m0
  have o : 1 ∈ coreArithmeticDef_62 Ω x := subset_span (finrankDef_12.mem (.inl rfl))
  have abelianHeightsDef_260 : 1 ∈ ArtinGaloisNs2734 Ω (D ·) x := by
    have : ∀ b : Option κ, ∃ i, x i = b.elim 1 y := fun b => finrankDef_12.mem (by
      cases b
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    choose J matrix_eq_zero_lem_168 using this
    exact subset_span ⟨J, matrix_det_eq_lem_276 (D ·) (x ∘ J) (matrix_eq_zero_lem_168 none) (fun a => (D a).map_one_eq_zero) fun a b => (congrArg (D a) (matrix_eq_zero_lem_168 (some b))).trans (polynomial_rings_iff_lem_218.dual a b)⟩
  obtain ⟨c, d, d0, d1, h⟩ := abs_sum_eq_lem_10 x rfl o finrankDef_12.top finrankDef_12.ne δ hδ fg
  obtain ⟨l, hl⟩ : ∃ l, l = ρ * (Fintype.card κ + 1) + 3 * c * ρ := ⟨_, rfl⟩
  have b : ∀ i ≤ ρ, c * (3 * (ρ - i)) + 3 * c * i ≤ m * l - i * m * (Fintype.card κ + 1) := fun i hi => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' m0
    rw [Nat.add_sub_cancel_left, hl]
    refine Nat.le_sub_of_add_le (Nat.le.intro (k := (m + 1) * t * (Fintype.card κ + 1) + m * (3 * c * (i + t))) ?_)
    ring
  refine ⟨l, fun i => (coreArithmeticDef_62 Ω x ^ (3 * c * i)).map (LinearMap.mulLeft Ω (θ ^ (m * l) * d ^ (3 * (ρ - i)))), hl ▸ Nat.le_add_right _ _, ?_, ?_,
    d ^ (3 * (ρ - 0)), mvpolyPolyDef_182 o (pm d1 _) (((Nat.le_add_right _ _).trans (b 0 (Nat.zero_le _))).trans (Nat.sub_le _ _)), pow_ne_zero _ d0, 1, matrix_linear_le_lem_2040 o _, mul_one _⟩
  · rintro i hi v core_arithmetic_eq_lem_15176 _ ⟨u, hu, rfl⟩
    have e1 : 3 * (ρ - i) = 3 * (ρ - (i + 1)) + 3 := by omega
    have := h (m * l) (3 * (ρ - (i + 1))) (3 * c * i) v core_arithmetic_eq_lem_15176 u hu
    rw [← e1, ← Nat.mul_succ] at this
    exact this
  · rintro i hi _ ⟨u, hu, rfl⟩
    have := mul_mem_mul (mul_mem_mul (mem_span_singleton_self (R := Ω) (θ ^ (m * l))) (matrix_linear_le_lem_2040 abelianHeightsDef_260 (i * m))) (mvpolyPolyDef_182 o (complexAnalyticDef_6 (pm d1 (3 * (ρ - i))) hu) (b i hi))
    rw [mul_one, ← mul_assoc] at this
    exact this
end UniformBounds.ArtinGaloisNs1604
