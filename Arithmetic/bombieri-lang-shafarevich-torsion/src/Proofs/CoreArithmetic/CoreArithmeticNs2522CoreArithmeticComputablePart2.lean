import Proofs.ArtinGalois.CoreArithmeticNs2522CoreArithmeticModel
import Proofs.AbelianHeights.CoreArithmeticNs2522MvpolyPolyExists

namespace CoreArithmeticNs2522

open Module NumberField SchemesCurvesGaloisNs4

theorem CoreArithmeticNs150.core_arithmetic_prop_of_computable_lem {β : ℕ → ℕ} (h : CoreArithmeticNs150 β) (r : ℕ) : ∃ H : ℕ → ℕ, Computable H ∧ (∀ n, r ≤ H n) ∧
    ∀ n, IsDiscrFinrankMatrixLePred (β n) n fun {_ _ _ g} F => ∃ X : CombinatoricsGraphNs30 g (H n).factorial _ _, F.AbelianHeightsNs8 X := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun n => H n + r, ArtinGaloisNs790.LinearRecurrenceNatNs8.add hH (.const r), fun _ => le_add_self, fun n K _ A e g F a b c d => ?_⟩
  obtain ⟨X, hX⟩ := h n K A e g F a b c d
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (Nat.le_add_right (H n) r)
  exact ⟨{ X with
    ne_zero := Nat.factorial_ne_zero _
    exponent := fun l => by rw [hq, mul_nsmul, map_nsmul, X.exponent, nsmul_zero] }, hX⟩

attribute [local irreducible] Computable in
theorem core_arithmetic_prop_of_computable_lem_16 {β : ℕ → ℕ} (hβ : Computable β) (frames : IsSchemesCurvesExistsPred94) (linear : SchemesCurvesNs18)
    (covers : CoreArithmeticNs150 β) (abelian_heights_eq_zero_lem_152 : IsComputableExistsPred204 β) (convex_measure_prop_lem_264 : IsArtinGaloisIffPred42) (discr_log_prime_le_lem : IsDiscrPrimeIffPred)
    (IsConvexMeasureLePred50 : IsSubmoduleMemPred6) : IsDiscrFinrankComputableExistsPred2 β := by
  obtain ⟨k, hk, complex_analytic_ne_zero_lem_6, covers⟩ := covers.core_arithmetic_prop_of_computable_lem 6
  obtain ⟨B, hB, abelian_heights_eq_zero_lem_152⟩ := abelian_heights_eq_zero_lem_152
  have h₁ : Computable fun n => abelianHeightsDef_582 (β n) (k n).factorial := by
    unfold abelianHeightsDef_582 wittSubspaceDef_174
    fun_prop
  have h₂ : Computable fun n => B n (abelianHeightsDef_582 (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, IsAbelianHeightsNeZeroPred42 (β n) n (k n).factorial
      (B n (abelianHeightsDef_582 (β n) (k n).factorial)) + n * B n (abelianHeightsDef_582 (β n) (k n).factorial) *
        (2 * abelianHeightsDef_582 (β n) (k n).factorial ^ 2) + B n (abelianHeightsDef_582 (β n) (k n).factorial) = D n :=
    ⟨_, ArtinGaloisNs790.LinearRecurrenceNatNs8.add (ArtinGaloisNs790.LinearRecurrenceNatNs8.add (computable_eq_lem_616 hβ (by fun_prop) h₂) (ArtinGaloisNs790.LinearRecurrenceNatNs8.mul (ArtinGaloisNs790.LinearRecurrenceNatNs8.mul .id h₂)
      (ArtinGaloisNs790.LinearRecurrenceNatNs8.mul (.const 2) (ArtinGaloisNs790.LinearRecurrenceNatNs8.pow h₁ (.const 2))))) h₂, fun _ => rfl⟩
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, 3 ^ (D n * D n) = H n := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => (H n * H n) ^ H n * 2 ^ H n * H n ^ H n + H n + ((k n).factorial + D n + D n), by fun_prop,
    fun K _ n A hn hd matrix_linear_eq_lem_10600 ⟨d₂, good⟩ => ?_⟩
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) matrix_linear_eq_lem_10600
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := abelian_heights_eq_zero_lem_152 n (abelianHeightsDef_582 (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (abelianHeightsDef_582 (dim A) (k n).factorial) X (by unfold abelianHeightsDef_582 wittSubspaceDef_174; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (abelian_heights_le_lem_1034 (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, p, q, r, -⟩ := core_arithmetic_prop_of_discr_finrank_lem frames linear convex_measure_prop_lem_264 IsConvexMeasureLePred50 cover d₂ hn hK.1
    ((discr_log_prime_le_lem K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans matrix_linear_eq_lem_10600))
    ⟨le_rfl, good⟩ c₀ h low (eq n) (eq' n)
  exact ⟨_, m, C, .trans (by decide) (Nat.factorial_dvd_factorial (complex_analytic_ne_zero_lem_6 n)), p, q, r⟩

end CoreArithmeticNs2522
