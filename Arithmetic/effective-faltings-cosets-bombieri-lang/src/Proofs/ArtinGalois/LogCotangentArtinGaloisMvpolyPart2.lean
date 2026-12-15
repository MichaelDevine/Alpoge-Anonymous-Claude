module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace CoreArithmeticNs2600
open MvPolynomial Arithmetic2.V.EffectiveForm

theorem artin_galois_prop_of_mvpoly_poly_lem_152 {γ μ k L n : Type} [Field k] [CharZero k] [Field L] [CharZero L] [Algebra k L] [Fintype n]
    [DecidableEq n] {c : γ → k} (hc : gen c = ⊤) (Z : μ → L)
    (IsConvexMeasureExistsPred82 : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range Z)) (algebraMap k L (c j)))
    {X : n → L} {B : Finset n} (hB : AlgebraicIndependent ℚ (Sum.elim Z fun t : B => X t))
    (R : n → MvPolynomial n k) (h_step_hyp_33862 : ∀ l ∉ B, ∀ j ∉ insert l B, pderiv j (R l) = 0)
    (hR₀ : ∀ l ∉ B, aeval X (R l) = 0) (hR₁ : ∀ l ∉ B, aeval X (pderiv l (R l)) ≠ 0) (V : n → L)
    (hV : ∀ l ∉ B, ∑ j, aeval X (pderiv j (R l)) * V j = 0) (p : MvPolynomial n k) (hp : aeval X p = 0) :
    ∑ j, aeval X (pderiv j p) * V j = 0 := by
  classical
  obtain ⟨D, hD⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_168 (E := ℚ) (C := L) (K := L) hB
    (Sum.elim (fun _ => (0 : L)) fun t : B => V t)
  have val_fld_5042 : ∀ i, D (Z i) = 0 := fun i => by simpa using hD (Sum.inl i)
  have hDX : ∀ t ∈ B, D (X t) = V t := fun t ht => by simpa using hD (Sum.inr ⟨t, ht⟩)
  have h_step_hyp_3686 : ∀ j, D (algebraMap k L (c j)) = 0 := fun j =>
    MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 D (S := Set.range Z) (by rintro _ ⟨i, rfl⟩; exact val_fld_5042 i) (IsConvexMeasureExistsPred82 j)
  have h_eq_hyp_7178 : ∀ f : k, D (algebraMap k L f) = 0 := by
    intro f
    have hf : f ∈ gen c := hc ▸ IntermediateField.mem_top
    exact MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 (D.compAlgebraMap k) (S := Set.range c)
      (by rintro _ ⟨j, rfl⟩; exact h_step_hyp_3686 j) (x := f) (isAlgebraic_algebraMap (⟨f, hf⟩ : gen c))
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (E := ℚ) (C := k) (K := L) D h_eq_hyp_7178
  have h_le_hyp_15368 : ∀ j, v (X j) = V j := by
    intro l
    by_cases hl : l ∈ B
    · rw [core_arithmetic_eq_lem_15176, hDX l hl]
    have h1 := MatrixLinearNs1930.mvpoly_poly_eq_lem_6 v X (R l)
    rw [hR₀ l hl, map_zero] at h1
    have h0 : ∑ j, aeval X (pderiv j (R l)) * (v (X j) - V j) = 0 := by
      simp only [smul_eq_mul] at h1
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← h1, hV l hl, sub_zero]
    rw [Finset.sum_eq_single l] at h0
    · exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (hR₁ l hl))
    · intro j _ hjl
      by_cases hj : j ∈ B
      · rw [core_arithmetic_eq_lem_15176, hDX j hj, sub_self, mul_zero]
      · rw [h_step_hyp_33862 l hl j (by simp [hjl, hj]), map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ l) h
  have h := MatrixLinearNs1930.mvpoly_poly_eq_lem_6 v X p
  rw [hp, map_zero] at h
  simpa [h_le_hyp_15368, smul_eq_mul] using h.symm

end CoreArithmeticNs2600
end Corollaries.LogCotangent
