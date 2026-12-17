module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs4442
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem mvpoly_aeval_eq_zero_of_intermediate_field_lem {γ μ k L n : Type} [Field k] [CharZero k] [Field L] [CharZero L] [Algebra k L] [Fintype n]
    [DecidableEq n] {c : γ → k} (hc : gen c = ⊤) (Z : μ → L)
    (aux_sym_5944 : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range Z)) (algebraMap k L (c j)))
    {X : n → L} {B : Finset n} (hB : AlgebraicIndependent ℚ (Sum.elim Z fun t : B => X t))
    (R : n → MvPolynomial n k) (h_step_29834 : ∀ l ∉ B, ∀ j ∉ insert l B, pderiv j (R l) = 0)
    (hR₀ : ∀ l ∉ B, aeval X (R l) = 0) (hR₁ : ∀ l ∉ B, aeval X (pderiv l (R l)) ≠ 0) (V : n → L)
    (hV : ∀ l ∉ B, ∑ j, aeval X (pderiv j (R l)) * V j = 0) (p : MvPolynomial n k) (hp : aeval X p = 0) :
    ∑ j, aeval X (pderiv j p) * V j = 0 := by
  classical
  obtain ⟨D, hD⟩ := IntermediateFieldDerivationNs38.derivation_eq_lem (E := ℚ) (C := L) (K := L) hB
    (Sum.elim (fun _ => (0 : L)) fun t : B => V t)
  have aux_sym_8274 : ∀ i, D (Z i) = 0 := fun i => by simpa using hD (Sum.inl i)
  have hDX : ∀ t ∈ B, D (X t) = V t := fun t ht => by simpa using hD (Sum.inr ⟨t, ht⟩)
  have h_step_3241 : ∀ j, D (algebraMap k L (c j)) = 0 := fun j =>
    IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D (S := Set.range Z) (by rintro _ ⟨i, rfl⟩; exact aux_sym_8274 i) (aux_sym_5944 j)
  have h_step_41247 : ∀ f : k, D (algebraMap k L f) = 0 := by
    intro f
    have hf : f ∈ gen c := hc ▸ IntermediateField.mem_top
    exact IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 (D.compAlgebraMap k) (S := Set.range c)
      (by rintro _ ⟨j, rfl⟩; exact h_step_3241 j) (x := f) (isAlgebraic_algebraMap (⟨f, hf⟩ : gen c))
  obtain ⟨v, aux_sym_6589⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (E := ℚ) (C := k) (K := L) D h_step_41247
  have h_step_55785 : ∀ j, v (X j) = V j := by
    intro l
    by_cases hl : l ∈ B
    · rw [aux_sym_6589, hDX l hl]
    have h1 := IntermediateFieldDerivationNs38.aeval_lem v X (R l)
    rw [hR₀ l hl, map_zero] at h1
    have h0 : ∑ j, aeval X (pderiv j (R l)) * (v (X j) - V j) = 0 := by
      simp only [smul_eq_mul] at h1
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← h1, hV l hl, sub_zero]
    rw [Finset.sum_eq_single l] at h0
    · exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (hR₁ l hl))
    · intro j _ hjl
      by_cases hj : j ∈ B
      · rw [aux_sym_6589, hDX j hj, sub_self, mul_zero]
      · rw [h_step_29834 l hl j (by simp [hjl, hj]), map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ l) h
  have h := IntermediateFieldDerivationNs38.aeval_lem v X p
  rw [hp, map_zero] at h
  simpa [h_step_55785, smul_eq_mul] using h.symm

end AuxNs4442
end AuxNs3019.AuxNs3294
