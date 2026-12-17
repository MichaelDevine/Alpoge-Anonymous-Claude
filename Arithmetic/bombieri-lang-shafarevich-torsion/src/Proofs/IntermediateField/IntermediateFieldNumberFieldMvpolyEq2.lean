module
public import Proofs.NumberField.NumberFieldPlaceFinrankEq3
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe9

@[expose] public section

namespace aux_sym_5167.AuxStruct51

open Height Module MvPolynomial


theorem aeval_eq_of_mvpoly_lem_61 {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (c : A) (v : σ → A) :
    aeval (fun k ↦ c * v k) p = c ^ n * aeval v p := by
  classical
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [hp.degree_eq_sum_deg_support hd]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem aeval_eq_of_mvpoly_ring_hom_lem_24 {σ A B : Type*} [Field A] [Field B] [CharZero A] [CharZero B] (f : A →+* B)
    (v : σ → A) (p : MvPolynomial σ ℚ) : f (aeval v p) = aeval (fun k ↦ f (v k)) p :=
  comp_aeval_apply v f.toRatAlgHom p

theorem number_field_finrank_ne_zero_of_mvpoly_lem {ι κ : Type*} [Finite ι] [Finite κ] (T : ℕ) (m : ι → ℕ)
    (Q : ι → ℕ → MvPolynomial κ ℚ) (hQ : ∀ i j, (Q i j).IsHomogeneous (j * T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Type) [Field L] [NumberField L] (φ : L →+* ℂ) (x : ι → L) (w : κ → L) (s t : ℂ),
      s ≠ 0 → t ≠ 0 → w ≠ 0 →
      (∀ i, (s * φ (x i)) ^ m i + ∑ j ∈ Finset.range (m i),
        aeval (fun k => t * φ (w k)) (Q i (m i - j)) * (s * φ (x i)) ^ j = 0) →
        logHeight x ≤ T * logHeight w + C * finrank ℚ L := by
  obtain ⟨C, aux_sym_9176, hC⟩ := number_field_finrank_ne_zero_of_mvpoly_lem_2 T m Q hQ
  refine ⟨C, aux_sym_9176, fun L _ _ φ x w s t hs ht hw hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [logHeight_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _))
      (mul_nonneg aux_sym_9176 (Nat.cast_nonneg _))
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
  obtain ⟨ρ, rfl⟩ : ∃ ρ : ℂ, s = ρ * t ^ T := ⟨s / t ^ T, (div_mul_cancel₀ _ (pow_ne_zero _ ht)).symm⟩
  have hρ : ρ ≠ 0 := left_ne_zero_of_mul hs
  have h_step_2030 : ∀ i, (ρ * φ (x i)) ^ m i + ∑ j ∈ Finset.range (m i),
      φ (aeval w (Q i (m i - j))) * (ρ * φ (x i)) ^ j = 0 := by
    intro i
    have h : t ^ (T * m i) * ((ρ * φ (x i)) ^ m i + ∑ j ∈ Finset.range (m i),
        φ (aeval w (Q i (m i - j))) * (ρ * φ (x i)) ^ j) = 0 := by
      rw [← hx i, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [aeval_eq_of_mvpoly_lem_61 (hQ i _), aeval_eq_of_mvpoly_ring_hom_lem_24]
        have hj' : T * m i = (m i - j) * T + T * j := by
          have := (Finset.mem_range.mp hj).le
          zify [this]
          ring
        rw [hj', pow_add]
        ring
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht)
  let _ : Algebra L ℂ := φ.toAlgebra
  have hφ : ∀ a, algebraMap L ℂ a = φ a := fun _ ↦ rfl
  have hint : IsIntegral L (ρ * φ (x i₀)) := by
    refine ⟨Polynomial.X ^ m i₀ + ∑ j ∈ Finset.range (m i₀),
      Polynomial.C (aeval w (Q i₀ (m i₀ - j))) * Polynomial.X ^ j, ?_, ?_⟩
    · refine Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt ?_)
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j hj ↦ ?_
      exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
    · rw [← Polynomial.aeval_def]
      simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hφ]
      exact h_step_2030 i₀
  have h_step_38424 : IsIntegral L ρ := by
    have := hint.mul (isIntegral_algebraMap (R := L) (x := (x i₀)⁻¹))
    rwa [hφ, map_inv₀, mul_assoc, mul_inv_cancel₀ ((map_ne_zero φ).mpr hi₀), mul_one] at this
  let L' := IntermediateField.adjoin L {ρ}
  have : FiniteDimensional L L' := IntermediateField.adjoin.finiteDimensional h_step_38424
  have : NumberField L' := NumberField.of_module_finite L L'
  let r : L' := ⟨ρ, IntermediateField.mem_adjoin_simple_self L ρ⟩
  have hr : r ≠ 0 := fun h ↦ hρ (congrArg Subtype.val h)
  have hw' : algebraMap L L' ∘ w ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
    exact Function.ne_iff.mpr ⟨k, by simpa using hk⟩
  have heq : ∀ i, (r • (algebraMap L L' ∘ x)) i ^ m i + ∑ j ∈ Finset.range (m i),
      aeval (algebraMap L L' ∘ w) (Q i (m i - j)) * (r • (algebraMap L L' ∘ x)) i ^ j = 0 := by
    intro i
    apply (algebraMap L' ℂ).injective
    have hc : ∀ a : L, algebraMap L' ℂ (algebraMap L L' a) = φ a := fun _ ↦ rfl
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, aeval_eq_of_mvpoly_ring_hom_lem_24 (algebraMap L' ℂ), hc, ← aeval_eq_of_mvpoly_ring_hom_lem_24 φ]
    exact h_step_2030 i
  have h := hC L' (r • (algebraMap L L' ∘ x)) (algebraMap L L' ∘ w) hw' heq
  rw [logHeight_smul_eq_logHeight _ hr, finrank_alg_hom_eq_lem_5, finrank_alg_hom_eq_lem_5,
    ← Module.finrank_mul_finrank ℚ L L'] at h
  have hd : (0 : ℝ) < finrank L L' := Nat.cast_pos.mpr Module.finrank_pos
  push_cast at h
  nlinarith [logHeight_nonneg x, logHeight_nonneg w]

end aux_sym_5167.AuxStruct51
