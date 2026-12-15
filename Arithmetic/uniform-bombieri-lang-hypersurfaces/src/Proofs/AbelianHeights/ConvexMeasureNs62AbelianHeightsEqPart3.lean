module
public import Proofs.CoreArithmetic.ConvexMeasureNs62DetMatrix4
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart5
public import Proofs.AbelianHeights.ConvexMeasureNs62DetNeZero
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart33
import Proofs.CombinatoricsGraph.CorollariesMatrixLinearEq
import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart2
import Proofs.CoreArithmetic.CorollariesMatrixCardZmod
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart21
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart26
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart17

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section h_step_hyp_17016

variable {L : Type} [Field L] [NumberField L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
  {w : HeightOneSpectrum (𝓞 L)} {τ : ℍ} {combinatoricsGraphDef_230 : L} {ξ : Fin 3 → (Fin 2 → ZMod p) → L}

private lemma abelian_heights_eq_lem_3154 {c : ℕ} {U : SL(2, ℤ)}
    (hU : U ∈ combinatoricsGraphDef_220 c) : U ^ 6 = 1 ∨ U ^ 6 = -1 := by
  unfold combinatoricsGraphDef_220 at hU
  split_ifs at hU <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hU <;>
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

omit [Fact p.Prime] in
private lemma abelian_heights_eq_of_zmod_lem_6 (h_step_hyp_38926 : ι combinatoricsGraphDef_230 = discrMatrixDef τ) (hξ : ∀ k b, ι (ξ k b) = absZmodDef_24 k p b τ)
    (hj : discrMatrixDef τ ≠ 0) (hj1 : discrMatrixDef τ - 1728 ≠ 0) (a b : Fin 2 → ZMod p) :
    ι ((ξ 0 a - ξ 0 b) ^ 12 / (combinatoricsGraphDef_230 ^ 4 * (combinatoricsGraphDef_230 - 1728) ^ 6)) = zmodDef_236 p a b τ := by
  have hD := discr_ne_zero_lem_16 τ
  have matrix_eq_zero_lem_168 : discrMatrixDef τ = abelianHeightsDef_246 τ ^ 3 / abelianHeightsDef_74 τ := (core_arithmetic_eq_lem_15306.2.2.2 τ).symm
  have hJ1 : discrMatrixDef τ - 1728 = abelianHeightsDef_328 τ ^ 2 / abelianHeightsDef_74 τ := by
    rw [matrix_eq_zero_lem_168, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    simp only [abelianHeightsDef_74]
    ring
  have h4 : abelianHeightsDef_246 τ ≠ 0 := by
    intro h
    apply hj
    rw [matrix_eq_zero_lem_168, h]
    simp
  have core_arithmetic_eq_lem_23628 : abelianHeightsDef_328 τ ≠ 0 := by
    intro h
    apply hj1
    rw [hJ1, h]
    simp
  rw [map_div₀, map_pow, map_sub, hξ, hξ, map_mul, map_pow, map_pow, map_sub, h_step_hyp_38926, map_ofNat, hJ1,
    matrix_eq_zero_lem_168]
  simp only [absZmodDef_24, zmodDef_236]
  field_simp

private lemma abelian_heights_eq_of_matrix_val_lem (hζ : IsPrimitiveRoot ζ p) (h_le_hyp_9434 : valPrimeSpectrumDef_6 w (6 * p : L) = 0)
    (h_step_hyp_38926 : ι combinatoricsGraphDef_230 = discrMatrixDef τ) (hj0 : w.valuation L combinatoricsGraphDef_230 = 1) (hj1 : w.valuation L (combinatoricsGraphDef_230 - 1728) = 1)
    (hξ : ∀ k b, ι (ξ k b) = absZmodDef_24 k p b τ) {σ : L →+* L}
    (hσ : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (h_eq_hyp_7724 : ∀ k b, σ (ξ k b) = ξ k (M *ᵥ b))
    (hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0) (a : Fin 2 → ZMod p) : M *ᵥ a = a ∨ M *ᵥ a = -a := by
  rcases eq_or_ne a 0 with rfl | ha
  · left
    simp
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  set b := M *ᵥ a with hb
  have polynomial_rings_eq_lem_496 : b ≠ 0 := hM a ha
  have h_step_hyp_45388 := (val_eq_lem_50 w (Fact.out : p.Prime).ne_zero h_le_hyp_9434).2.2
  have h_lt_hyp_4 : combinatoricsGraphDef_230 ≠ 0 := by
    rintro rfl
    simp at hj0
  have h_ne_zero_hyp_680 : combinatoricsGraphDef_230 - 1728 ≠ 0 := by
    intro h
    rw [h] at hj1
    simp at hj1
  have hj : discrMatrixDef τ ≠ 0 := by
    rw [← h_step_hyp_38926]
    exact (map_ne_zero ι).2 h_lt_hyp_4
  have h_lt_hyp_1314 : discrMatrixDef τ - 1728 ≠ 0 := by
    rw [← h_step_hyp_38926, ← map_ofNat ι 1728, ← map_sub]
    exact (map_ne_zero ι).2 h_ne_zero_hyp_680
  have hden : w.valuation L (combinatoricsGraphDef_230 ^ 4 * (combinatoricsGraphDef_230 - 1728) ^ 6) = 1 := by
    rw [map_mul, map_pow, map_pow, hj0, hj1]
    simp
  set u : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → L :=
    fun x => (ξ 0 x.1 - ξ 0 x.2) ^ 12 / (combinatoricsGraphDef_230 ^ 4 * (combinatoricsGraphDef_230 - 1728) ^ 6) with hu
  have zmodDef_48 : ∀ x, w.valuation L (u x) = w.valuation L (ξ 0 x.1 - ξ 0 x.2) ^ 12 := by
    intro x
    simp only [hu]
    rw [map_div₀, hden, div_one, map_pow]
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w.valuation L (u x) ≤ 1 := by
    intro x h₁ h₂
    have i₁ := val_le_of_zmod_lem hζ h_le_hyp_9434 h_step_hyp_38926 hj0.le hξ 0 h₁
    have i₂ := val_le_of_zmod_lem hζ h_le_hyp_9434 h_step_hyp_38926 hj0.le hξ 0 h₂
    rw [zmodDef_48]
    exact pow_le_one' ((Valuation.map_sub _ _ _).trans (max_le i₁ i₂)) _
  obtain ⟨s, k, m, c, y, hbs, hk, hs, -, hy, h_mem_hyp_4048, mvpoly_poly_tot_deg_le_lem_206⟩ :=
    prod_zmod_exists_of_prime_lem_2 (matrix_linear_eq_lem_8756 core_arithmetic_eq_lem_788)
      core_arithmetic_eq_lem_5572 p b a polynomial_rings_eq_lem_496 ha coeff_ne_zero_of_val_lem.1 coeff_ne_zero_of_val_lem.2
  obtain ⟨y', h_step_hyp_41982, rfl⟩ :=
    Subring.mem_map.1 (val_le_of_prime_spectrum_prime_lem_4 (ι := ι) (w := w) hζ hy)
  have h_val_le_hyp_6 : w.valuation L y' ≤ 1 := h_step_hyp_41982
  set U : L := (∏ x ∈ s, (p : L) ^ 24 * u x) ^ k with hU
  have h_step_hyp_14534 : ι U = c := by
    rw [← mvpoly_poly_tot_deg_le_lem_206 τ, hU, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (abelian_heights_eq_of_zmod_lem_6 h_step_hyp_38926 hξ hj h_lt_hyp_1314 x.1 x.2)
  have hUy : U * y' = (p : L) ^ m :=
    ι.injective (by rw [map_mul, h_step_hyp_14534, h_mem_hyp_4048, map_pow, map_natCast])
  have IsSumExistsPred28 : 1 ≤ w.valuation L U := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w.valuation L) hUy
    rw [map_mul, map_pow (w.valuation L) (p : L) m, h_step_hyp_45388, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt h_val_le_hyp_6).ne h
  have hvU : w.valuation L U = (∏ x ∈ s, w.valuation L (u x)) ^ k := by
    rw [hU, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, h_step_hyp_45388, one_pow, one_mul]
  have hunit : w.valuation L (u (b, a)) = 1 := by
    refine le_antisymm (hint (b, a) polynomial_rings_eq_lem_496 ha) (not_lt.1 fun hlt => ?_)
    have hlt' : ∏ x ∈ s, w.valuation L (u x) < 1 := by
      rw [← Finset.mul_prod_erase s _ hbs]
      refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
      have hxs := hs x (Finset.mem_of_mem_erase hx)
      exact hint x hxs.1 hxs.2.1
    have h := pow_lt_one₀ zero_le hlt' hk.ne'
    rw [← hvU] at h
    exact absurd IsSumExistsPred28 (not_le.2 h)
  have hsep : w.valuation L (ξ 0 b - ξ 0 a) = 1 := by
    rw [zmodDef_48] at hunit
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 hunit
  have h_eq_hyp_3334 := hσ _ (val_le_of_zmod_lem hζ h_le_hyp_9434 h_step_hyp_38926 hj0.le hξ 0 ha)
  rw [h_eq_hyp_7724, hsep] at h_eq_hyp_3334
  exact lt_irrefl _ h_eq_hyp_3334

end h_step_hyp_17016

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem abelian_heights_prop_of_prime_spectrum_val_lem_4 (f : Frame W p L) (hp : 1000 ≤ p) (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L)
    (a : F →+* L) (hsa : (s : L →+* L).comp a = a) (hw : valPrimeSpectrumDef_6 w (6 * p : L) = 0)
    (h_step_hyp_29518 : 0 ≤ valPrimeSpectrumDef_6 w (a (jInv W)))
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) :
    IsZmodMatrixZmodExistsPred (f.S s a ^ 6) := by
  have h_le_hyp_1826 : 7 ≤ p := by omega
  set M := f.S s a with h_step_hyp_22732
  set combinatoricsGraphDef_230 := a (jInv W) with h_lt_hyp_4
  have h_step_hyp_38926 : f.ι combinatoricsGraphDef_230 = discrMatrixDef (f.τ a) := f.invariant a
  have h_eq_hyp_7724 : ∀ k b, (s : L →+* L) (f.ξ a k b) = f.ξ a k (M *ᵥ b) := fun k b => by
    have h := f.core_arithmetic_eq_lem_24108 s a k b
    rw [hsa] at h
    exact h
  have hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0 := fun b hb h0 => by
    apply hb
    have := congrArg (M.adjugate *ᵥ ·) h0
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
    exact (smul_eq_zero.1 this).resolve_left (det_ne_zero_lem_92 f s a)
  have h_val_le_hyp_8 : w.valuation L combinatoricsGraphDef_230 ≤ 1 := by
    unfold valPrimeSpectrumDef_6 at h_step_hyp_29518
    by_cases h0 : w.valuation L combinatoricsGraphDef_230 = 0
    · rw [h0]
      exact zero_le_one
    · rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero] at h_step_hyp_29518
      exact h_step_hyp_29518
  have h_mem_hyp_3948 : ∀ g U : SL(2, ℤ), U ^ 6 = 1 ∨ U ^ 6 = -1 →
      M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) → IsZmodMatrixZmodExistsPred (M ^ 6) := by
    intro g U h_le_hyp_15354 hMU
    have mvpoly_poly_coeff_eq_lem_106 : ∀ X : SL(2, ℤ), (X.1.map ((↑) : ℤ → ZMod p)) ^ 6 = (X ^ 6).1.map (↑) := fun X => by
      rw [Matrix.SpecialLinearGroup.coe_pow]
      exact (map_pow (Int.castRingHom (ZMod p)).mapMatrix X.1 6).symm
    rw [hMU, mvpoly_poly_coeff_eq_lem_106, conj_pow]
    rcases h_le_hyp_15354 with h | h
    · exact ⟨1, by rw [h]; simp⟩
    · have e : (-1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = -1 := by
        rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
        exact (map_neg (Int.castRingHom (ZMod p)).mapMatrix 1).trans (by rw [map_one])
      exact ⟨-1, by rw [h, mul_neg, mul_one, neg_mul, mul_inv_cancel, e]; simp⟩
  by_cases h0 : w.valuation L combinatoricsGraphDef_230 < 1
  · obtain ⟨g, U, hU, hMU⟩ := abelian_heights_prop_of_matrix_val_lem h_le_hyp_1826 f.root hw h_step_hyp_38926 (f.prop_fld_1828 a)
      (c := 0) (Or.inl rfl) (by simpa using h0) hs h_eq_hyp_7724 hM
    exact h_mem_hyp_3948 g U (abelian_heights_eq_lem_3154 hU) hMU
  by_cases h1 : w.valuation L (combinatoricsGraphDef_230 - 1728) < 1
  · obtain ⟨g, U, hU, hMU⟩ := abelian_heights_prop_of_matrix_val_lem h_le_hyp_1826 f.root hw h_step_hyp_38926 (f.prop_fld_1828 a)
      (c := 1728) (Or.inr rfl) (by simpa using h1) hs h_eq_hyp_7724 hM
    exact h_mem_hyp_3948 g U (abelian_heights_eq_lem_3154 hU) hMU
  have hj0 : w.valuation L combinatoricsGraphDef_230 = 1 := le_antisymm h_val_le_hyp_8 (not_lt.1 h0)
  have h1728 : w.valuation L (1728 : L) ≤ 1 := by
    have hn : ∀ n : ℕ, w.valuation L (n : L) ≤ 1 := fun n => by
      simpa using w.valuation_le_one (K := L) (n : 𝓞 L)
    exact_mod_cast hn 1728
  have hj1 : w.valuation L (combinatoricsGraphDef_230 - 1728) = 1 :=
    le_antisymm ((Valuation.map_sub _ _ _).trans (max_le h_val_le_hyp_8 h1728)) (not_lt.1 h1)
  have matrix_linear_eq_lem_7668 := abelian_heights_eq_of_matrix_val_lem f.root hw h_step_hyp_38926 hj0 hj1 (f.prop_fld_1828 a) hs h_eq_hyp_7724 hM
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := matrix_card_zmod_eq_lem p {1, -1} M 1 h_le_hyp_1826 hμ fun b => by
    rcases matrix_linear_eq_lem_7668 b with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
  rw [Matrix.mul_one] at hMU
  rcases Finset.mem_insert.1 hU with hU | hU
  · exact ⟨1, by rw [hMU, hU]; simp⟩
  · rw [Finset.mem_singleton.1 hU] at hMU
    exact ⟨1, by rw [hMU]; norm_num⟩

end Corollaries.ConvexMeasureNs62
