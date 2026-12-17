module
public import Proofs.NumberField.NumberFieldMatrixDet47
public import Proofs.NumberField.NumberFieldValuationPoly5
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero4
import Proofs.Complex.ComplexEq2
import Proofs.PowerSeries.PowerSeriesZmodPrime2
import Proofs.MvPolynomial.MvpolyPolySubmodule36
import Proofs.Matrix.MatrixZmodCard
import Proofs.General.AuxLemmas1021
import Proofs.Topology.ComplexFilter4
import Proofs.Topology.ComplexFilter2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section h_step_15004

variable {L : Type} [Field L] [NumberField L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
  {w : HeightOneSpectrum (𝓞 L)} {τ : ℍ} {aux_sym_3518 : L} {ξ : Fin 3 → (Fin 2 → ZMod p) → L}

private lemma aux_eq_lem_16166 {c : ℕ} {U : SL(2, ℤ)}
    (hU : U ∈ finsetDef_139 c) : U ^ 6 = 1 ∨ U ^ 6 = -1 := by
  unfold finsetDef_139 at hU
  split_ifs at hU <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hU <;>
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

omit [Fact p.Prime] in
private lemma eq_of_zmod_lem_102 (h_step_34390 : ι aux_sym_3518 = aux_sym_10519 τ) (hξ : ∀ k b, ι (ξ k b) = zmodComplexDef_17 k p b τ)
    (hj : aux_sym_10519 τ ≠ 0) (hj1 : aux_sym_10519 τ - 1728 ≠ 0) (a b : Fin 2 → ZMod p) :
    ι ((ξ 0 a - ξ 0 b) ^ 12 / (aux_sym_3518 ^ 4 * (aux_sym_3518 - 1728) ^ 6)) = zmodComplexDef_13 p a b τ := by
  have hD := aux_ne_zero_lem_948 τ
  have aux_sym_5952 : aux_sym_10519 τ = complexDef_157 τ ^ 3 / complexDef_55 τ := (aux_lem_19774.2.2.2 τ).symm
  have hJ1 : aux_sym_10519 τ - 1728 = complexDef_214 τ ^ 2 / complexDef_55 τ := by
    rw [aux_sym_5952, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    simp only [complexDef_55]
    ring
  have h4 : complexDef_157 τ ≠ 0 := by
    intro h
    apply hj
    rw [aux_sym_5952, h]
    simp
  have aux_sym_10106 : complexDef_214 τ ≠ 0 := by
    intro h
    apply hj1
    rw [hJ1, h]
    simp
  rw [map_div₀, map_pow, map_sub, hξ, hξ, map_mul, map_pow, map_pow, map_sub, h_step_34390, map_ofNat, hJ1,
    aux_sym_5952]
  simp only [zmodComplexDef_17, zmodComplexDef_13]
  field_simp

private lemma eq_of_matrix_ring_hom_lem_36 (hζ : IsPrimitiveRoot ζ p) (h_step_33581 : aux_sym_7900 w (6 * p : L) = 0)
    (h_step_34390 : ι aux_sym_3518 = aux_sym_10519 τ) (hj0 : w.valuation L aux_sym_3518 = 1) (hj1 : w.valuation L (aux_sym_3518 - 1728) = 1)
    (hξ : ∀ k b, ι (ξ k b) = zmodComplexDef_17 k p b τ) {σ : L →+* L}
    (hσ : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (h_step_44372 : ∀ k b, σ (ξ k b) = ξ k (M *ᵥ b))
    (hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0) (a : Fin 2 → ZMod p) : M *ᵥ a = a ∨ M *ᵥ a = -a := by
  rcases eq_or_ne a 0 with rfl | ha
  · left
    simp
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  set b := M *ᵥ a with hb
  have aux_sym_989 : b ≠ 0 := hM a ha
  have h_step_40064 := (aux_eq_lem_1713 w (Fact.out : p.Prime).ne_zero h_step_33581).2.2
  have h_step_316 : aux_sym_3518 ≠ 0 := by
    rintro rfl
    simp at hj0
  have h_step_19944 : aux_sym_3518 - 1728 ≠ 0 := by
    intro h
    rw [h] at hj1
    simp at hj1
  have hj : aux_sym_10519 τ ≠ 0 := by
    rw [← h_step_34390]
    exact (map_ne_zero ι).2 h_step_316
  have h_step_32404 : aux_sym_10519 τ - 1728 ≠ 0 := by
    rw [← h_step_34390, ← map_ofNat ι 1728, ← map_sub]
    exact (map_ne_zero ι).2 h_step_19944
  have hden : w.valuation L (aux_sym_3518 ^ 4 * (aux_sym_3518 - 1728) ^ 6) = 1 := by
    rw [map_mul, map_pow, map_pow, hj0, hj1]
    simp
  set u : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → L :=
    fun x => (ξ 0 x.1 - ξ 0 x.2) ^ 12 / (aux_sym_3518 ^ 4 * (aux_sym_3518 - 1728) ^ 6) with hu
  have aux_sym_1515 : ∀ x, w.valuation L (u x) = w.valuation L (ξ 0 x.1 - ξ 0 x.2) ^ 12 := by
    intro x
    simp only [hu]
    rw [map_div₀, hden, div_one, map_pow]
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w.valuation L (u x) ≤ 1 := by
    intro x h₁ h₂
    have i₁ := le_of_zmod_lem_50 hζ h_step_33581 h_step_34390 hj0.le hξ 0 h₁
    have i₂ := le_of_zmod_lem_50 hζ h_step_33581 h_step_34390 hj0.le hξ 0 h₂
    rw [aux_sym_1515]
    exact pow_le_one' ((Valuation.map_sub _ _ _).trans (max_le i₁ i₂)) _
  obtain ⟨s, k, m, c, y, hbs, hk, hs, -, hy, h_step_52055, aux_sym_8200⟩ :=
    zmod_complex_ne_zero_lem_4 (aux_lem_20579 aux_lem_1193)
      aux_lem_7194 p b a aux_sym_989 ha aux_sym_8036.1 aux_sym_8036.2
  obtain ⟨y', h_step_37032, rfl⟩ :=
    Subring.mem_map.1 (le_of_prime_complex_lem_2 (ι := ι) (w := w) hζ hy)
  have h_step_16418 : w.valuation L y' ≤ 1 := h_step_37032
  set U : L := (∏ x ∈ s, (p : L) ^ 24 * u x) ^ k with hU
  have h_step_12814 : ι U = c := by
    rw [← aux_sym_8200 τ, hU, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (eq_of_zmod_lem_102 h_step_34390 hξ hj h_step_32404 x.1 x.2)
  have hUy : U * y' = (p : L) ^ m :=
    ι.injective (by rw [map_mul, h_step_12814, h_step_52055, map_pow, map_natCast])
  have aux_sym_1561 : 1 ≤ w.valuation L U := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w.valuation L) hUy
    rw [map_mul, map_pow (w.valuation L) (p : L) m, h_step_40064, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt h_step_16418).ne h
  have hvU : w.valuation L U = (∏ x ∈ s, w.valuation L (u x)) ^ k := by
    rw [hU, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, h_step_40064, one_pow, one_mul]
  have hunit : w.valuation L (u (b, a)) = 1 := by
    refine le_antisymm (hint (b, a) aux_sym_989 ha) (not_lt.1 fun hlt => ?_)
    have hlt' : ∏ x ∈ s, w.valuation L (u x) < 1 := by
      rw [← Finset.mul_prod_erase s _ hbs]
      refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
      have hxs := hs x (Finset.mem_of_mem_erase hx)
      exact hint x hxs.1 hxs.2.1
    have h := pow_lt_one₀ zero_le hlt' hk.ne'
    rw [← hvU] at h
    exact absurd aux_sym_1561 (not_le.2 h)
  have hsep : w.valuation L (ξ 0 b - ξ 0 a) = 1 := by
    rw [aux_sym_1515] at hunit
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 hunit
  have h_step_18966 := hσ _ (le_of_zmod_lem_50 hζ h_step_33581 h_step_34390 hj0.le hξ 0 ha)
  rw [h_step_44372, hsep] at h_step_18966
  exact lt_irrefl _ h_step_18966

end h_step_15004

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem of_ring_hom_alg_hom_lem_15 (f : Frame W p L) (hp : 1000 ≤ p) (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L)
    (a : F →+* L) (hsa : (s : L →+* L).comp a = a) (hw : aux_sym_7900 w (6 * p : L) = 0)
    (h_step_26083 : 0 ≤ aux_sym_7900 w (a (aux_sym_4971 W)))
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) :
    matrixZmodDef_25 (f.S s a ^ 6) := by
  have h_step_6784 : 7 ≤ p := by omega
  set M := f.S s a with h_step_20107
  set aux_sym_3518 := a (aux_sym_4971 W) with h_step_316
  have h_step_34390 : f.ι aux_sym_3518 = aux_sym_10519 (f.τ a) := f.invariant a
  have h_step_44372 : ∀ k b, (s : L →+* L) (f.ξ a k b) = f.ξ a k (M *ᵥ b) := fun k b => by
    have h := f.aux_sym_10310 s a k b
    rw [hsa] at h
    exact h
  have hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0 := fun b hb h0 => by
    apply hb
    have := congrArg (M.adjugate *ᵥ ·) h0
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
    exact (smul_eq_zero.1 this).resolve_left (det_ne_zero_of_ring_hom_alg_hom_lem f s a)
  have h_step_16824 : w.valuation L aux_sym_3518 ≤ 1 := by
    unfold aux_sym_7900 at h_step_26083
    by_cases h0 : w.valuation L aux_sym_3518 = 0
    · rw [h0]
      exact zero_le_one
    · rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero] at h_step_26083
      exact h_step_26083
  have h_step_50883 : ∀ g U : SL(2, ℤ), U ^ 6 = 1 ∨ U ^ 6 = -1 →
      M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) → matrixZmodDef_25 (M ^ 6) := by
    intro g U h_step_55757 hMU
    have aux_sym_5060 : ∀ X : SL(2, ℤ), (X.1.map ((↑) : ℤ → ZMod p)) ^ 6 = (X ^ 6).1.map (↑) := fun X => by
      rw [Matrix.SpecialLinearGroup.coe_pow]
      exact (map_pow (Int.castRingHom (ZMod p)).mapMatrix X.1 6).symm
    rw [hMU, aux_sym_5060, conj_pow]
    rcases h_step_55757 with h | h
    · exact ⟨1, by rw [h]; simp⟩
    · have e : (-1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = -1 := by
        rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
        exact (map_neg (Int.castRingHom (ZMod p)).mapMatrix 1).trans (by rw [map_one])
      exact ⟨-1, by rw [h, mul_neg, mul_one, neg_mul, mul_inv_cancel, e]; simp⟩
  by_cases h0 : w.valuation L aux_sym_3518 < 1
  · obtain ⟨g, U, hU, hMU⟩ := zmod_eq_of_matrix_ring_hom_lem h_step_6784 f.root hw h_step_34390 (f.fld_2317 a)
      (c := 0) (Or.inl rfl) (by simpa using h0) hs h_step_44372 hM
    exact h_step_50883 g U (aux_eq_lem_16166 hU) hMU
  by_cases h1 : w.valuation L (aux_sym_3518 - 1728) < 1
  · obtain ⟨g, U, hU, hMU⟩ := zmod_eq_of_matrix_ring_hom_lem h_step_6784 f.root hw h_step_34390 (f.fld_2317 a)
      (c := 1728) (Or.inr rfl) (by simpa using h1) hs h_step_44372 hM
    exact h_step_50883 g U (aux_eq_lem_16166 hU) hMU
  have hj0 : w.valuation L aux_sym_3518 = 1 := le_antisymm h_step_16824 (not_lt.1 h0)
  have h1728 : w.valuation L (1728 : L) ≤ 1 := by
    have hn : ∀ n : ℕ, w.valuation L (n : L) ≤ 1 := fun n => by
      simpa using w.valuation_le_one (K := L) (n : 𝓞 L)
    exact_mod_cast hn 1728
  have hj1 : w.valuation L (aux_sym_3518 - 1728) = 1 :=
    le_antisymm ((Valuation.map_sub _ _ _).trans (max_le h_step_16824 h1728)) (not_lt.1 h1)
  have aux_sym_6094 := eq_of_matrix_ring_hom_lem_36 f.root hw h_step_34390 hj0 hj1 (f.fld_2317 a) hs h_step_44372 hM
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := aux_lem_8941 p {1, -1} M 1 h_step_6784 hμ fun b => by
    rcases aux_sym_6094 b with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
  rw [Matrix.mul_one] at hMU
  rcases Finset.mem_insert.1 hU with hU | hU
  · exact ⟨1, by rw [hMU, hU]; simp⟩
  · rw [Finset.mem_singleton.1 hU] at hMU
    exact ⟨1, by rw [hMU]; norm_num⟩

end AuxNs3019.AuxNs273
