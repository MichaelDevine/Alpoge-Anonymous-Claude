module
public import Proofs.MatrixLinear.ConvexMeasureNs62MatrixLinearEqPart2
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsNe
public import Proofs.AbelianHeights.ConvexMeasureNs62DetNeZero
public import Proofs.AbelianHeights.ConvexMeasureNs62Le240
public import Proofs.CombinatoricsGraph.ConvexMeasureNs62NormNeZero
public import Proofs.AbelianHeights.ConvexMeasureNs62LtPrimeSpectrum
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart2
public import Proofs.ArtinGalois.ConvexMeasureNs62ArtinGaloisEqPart3

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem prime_spectrum_val_abs_le_lem (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : 0 ≤ valPrimeSpectrumDef_6 w (n : L) := by
  unfold valPrimeSpectrumDef_6
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap,
    Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (w.intValuation (n : 𝓞 L)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using w.intValuation_le_one _)

private theorem abelian_heights_iff_of_prime_spectrum_lem (w : HeightOneSpectrum (𝓞 L)) {x y : ℕ} (hx : x ≠ 0)
    (hy : y ≠ 0) : valPrimeSpectrumDef_6 w ((x * y : ℕ) : L) = 0 ↔ valPrimeSpectrumDef_6 w (x : L) = 0 ∧ valPrimeSpectrumDef_6 w (y : L) = 0 := by
  have hx' : (x : L) ≠ 0 := Nat.cast_ne_zero.2 hx
  have hy' : (y : L) ≠ 0 := Nat.cast_ne_zero.2 hy
  have hmul : valPrimeSpectrumDef_6 w ((x * y : ℕ) : L) = valPrimeSpectrumDef_6 w (x : L) + valPrimeSpectrumDef_6 w (y : L) := by
    unfold valPrimeSpectrumDef_6
    rw [Nat.cast_mul, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx')
      ((Valuation.ne_zero_iff _).2 hy'), neg_add]
  have := prime_spectrum_val_abs_le_lem w x
  have := prime_spectrum_val_abs_le_lem w y
  omega

omit [Fact p.Prime] in
private theorem abelian_heights_eq_zero_of_prime_spectrum_lem_6 (w : HeightOneSpectrum (𝓞 L)) {m : ℕ} (hp : p ≠ 0) (hm : m ≠ 0)
    (h : valPrimeSpectrumDef_6 w ((6 * p * m : ℕ) : L) = 0) :
    valPrimeSpectrumDef_6 w (6 * p : L) = 0 ∧ valPrimeSpectrumDef_6 w (p : L) = 0 ∧ valPrimeSpectrumDef_6 w (m : L) = 0 := by
  obtain ⟨h₁, h₂⟩ := (abelian_heights_iff_of_prime_spectrum_lem w (by positivity) hm).1 h
  have h₃ := ((abelian_heights_iff_of_prime_spectrum_lem w (by norm_num) hp).1 h₁).2
  refine ⟨?_, h₃, h₂⟩
  simpa using h₁

private theorem prime_coprime_eq_lem_2 {x : ℕ} (h₀ : 0 < x) (hx : x < p) : Nat.Coprime p x :=
  (Nat.Prime.coprime_iff_not_dvd Fact.out).2 (Nat.not_dvd_of_pos_of_lt h₀ hx)

private theorem matrix_det_zmod_ne_zero_lem_6 (τ : ℍ) : CoreArithmeticNs3616 1 τ τ :=
  ⟨by simp, by simp⟩

private theorem abelian_heights_prop_of_prime_spectrum_matrix_lem (f : Frame W p L) (h_step_hyp_52370 : IntermediateField.adjoin ℚ {jInv W} = ⊤)
    (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h_step_hyp_40824 : CoreArithmeticNs3616 X₀ (f.τ a) (f.τ b))
    (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L) (h_step_hyp_25382 : valPrimeSpectrumDef_6 w (6 * p : L) = 0)
    (h_step_hyp_29518 : 0 ≤ valPrimeSpectrumDef_6 w (a (jInv W))) (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1)
    (hsab : (s : L →+* L).comp a = b) {k : ZMod p} (hS : f.S s a = k • X₀.map ((↑) : ℤ → ZMod p))
    {u v : ℤ} (hu : u ≠ 0) (core_arithmetic_eq_lem_15176 : (v : ZMod p) ≠ 0) (h_step_hyp_11634 : (v : ZMod p) * k = u)
    (hw : valPrimeSpectrumDef_6 w ((6 * p * (u.natAbs ^ 2 * X₀.det.natAbs) * v.natAbs ^ 2 : ℕ) : L) = 0)
    (hsize : 24 * (u.natAbs ^ 2 * X₀.det.natAbs + v.natAbs ^ 2) < p ^ 2)
    (hcop : Nat.Coprime p (u.natAbs ^ 2 * X₀.det.natAbs * v.natAbs ^ 2)) : a = b := by
  have hv₀ : v ≠ 0 := by
    rintro rfl
    exact core_arithmetic_eq_lem_15176 (by simp)
  obtain ⟨Λ₁, s₁, hs₁, hc₁, hm₁, hW₁⟩ := det_card_iff_of_matrix_prime_lem h_step_hyp_40824 hu p
  obtain ⟨Λ₂, s₂, hs₂, hc₂, hm₂, hW₂⟩ := det_card_iff_of_matrix_prime_lem (matrix_det_zmod_ne_zero_lem_6 (f.τ a)) hv₀ p
  have hμ₁ : detMatrixDef_4 1 (f.τ a) = 1 := by simp [detMatrixDef_4]
  have mvpoly_poly_coeff_eq_lem_106 : (1 : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod p) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [det_one, Int.natAbs_one, mul_one] at hc₂
  simp only [hμ₁, mul_one] at hm₂
  simp only [mvpoly_poly_coeff_eq_lem_106, one_mulVec] at hW₂
  have h_eq_hyp_9568 : ∀ v' : Fin 2 → ZMod p, f.S s a *ᵥ ((v : ZMod p) • v') =
      (u : ZMod p) • (X₀.map ((↑) : ℤ → ZMod p) *ᵥ v') := by
    intro v'
    rw [hS, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, h_step_hyp_11634]
  have hΛ : Λ₁.lattice = Λ₂.lattice := by
    refine abelian_heights_prop_of_prime_spectrum_prime_lem_12 f.ι w (f.τ a) (a (jInv W)) (f.invariant a) h_step_hyp_29518 hs₁ hs₂
      (by rw [hc₁, hc₂]; exact hw) (by linarith) (by rw [hc₁, hc₂]; exact hcop)
      ![fun k' v' => f.ξ b k' ((u : ZMod p) • (X₀.map ((↑) : ℤ → ZMod p) *ᵥ v')),
        fun k' v' => f.ξ a k' ((v : ZMod p) • v')] ?_ ?_ ?_
    · intro k' v'
      simp only [Matrix.cons_val_zero]
      rw [f.prop_fld_1828, hW₁]
    · intro k' v'
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [f.prop_fld_1828, hW₂]
    · intro k' v' hv'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h := val_lt_of_prime_spectrum_lem_16 f w h_step_hyp_25382 s a h_step_hyp_29518 hs k' (smul_ne_zero core_arithmetic_eq_lem_15176 hv')
      rwa [hsab, h_eq_hyp_9568] at h
  have hμ := matrix_linear_ne_zero_lem_400 h_step_hyp_40824
  have hu' : (u : ℂ) ≠ 0 := Int.cast_ne_zero.2 hu
  have hv' : (v : ℂ) ≠ 0 := Int.cast_ne_zero.2 hv₀
  refine artin_galois_eq_lem_1056 f h_step_hyp_52370 a b
    (div_ne_zero (mul_ne_zero hu' hμ) hv' : (u : ℂ) * detMatrixDef_4 X₀ (f.τ a) / v ≠ 0) fun z => ?_
  constructor
  · intro hz
    have h₁ : z / (u * detMatrixDef_4 X₀ (f.τ a)) ∈ Λ₁.lattice := by
      refine (hm₁ _).2 ?_
      convert hz using 1
      field_simp
    rw [hΛ] at h₁
    refine ⟨v * (z / (u * detMatrixDef_4 X₀ (f.τ a))), (hm₂ _).1 h₁, ?_⟩
    field_simp
  · rintro ⟨ω, hω, rfl⟩
    have h₁ : ω / v ∈ Λ₂.lattice := by
      refine (hm₂ _).2 ?_
      convert hω using 1
      field_simp
    rw [← hΛ] at h₁
    convert (hm₁ _).1 h₁ using 1
    field_simp

theorem prime_spectrum_val_eq_zero_of_matrix_det_lem (f : Frame W p L) (h_step_hyp_52370 : IntermediateField.adjoin ℚ {jInv W} = ⊤)
    (hp : 1000 ≤ p)
    (a b : F →+* L) (hab : a ≠ b) {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h_step_hyp_40824 : CoreArithmeticNs3616 X₀ (f.τ a) (f.τ b))
    (hn : 1000 * X₀.det < p) :
    ∃ M : ℕ, 0 < M ∧ M ≤ p ^ 2 ∧ ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L),
      valPrimeSpectrumDef_6 w (6 * p * M : L) = 0 → 0 ≤ valPrimeSpectrumDef_6 w (a (jInv W)) →
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) → (s : L →+* L).comp a = b →
          ¬ IsZmodMatrixZmodExistsPred ((X₀.map ((↑) : ℤ → ZMod p)).adjugate * f.S s a) := by
  have hp₀ : p ≠ 0 := by omega
  have hn₀ : 0 < X₀.det := h_step_hyp_40824.1
  set Y := X₀.map ((↑) : ℤ → ZMod p) with hY
  have h_det_hyp_30 : Y.det = (X₀.det : ZMod p) := by
    rw [hY, show X₀.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X₀ from rfl,
      ← RingHom.map_det]
    rfl
  have hnp : (X₀.det : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have := Int.le_of_dvd hn₀ h
    linarith
  have key : ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), valPrimeSpectrumDef_6 w (p : L) = 0 →
      (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) → IsZmodMatrixZmodExistsPred (Y.adjugate * f.S s a) →
      ∃ k : ZMod p, f.S s a = k • Y ∧ k ^ 2 * (X₀.det : ZMod p) = 1 := by
    rintro w s hwp hs ⟨c, hc⟩
    have diff_det_eq_of_matrix_lem_6 := det_eq_of_prime_spectrum_val_lem f w hwp s a hs
    have h₁ : (X₀.det : ZMod p) • f.S s a = c • Y := by
      have h := congrArg (Y * ·) hc
      simp only [← Matrix.mul_assoc, Matrix.mul_adjugate, h_det_hyp_30, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one] at h
      exact h
    have h_mem_hyp_4330 : f.S s a = (c * (X₀.det : ZMod p)⁻¹) • Y := by
      rw [mul_comm, ← smul_smul, ← h₁, smul_smul, inv_mul_cancel₀ hnp, one_smul]
    refine ⟨_, h_mem_hyp_4330, ?_⟩
    rw [h_mem_hyp_4330, Matrix.det_smul, Fintype.card_fin, h_det_hyp_30] at diff_det_eq_of_matrix_lem_6
    exact diff_det_eq_of_matrix_lem_6
  set N := X₀.det.natAbs with hN
  have h_step_hyp_62912 : (N : ℤ) = X₀.det := Int.natAbs_of_nonneg hn₀.le
  have hN₀ : 0 < N := Int.natAbs_pos.2 hn₀.ne'
  have h_lt_hyp_628 : 1000 * N < p := by
    have : ((1000 * N : ℕ) : ℤ) < p := by push_cast; rw [h_step_hyp_62912]; exact hn
    exact_mod_cast this
  by_cases hk₀ : ∃ k₀ : ZMod p, k₀ ^ 2 * (X₀.det : ZMod p) = 1
  · obtain ⟨k₀, hk₀⟩ := hk₀
    obtain ⟨u, v, abs_sum_le_lem_246, hu2, matrix_linear_eq_lem_4296, h_step_hyp_11634⟩ := norm_ne_zero_lem_70 k₀
    have hvp : (v : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro h
      have h₁ := Int.le_of_dvd abs_sum_le_lem_246 h
      have hp' : (1000 : ℤ) ≤ p := by exact_mod_cast hp
      nlinarith
    have h_ne_zero_hyp_214 : k₀ ≠ 0 := by
      rintro rfl
      simp at hk₀
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero] at h_step_hyp_11634
      exact mul_ne_zero hvp h_ne_zero_hyp_214 h_step_hyp_11634
    set U := u.natAbs with hU
    set V := v.natAbs with hV
    have hU₀ : 0 < U := Int.natAbs_pos.2 hu0
    have h_step_hyp_53970 : 0 < V := Int.natAbs_pos.2 abs_sum_le_lem_246.ne'
    have polynomial_rings_le_lem_644 : U ^ 2 ≤ p := by
      have : ((U ^ 2 : ℕ) : ℤ) ≤ p := by push_cast; rw [hU, Int.natAbs_sq]; exact hu2
      exact_mod_cast this
    have hV2 : V ^ 2 ≤ p := by
      have : ((V ^ 2 : ℕ) : ℤ) ≤ p := by push_cast; rw [hV, Int.natAbs_sq]; exact matrix_linear_eq_lem_4296
      exact_mod_cast this
    have hUV : U * V ≤ p := by
      by_contra h
      have h' := not_le.1 h
      nlinarith
    refine ⟨N * (U * V), by positivity, by nlinarith, ?_⟩
    intro w s hw h_step_hyp_29518 hs hsab mvpoly_poly_supp_mem_lem_114
    have hw' : valPrimeSpectrumDef_6 w ((6 * p * (N * (U * V)) : ℕ) : L) = 0 := by exact_mod_cast hw
    obtain ⟨h_step_hyp_25382, hwp, h_mem_hyp_3364⟩ := abelian_heights_eq_zero_of_prime_spectrum_lem_6 w hp₀ (by positivity) hw'
    have h_eq_hyp_8008 := ((abelian_heights_iff_of_prime_spectrum_lem w hN₀.ne' (by positivity)).1 h_mem_hyp_3364).2
    obtain ⟨k, h_mem_hyp_4330, core_arithmetic_eq_lem_1694⟩ := key w s hwp hs mvpoly_poly_supp_mem_lem_114
    have h_le_hyp_916 : k ^ 2 = k₀ ^ 2 := mul_right_cancel₀ hnp (core_arithmetic_eq_lem_1694.trans hk₀.symm)
    have core : ∀ u' : ℤ, u'.natAbs = U → (v : ZMod p) * k = u' → False := by
      intro u' hu' h_step_hyp_19006
      refine hab (abelian_heights_prop_of_prime_spectrum_matrix_lem f h_step_hyp_52370 a b h_step_hyp_40824 w s h_step_hyp_25382 h_step_hyp_29518 hs hsab h_mem_hyp_4330
        (u := u') (Int.natAbs_pos.1 (hu' ▸ hU₀)) hvp h_step_hyp_19006 ?_ ?_ ?_)
      · rw [hu', ← hN, ← hV, show 6 * p * (U ^ 2 * N) * V ^ 2 = 6 * p * (N * (U * V)) * (U * V) by ring]
        exact (abelian_heights_iff_of_prime_spectrum_lem w (by positivity) (by positivity)).2 ⟨hw', h_eq_hyp_8008⟩
      · rw [hu', ← hN, ← hV]
        have h₁ : U ^ 2 * N ≤ p * N := Nat.mul_le_mul_right _ polynomial_rings_le_lem_644
        nlinarith
      · rw [hu', ← hN, ← hV]
        have hUp : U < p := by nlinarith
        have h_step_hyp_34172 : V < p := by nlinarith
        exact ((Nat.Coprime.pow_right 2 (prime_coprime_eq_lem_2 hU₀ hUp)).mul_right
          (prime_coprime_eq_lem_2 hN₀ (by omega))).mul_right
          (Nat.Coprime.pow_right 2 (prime_coprime_eq_lem_2 h_step_hyp_53970 h_step_hyp_34172))
    rcases (Commute.all k k₀).sq_eq_sq_iff_eq_or_eq_neg.1 h_le_hyp_916 with rfl | rfl
    · exact core u rfl h_step_hyp_11634
    · exact core (-u) (Int.natAbs_neg u) (by rw [mul_neg, h_step_hyp_11634, Int.cast_neg])
  · refine ⟨N, hN₀, by nlinarith, ?_⟩
    intro w s hw h_step_hyp_29518 hs hsab mvpoly_poly_supp_mem_lem_114
    have hw' : valPrimeSpectrumDef_6 w ((6 * p * N : ℕ) : L) = 0 := by exact_mod_cast hw
    obtain ⟨-, hwp, -⟩ := abelian_heights_eq_zero_of_prime_spectrum_lem_6 w hp₀ hN₀.ne' hw'
    obtain ⟨k, -, core_arithmetic_eq_lem_1694⟩ := key w s hwp hs mvpoly_poly_supp_mem_lem_114
    exact hk₀ ⟨k, core_arithmetic_eq_lem_1694⟩

end Corollaries.ConvexMeasureNs62
