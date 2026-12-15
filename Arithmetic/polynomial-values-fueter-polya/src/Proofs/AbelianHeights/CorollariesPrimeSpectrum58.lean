module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPred18
public import Proofs.AbelianHeights.CorollariesAbelianHeightsPrimePart2
public import Proofs.AbelianHeights.CorollariesAbelianHeights154

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal

noncomputable def primeSpectrumDef_58 {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) : Valuation ιM.fieldRange ℝ≥0 :=
  ((w'.valuation M).map (WithZeroMulInt.toNNReal (e := 2) two_ne_zero)
    (WithZeroMulInt.toNNReal_strictMono one_lt_two).monotone).comap
    (ιM.rangeRestrictFieldEquiv.symm : ιM.fieldRange →+* M)

private lemma abelian_heights_eq_lem_1970 {M : Type} [Field M] (ιM : M →+* ℂ) (x : M) :
    ιM.rangeRestrictFieldEquiv.symm ⟨ιM x, ιM.mem_fieldRange_self x⟩ = x :=
  (RingEquiv.symm_apply_eq _).2 rfl

private lemma abelian_heights_eq_of_prime_spectrum_lem_54 {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (x : M) :
    primeSpectrumDef_58 ιM w' ⟨ιM x, ιM.mem_fieldRange_self x⟩ =
      WithZeroMulInt.toNNReal (e := 2) two_ne_zero (w'.valuation M x) := by
  change WithZeroMulInt.toNNReal (e := 2) two_ne_zero
    (w'.valuation M (ιM.rangeRestrictFieldEquiv.symm ⟨ιM x, ιM.mem_fieldRange_self x⟩)) = _
  rw [abelian_heights_eq_lem_1970]

private lemma zmod_eq_of_prime_lem_34 (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (zmodDef_408 p) p := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ l : ℕ, zmodDef_408 p ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [zmodDef_408, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [deriv_coeff_nat_deg_le_lem_6, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [deriv_coeff_nat_deg_le_lem_6, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

theorem val_iff_of_prime_spectrum_lem_26 {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (x : M) :
    primeSpectrumDef_58 ιM w' ⟨ιM x, ιM.mem_fieldRange_self x⟩ ≤ 1 ↔ w'.valuation M x ≤ 1 := by
  rw [abelian_heights_eq_of_prime_spectrum_lem_54]
  exact WithZeroMulInt.toNNReal_le_one_iff one_lt_two

theorem abelian_heights_prop_of_prime_spectrum_lem_8 {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) :
    IsPrimeSpectrumPropPred2 ιM w' ιM.fieldRange ιM.mem_fieldRange_self (primeSpectrumDef_58 ιM w') := by
  intro x hx
  rw [abelian_heights_eq_of_prime_spectrum_lem_54]
  apply NNReal.coe_injective
  rw [abelian_heights_prop_of_prime_spectrum_lem_14 w' x hx, NNReal.coe_zpow, NNReal.coe_ofNat]

theorem abelian_heights_le_of_prime_spectrum_prime_lem {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = zmodDef_408 p) :
    (∃ ζ : M, IsPrimitiveRoot ζ p) ∧ ∃ A : Subring ℂ, (matrixZmodPrimeDef p : Set ℂ) ⊆ A ∧
      (∀ x : M, w'.valuation M x ≤ 1 → ιM x ∈ A) ∧
      ∀ z ∈ A, ∃ h : z ∈ ιM.fieldRange, primeSpectrumDef_58 ιM w' ⟨z, h⟩ ≤ 1 := by
  obtain ⟨h_mem_hyp_3510, h_step_hyp_55724⟩ := hζ
  have deriv_coeff_nat_deg_le_lem_6 : h_mem_hyp_3510 ^ p = 1 :=
    ιM.injective (by rw [map_pow, h_step_hyp_55724, (zmod_eq_of_prime_lem_34 p).pow_eq_one, map_one])
  refine ⟨⟨h_mem_hyp_3510, IsPrimitiveRoot.of_map_of_injective (f := ιM)
    (by rw [h_step_hyp_55724]; exact zmod_eq_of_prime_lem_34 p) ιM.injective⟩,
    (primeSpectrumDef_58 ιM w').integer.map ιM.fieldRange.subtype, ?_, ?_, ?_⟩
  · have h_step_hyp_42392 : w'.valuation M h_mem_hyp_3510 ≤ 1 :=
      (pow_le_one_iff (Fact.out : p.Prime).ne_zero).1 (by rw [← map_pow, deriv_coeff_nat_deg_le_lem_6, map_one])
    have hmem : zmodDef_408 p ∈ (primeSpectrumDef_58 ιM w').integer.map ιM.fieldRange.subtype :=
      Subring.mem_map.2 ⟨⟨ιM h_mem_hyp_3510, ιM.mem_fieldRange_self h_mem_hyp_3510⟩,
        (val_iff_of_prime_spectrum_lem_26 ιM w' h_mem_hyp_3510).2 h_step_hyp_42392, h_step_hyp_55724⟩
    exact Subring.closure_le.2 (Set.singleton_subset_iff.2 hmem)
  · intro x hx
    exact Subring.mem_map.2 ⟨⟨ιM x, ιM.mem_fieldRange_self x⟩, (val_iff_of_prime_spectrum_lem_26 ιM w' x).2 hx, rfl⟩
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := Subring.mem_map.1 hz
    exact ⟨k.2, hk⟩

theorem ideal_prop_of_prime_spectrum_ideal_norm_lem {K L M : Type} [Field K] [NumberField K] [Field L]
    [Algebra K L] [Field M] [Algebra L M] {p l : ℕ} (hp : p.Prime) (hl : l.Prime)
    (h_mem_hyp_1610 : 5 ≤ l) (combinatorics_graph_ne_zero_lem_98 : l ≠ p) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal := by
  intro h
  have hL : ((6 * p : ℕ) : 𝓞 L) ∈ w.asIdeal := by
    rw [← hw', Ideal.mem_comap, map_natCast]
    exact h
  have hK : ((6 * p : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hw, Ideal.mem_comap, map_natCast]
    exact hL
  have hlq : ((l : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hq]
    exact Ideal.absNorm_mem q.asIdeal
  have hcop : Nat.Coprime l (6 * p) := by
    rw [Nat.Prime.coprime_iff_not_dvd hl]
    intro hd
    rcases (Nat.Prime.dvd_mul hl).1 hd with core_arithmetic_eq_lem_23628 | hpd
    · have := Nat.le_of_dvd (by norm_num) core_arithmetic_eq_lem_23628
      interval_cases l
      · norm_num at core_arithmetic_eq_lem_23628
      · norm_num at hl
    · exact combinatorics_graph_ne_zero_lem_98 ((Nat.prime_dvd_prime_iff_eq hl hp).1 hpd)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have h1 : (1 : 𝓞 K) = (a : 𝓞 K) * ((l : ℕ) : 𝓞 K) + (b : 𝓞 K) * ((6 * p : ℕ) : 𝓞 K) := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at this ⊢
    exact this.symm
  exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ q.asIdeal.add_mem
    (q.asIdeal.mul_mem_left _ hlq) (q.asIdeal.mul_mem_left _ hK)))

theorem matrix_card_mem_of_prime_lem {p : ℕ} [Fact p.Prime] (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (h_step_hyp_40824 : CoreArithmeticNs3616 X₀ τ₁ τ₂) (K₀ : ℕ)
    (h_step_hyp_39496 : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → CombinatoricsGraphNs160 ψ ((k : ℤ) • X₀)) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), s.card = K₀ ∧
      ∀ X ∈ s, CombinatoricsGraphNs160 ψ X ∧ CoreArithmeticNs3616 X τ₁ τ₂ ∧ -X ∉ s := by
  have h_ne_zero_hyp_1866 : X₀ ≠ 0 := by
    rintro rfl
    simp [CoreArithmeticNs3616] at h_step_hyp_40824
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) • X₀ := by
    intro k k' h
    have h' : ((k : ℤ) - k') • X₀ = 0 := by
      simp only at h
      rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h' with h'' | h''
    · exact_mod_cast sub_eq_zero.1 h''
    · exact absurd h'' h_ne_zero_hyp_1866
  refine ⟨(Finset.Icc 1 K₀).image fun k : ℕ => (k : ℤ) • X₀, ?_, fun X hX => ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]
    omega
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
  rw [Finset.mem_Icc] at hk
  refine ⟨h_step_hyp_39496 k hk.1 hk.2, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin]
    have : (0 : ℤ) < k := by exact_mod_cast hk.1
    exact mul_pos (pow_pos this 2) h_step_hyp_40824.1
  · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    linear_combination (k : ℂ) * h_step_hyp_40824.2
  · rw [Finset.mem_image]
    rintro ⟨k', hk', h⟩
    rw [Finset.mem_Icc] at hk'
    have h' : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, h, neg_add_cancel]
    rcases smul_eq_zero.1 h' with h'' | h''
    · omega
    · exact h_ne_zero_hyp_1866 h''

end Corollaries
