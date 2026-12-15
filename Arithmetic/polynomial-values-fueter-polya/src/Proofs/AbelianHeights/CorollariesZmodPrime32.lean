module
public import Proofs.PolynomialRings.CorollariesHelpersPolynomialRingsIff
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
public import Proofs.ArtinGalois.CorollariesAbelianHeightsEq
public import Proofs.ArtinGalois.CorollariesArtinGalois1508
public import Proofs.AbelianHeights.CorollariesCoreArithmetic2562Part3
public import Proofs.AbelianHeights.CorollariesHelpersZmodPrime6Part3
public import Proofs.AbelianHeights.CorollariesDetEqMatrix

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma zmod_prop_of_prime_lem_32 (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [deriv_coeff_nat_deg_le_lem_6, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [deriv_coeff_nat_deg_le_lem_6, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma abelian_heights_eq_of_prime_lem_16 {L : Type} [Field L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) : ∃ κ : matrixZmodPrimeDef p →+* L, ∀ z, ι (κ z) = z := by
  have hι : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
  obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one (zmod_prop_of_prime_lem_32 p).pow_eq_one
  have hle : matrixZmodPrimeDef p ≤ ι.range := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    exact ⟨ζ ^ i, by rw [map_pow, hi, hz]⟩
  let e : L ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b h => ι.injective (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  refine ⟨e.symm.toRingHom.comp (Subring.inclusion hle), fun z => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion hle z))

private lemma abelian_heights_eq_zero_lem_78 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
  have h_step_hyp_2520 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hω
    exact zero_ne_one hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 h_step_hyp_2520)
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one, ← hc, ← WithTop.coe_nsmul] at h
  have h' : (p : ℝ) * c = 0 := by
    rw [← nsmul_eq_mul]
    exact_mod_cast h
  rw [← hc, (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma polynomial_rings_eq_lem_5690 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ)) {p : ℕ}
    (hν : ν (p : Ω) = 0) {η : Ω} (hη : η ^ p = 1) (h : 0 < ν (η - 1)) : η = 1 := by
  by_contra coeff_ne_zero_of_val_lem
  have hsum : ∑ i ∈ Finset.range p, η ^ i = 0 := by
    have := geom_sum_mul η p
    rw [hη, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 coeff_ne_zero_of_val_lem)
  have h_lt_hyp_1032 : (0 : WithTop ℝ) ≤ ν η := by
    have := AddValuation.map_add ν (η - 1) 1
    rw [sub_add_cancel, AddValuation.map_one] at this
    exact le_trans (le_min h.le le_rfl) this
  have h_abs_hyp_36 : ∀ i ∈ Finset.range p, ν (η - 1) ≤ ν (η ^ i - 1) := by
    intro i _
    rw [← geom_sum_mul η i, AddValuation.map_mul]
    have : (0 : WithTop ℝ) ≤ ν (∑ j ∈ Finset.range i, η ^ j) :=
      AddValuation.map_le_sum ν fun j _ => by
        rw [AddValuation.map_pow]
        exact nsmul_nonneg h_lt_hyp_1032 j
    exact le_add_of_nonneg_left this
  have h_le_hyp_7034 : ∑ i ∈ Finset.range p, (η ^ i - 1) = -(p : Ω) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      zero_sub]
  have hle := AddValuation.map_le_sum ν h_abs_hyp_36
  rw [h_le_hyp_7034, AddValuation.map_neg, hν] at hle
  exact absurd (lt_of_lt_of_le h hle) (lt_irrefl _)

private lemma abelian_heights_eq_of_prime_zmod_lem_6 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    (σ' : Ω ≃+* Ω) (hσ : ∀ z, 0 ≤ ν z → 0 < ν (σ' z - z)) {p : ℕ} [Fact p.Prime]
    (hν : ν (p : Ω) = 0) {ω : Ω} (hω : IsPrimitiveRoot ω p) {x₁ x₂ : Ω} {n₁ n₂ : ℕ} {l : ℝ}
    (hx₁ : ν x₁ = ((l * n₁ : ℝ) : WithTop ℝ)) (hx₂ : ν x₂ = ((l * n₂ : ℝ) : WithTop ℝ))
    {c₁ c₂ : ZMod p} (h₁ : σ' x₁ = ω ^ c₁.val * x₁) (h₂ : σ' x₂ = ω ^ c₂.val * x₂) :
    c₁ * n₂ = c₂ * n₁ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_eq_hyp_5516 : x₂ ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hx₂
    exact WithTop.top_ne_coe hx₂
  have h_step_hyp_2520 : ω ≠ 0 := hω.ne_zero hp.ne'
  set y := x₁ ^ n₂ * (x₂ ^ n₁)⁻¹ with h_step_hyp_61354
  have hy : ν y = 0 := by
    have h_ne_zero_hyp_1036 : x₁ ≠ 0 := by
      intro h
      rw [h, AddValuation.map_zero] at hx₁
      exact WithTop.top_ne_coe hx₁
    have hy0 : y ≠ 0 := mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1036) (inv_ne_zero (pow_ne_zero _ h_eq_hyp_5516))
    have hmul : ν y + ν (x₂ ^ n₁) = ν (x₁ ^ n₂) := by
      rw [← AddValuation.map_mul, h_step_hyp_61354, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h_eq_hyp_5516),
        mul_one]
    rw [AddValuation.map_pow, AddValuation.map_pow, hx₁, hx₂, ← WithTop.coe_nsmul,
      ← WithTop.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hmul
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hy0)
    rw [← hd, ← WithTop.coe_add, WithTop.coe_eq_coe] at hmul
    rw [← hd, WithTop.coe_eq_zero]
    linear_combination hmul
  set η := ω ^ (c₁.val * n₂) * (ω ^ (c₂.val * n₁))⁻¹ with h_step_hyp_5492
  have h_step_hyp_11542 : σ' y - y = (η - 1) * y := by
    rw [h_step_hyp_61354, h_step_hyp_5492, map_mul, map_inv₀, map_pow, map_pow, h₁, h₂]
    field_simp
    ring
  have hpos := hσ y (le_of_eq hy.symm)
  rw [h_step_hyp_11542, AddValuation.map_mul, hy, add_zero] at hpos
  have h_step_hyp_50880 : η ^ p = 1 := by
    rw [h_step_hyp_5492, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm _ p, mul_comm _ p, pow_mul ω p,
      pow_mul ω p, hω.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
  have h_le_hyp_6070 := polynomial_rings_eq_lem_5690 ν hν h_step_hyp_50880 hpos
  rw [h_step_hyp_5492, mul_inv_eq_one₀ (pow_ne_zero _ h_step_hyp_2520)] at h_le_hyp_6070
  have hdvd : p ∣ c₁.val * n₂ + (p - 1) * (c₂.val * n₁) := by
    have hb : c₂.val * n₁ + (p - 1) * (c₂.val * n₁) = p * (c₂.val * n₁) := by
      calc c₂.val * n₁ + (p - 1) * (c₂.val * n₁) = (1 + (p - 1)) * (c₂.val * n₁) := by ring
        _ = p * (c₂.val * n₁) := by rw [Nat.add_sub_cancel' hp]
    rw [← hω.pow_eq_one_iff_dvd, pow_add, h_le_hyp_6070, ← pow_add, hb, pow_mul, hω.pow_eq_one, one_pow]
  have h0 := (ZMod.natCast_eq_zero_iff _ p).2 hdvd
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp, ZMod.natCast_self,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_one] at h0
  linear_combination h0

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma abelian_heights_eq_zero_of_prime_spectrum_lem_2 {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) {p : ℕ} (hp : p ≠ 0) (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0) {Ω : Type}
    [Field Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((valPrimeSpectrumDef_6 w y : ℝ) : WithTop ℝ)) :
    ν (p : Ω) = 0 := by
  have core_arithmetic_eq_lem_23628 : v.valuation F (6 * p : F) = 1 := by
    have coeff_ne_zero_of_val_lem : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold valPrimeSpectrumDef_6 at h_le_hyp_9886
    rw [← WithZero.exp_log coeff_ne_zero_of_val_lem, neg_eq_zero.1 h_le_hyp_9886, WithZero.exp_zero]
  have hn : ∀ n : ℕ, v.valuation F (n : F) ≤ 1 := fun n => by
    exact_mod_cast v.valuation_le_one (K := F) (n : 𝓞 F)
  have h_ne_zero_hyp_922 : v.valuation F (6 : F) ≤ 1 := by simpa using hn 6
  have h_step_hyp_45388 : v.valuation F (p : F) = 1 := by
    refine le_antisymm (hn p) (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt h_ne_zero_hyp_922
    rw [← map_mul, show (p : F) * 6 = 6 * p by ring, core_arithmetic_eq_lem_23628] at this
    exact lt_irrefl _ this
  have h_step_hyp_62778 : valPrimeSpectrumDef_6 v (p : F) = 0 := by
    unfold valPrimeSpectrumDef_6
    rw [h_step_hyp_45388, WithZero.log_one, neg_zero]
  have h_step_hyp_37850 : valPrimeSpectrumDef_6 w (p : L) = 0 := by
    have := abelian_heights_eq_of_prime_spectrum_lem_44 hwv (p : F)
    rwa [map_natCast, h_step_hyp_62778, mul_zero] at this
  have := hν (p : L) (Nat.cast_ne_zero.2 hp)
  rwa [map_natCast, h_step_hyp_37850, Int.cast_zero, WithTop.coe_zero] at this

theorem abelian_heights_prop_of_prime_lem_28
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (h_eq_hyp_5290 : IsPrimeZmodNeZeroPred2) (val_fld_4384 : IsPrimeZmodEqPred12)
    (h_step_hyp_20798 : IsPrimeZmodExistsPred22) (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10)
    (h_mem_hyp_1868 : IsAnalyticOrderEqZeroPred) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (h_subset_hyp_124 : MvpolyPolyCoeffStruct14) (h_step_hyp_9322 : PolyIdealHasSumStruct2)
    (h_lt_hyp_898 : PolyIdealHasSumStruct) (h_le_hyp_5894 : MvpolyPolyIdealStruct30)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (h_ne_zero_hyp_408 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : IsMvpolyPolyInfPlaceExistsPred4 F L W₁ p ι ζ)
    (P₂ : IsMvpolyPolyInfPlaceExistsPred4 F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v)
    (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0)
    (h₁ : 0 < -valPrimeSpectrumDef_6 v (jInv W₁) ∧ -valPrimeSpectrumDef_6 v (jInv W₁) < p)
    (h₂ : 0 < -valPrimeSpectrumDef_6 v (jInv W₂) ∧ -valPrimeSpectrumDef_6 v (jInv W₂) < p)
    (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hσ : IsInertiaAt w σ)
    (hM₁ : AbelianHeightsOrderNs P₁.e σ M₁) (hM₂ : AbelianHeightsOrderNs P₂.e σ M₂) (Λ : ℝ) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra L Ω) (ν : AddValuation Ω (WithTop ℝ))
      (κ : matrixZmodPrimeDef p →+* Ω) (x₁ x₂ : Ω) (g₁ g₂ : Matrix (Fin 2) (Fin 2) (ZMod p))
      (ε₁ ε₂ r₁ r₂ : ZMod p) (D₀ : ℕ),
      (∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((valPrimeSpectrumDef_6 w y : ℝ) : WithTop ℝ)) ∧
      (∀ z, (0 : WithTop ℝ) ≤ ν (κ z)) ∧
      ν x₁ = (((primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * (-valPrimeSpectrumDef_6 v (jInv W₁) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      ν x₂ = (((primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * (-valPrimeSpectrumDef_6 v (jInv W₂) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      g₁.det = 1 ∧ g₂.det = 1 ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      M₁ = ε₁ • (g₁ * !![1, r₁; 0, 1] * g₁⁻¹) ∧ M₂ = ε₂ • (g₂ * !![1, r₂; 0, 1] * g₂⁻¹) ∧
      r₁ * ((-valPrimeSpectrumDef_6 v (jInv W₂) : ℤ) : ZMod p) = r₂ * ((-valPrimeSpectrumDef_6 v (jInv W₁) : ℤ) : ZMod p) ∧
      ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
          primeDef_46 κ (fun a b => ∑ i, ∑ i', m (g₂⁻¹ * ψ * g₁) i i' * β i a * β i' b)
            x₁ x₂ D) := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  obtain ⟨κ, hκ⟩ := abelian_heights_eq_of_prime_lem_16 (ι := ι) hζ
  obtain ⟨Ω, _, _, _, ν, σ', hν, h_step_hyp_22116, h_step_hyp_19764, h_step_hyp_6148⟩ := PrimeSpectrumStruct34 hσ
  obtain ⟨Λ₁, h_step_hyp_27026⟩ := abelian_heights_prop_of_prime_lem_40 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168 h_subset_hyp_124
    h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894 hΔ₁ hp hζ P₁ hwv h_le_hyp_9886 h₁ σ hσ M₁ hM₁ ν hν σ' h_step_hyp_22116 h_step_hyp_19764 κ hκ
  obtain ⟨Λ₂, h_step_hyp_48482⟩ := abelian_heights_prop_of_prime_lem_40 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168 h_subset_hyp_124
    h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894 h_ne_zero_hyp_408 hp hζ P₂ hwv h_le_hyp_9886 h₂ σ hσ M₂ hM₂ ν hν σ' h_step_hyp_22116 h_step_hyp_19764 κ hκ
  obtain ⟨h_le_hyp_14152, h_eq_hyp_246⟩ := abelian_heights_prop_of_prime_lem_8 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168 h_subset_hyp_124
    h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894 hΔ₁ h_ne_zero_hyp_408 hp hζ P₁ P₂ hR ψ hψ ρ hρ hwv h_le_hyp_9886 h₁ h₂ ν hν κ hκ Λ
  set Λ' := max Λ₁ (max Λ₂ h_le_hyp_14152) with h_eq_hyp_8132
  obtain ⟨q₁, x₁, g₁, hq₁, h_step_hyp_19628, hx₁, hm₁⟩ := abelian_heights_prop_of_prime_lem_2 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506
    h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168 h_subset_hyp_124 h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894 hΔ₁ hp hζ P₁ hwv h_le_hyp_9886 h₁ ν hν κ hκ Λ'
  obtain ⟨q₂, x₂, g₂, hq₂, h_step_hyp_41656, hx₂, hm₂⟩ := abelian_heights_prop_of_prime_lem_2 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506
    h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168 h_subset_hyp_124 h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894 h_ne_zero_hyp_408 hp hζ P₂ hwv h_le_hyp_9886 h₂ ν hν κ hκ Λ'
  obtain ⟨ε₁, c₁, hε₁, h_step_hyp_40412, h_step_hyp_20992⟩ := h_step_hyp_27026 q₁ x₁ g₁ hq₁ h_step_hyp_19628 (hm₁.mono (le_max_left _ _))
  obtain ⟨ε₂, c₂, hε₂, h_step_hyp_12282, h_step_hyp_33334⟩ := h_step_hyp_48482 q₂ x₂ g₂ hq₂ h_step_hyp_41656
    (hm₂.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨D₀, hD⟩ := h_eq_hyp_246 x₁ x₂ g₁ g₂ hx₁ hx₂
    (hm₁.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
    (hm₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
  set G₁ := g₁.1.map ((↑) : ℤ → ZMod p) with h_step_hyp_14688
  set G₂ := g₂.1.map ((↑) : ℤ → ZMod p) with h_step_hyp_36434
  have diff_det_eq_of_matrix_lem_6 : ∀ g : SL(2, ℤ), (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    intro g
    have h := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at h
    exact h.symm
  have hu₁ : IsUnit G₁.det := by rw [diff_det_eq_of_matrix_lem_6 g₁]; exact isUnit_one
  have hu₂ : IsUnit G₂.det := by rw [diff_det_eq_of_matrix_lem_6 g₂]; exact isUnit_one
  have hinv : ∀ g : SL(2, ℤ), (g.1.map ((↑) : ℤ → ZMod p))⁻¹.det = 1 := by
    intro g
    rw [Matrix.det_nonsing_inv, diff_det_eq_of_matrix_lem_6 g, Ring.inverse_one]
  set ω : Ω := algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩)
    with h_step_hyp_31426
  have h_mem_hyp_254 : IsPrimitiveRoot (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩) p :=
    IsPrimitiveRoot.of_map_of_injective (f := ι) (by rw [hκ]; exact zmod_prop_of_prime_lem_32 p)
      ι.injective
  have hω : IsPrimitiveRoot ω p := h_mem_hyp_254.map_of_injective (algebraMap L Ω).injective
  obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le h₁.1.le
  obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le h₂.1.le
  have hl : ∀ k : ℕ, (((primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℝ) * ((k : ℤ) : ℝ) / p : ℝ) : WithTop ℝ) =
      (((primeSpectrumIdealPrimeSpectrumDef (F := F) w / p : ℝ) * k : ℝ) : WithTop ℝ) := by
    intro k
    congr 1
    push_cast
    ring
  have h_eq_hyp_6694 := hx₁
  have hx₂' := hx₂
  rw [hn₁, hl] at h_eq_hyp_6694
  rw [hn₂, hl] at hx₂'
  have hc := abelian_heights_eq_of_prime_zmod_lem_6 ν σ' h_step_hyp_6148 (abelian_heights_eq_zero_of_prime_spectrum_lem_2 hwv hpP.ne_zero h_le_hyp_9886 ν hν) hω
    h_eq_hyp_6694 hx₂' h_step_hyp_40412 h_step_hyp_12282
  have hκν : ∀ z, (0 : WithTop ℝ) ≤ ν (((algebraMap L Ω).comp κ) z) := by
    rintro ⟨z, hz⟩
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact le_of_eq (abelian_heights_eq_zero_lem_78 ν hp0 hω.pow_eq_one).symm
    | zero =>
      have h : (⟨0, Subring.zero_mem _⟩ : matrixZmodPrimeDef p) = 0 := rfl
      rw [h, map_zero, AddValuation.map_zero]
      exact le_top
    | one =>
      have h : (⟨1, Subring.one_mem _⟩ : matrixZmodPrimeDef p) = 1 := rfl
      rw [h, map_one, AddValuation.map_one]
    | add x y hx hy ihx ihy =>
      have h : (⟨x + y, Subring.add_mem _ hx hy⟩ : matrixZmodPrimeDef p) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [h, map_add]
      exact le_trans (le_min ihx ihy) (AddValuation.map_add _ _ _)
    | neg x hx ih =>
      have h : (⟨-x, Subring.neg_mem _ hx⟩ : matrixZmodPrimeDef p) = -⟨x, hx⟩ := rfl
      rw [h, map_neg, AddValuation.map_neg]
      exact ih
    | mul x y hx hy ihx ihy =>
      have h : (⟨x * y, Subring.mul_mem _ hx hy⟩ : matrixZmodPrimeDef p) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [h, map_mul, AddValuation.map_mul]
      exact add_nonneg ihx ihy
  refine ⟨Ω, inferInstance, inferInstance, ν, (algebraMap L Ω).comp κ, x₁, x₂, G₁⁻¹, G₂⁻¹, ε₁, ε₂,
    c₁, c₂, D₀, hν, hκν, hx₁, hx₂, hinv g₁, hinv g₂, hε₁, hε₂, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.nonsing_inv_nonsing_inv G₁ hu₁]
    exact h_step_hyp_20992
  · rw [Matrix.nonsing_inv_nonsing_inv G₂ hu₂]
    exact h_step_hyp_33334
  · rw [hn₁, hn₂]
    push_cast
    linear_combination -hc
  · intro D hD'
    rw [Matrix.nonsing_inv_nonsing_inv G₂ hu₂]
    exact hD D hD'

end Corollaries
