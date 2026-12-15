module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPred18

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private noncomputable def abelianHeightsDef_182 (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) : M.lattice ≃ L.lattice where
  toFun l := ⟨c * l, (h l).1 l.2⟩
  invFun l := ⟨c⁻¹ * l, (h _).2 (by rw [mul_inv_cancel_left₀ hc]; exact l.2)⟩
  left_inv l := Subtype.ext (by simp [hc])
  right_inv l := Subtype.ext (by simp [hc])

private lemma abelian_heights_eq_lem_2038 (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) (n : ℕ) :
    L.G n = (c ^ n)⁻¹ * M.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (abelianHeightsDef_182 L M c hc h).tsum_eq, ← tsum_mul_left]
  congr 1 with l
  simp [abelianHeightsDef_182, mul_pow]
  ring

private lemma abelian_heights_eq_lem_1398 (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) (z : ℂ) :
    L.weierstrassP (c * z) = (c ^ 2)⁻¹ * M.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (abelianHeightsDef_182 L M c hc h).tsum_eq,
    ← tsum_mul_left]
  congr 1 with l
  change 1 / (c * z - c * (l : ℂ)) ^ 2 - 1 / (c * (l : ℂ)) ^ 2 =
    (c ^ 2)⁻¹ * (1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv]
  ring

private lemma abelian_heights_iff_lem_96 (Λ : PeriodPair) (τ : ℍ) (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (hω : Λ.ω₂ ≠ 0) (x : ℂ) : x ∈ (abelianHeightsDef_192 τ).lattice ↔ Λ.ω₂ * x ∈ Λ.lattice := by
  simp only [PeriodPair.mem_lattice, abelianHeightsDef_192, mul_one]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, m, ?_⟩
    rw [hτ]
    field_simp
    ring
  · rintro ⟨m, n, e⟩
    refine ⟨n, m, mul_left_cancel₀ hω ?_⟩
    rw [← e, hτ]
    field_simp
    ring

open Classical in
noncomputable def abelianHeightsDef_476 {K L : Type} [Field K] [Field L] [Algebra K L] (k : Fin 3) (p : ℕ)
    (W : WeierstrassCurve K) (P : (W.baseChange L).toAffine.Point) : L :=
  let x := P.xRep 0 + algebraMap K L W.b₂ / 12
  (abelianHeightsDef_274 k p : L) * match k with
  | 0 => algebraMap K L W.c₄ * algebraMap K L W.c₆ * x / algebraMap K L W.Δ
  | 1 => algebraMap K L W.c₄ ^ 2 * x ^ 2 / algebraMap K L W.Δ
  | 2 => algebraMap K L W.c₆ * x ^ 3 / algebraMap K L W.Δ

open Classical in
theorem abelian_heights_prop_of_prime_inj_lem_2 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, IsAbelianHeightsEqPred336 (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (hΔ : W.Δ ≠ 0) (k : Fin 3) (v : Fin 2 → ZMod p) (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    ι (abelianHeightsDef_476 k p W (e v)) = abelianHeightsDef_274 k p * absZmodDef_24 k p v τ := by
  obtain ⟨Λ, ⟨h2, h3⟩, hτ', hx⟩ := hτ
  have hω : Λ.ω₂ ≠ 0 := by simpa using Λ.indep.ne_zero 1
  have h := abelian_heights_iff_lem_96 Λ τ hτ' hω
  have h4 := abelian_heights_eq_lem_2038 Λ (abelianHeightsDef_192 τ) Λ.ω₂ hω h 4
  have core_arithmetic_eq_lem_23628 := abelian_heights_eq_lem_2038 Λ (abelianHeightsDef_192 τ) Λ.ω₂ hω h 6
  have h_eq_hyp_1426 : ι (algebraMap K L W.c₄) = (Λ.ω₂ ^ 4)⁻¹ * abelianHeightsDef_246 τ := by
    have e : ι (algebraMap K L W.c₄) = 12 * Λ.g₂ := by
      rw [h2, WeierstrassCurve.map_c₄, RingHom.comp_apply]
      ring
    rw [e, PeriodPair.g₂, h4, abelianHeightsDef_246, PeriodPair.g₂]
    ring
  have h_step_hyp_53056 : ι (algebraMap K L W.c₆) = (Λ.ω₂ ^ 6)⁻¹ * abelianHeightsDef_328 τ := by
    have e : ι (algebraMap K L W.c₆) = 216 * Λ.g₃ := by
      rw [h3, WeierstrassCurve.map_c₆, RingHom.comp_apply]
      ring
    rw [e, PeriodPair.g₃, core_arithmetic_eq_lem_23628, abelianHeightsDef_328, PeriodPair.g₃]
    ring
  have hD : ι (algebraMap K L W.Δ) = ((Λ.ω₂ ^ 4)⁻¹) ^ 3 * abelianHeightsDef_74 τ := by
    have e : ι (algebraMap K L W.Δ) = (W.map (ι.comp (algebraMap K L))).Δ := by
      rw [WeierstrassCurve.map_Δ, RingHom.comp_apply]
    refine mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) ?_
    rw [e, WeierstrassCurve.c_relation, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆,
      RingHom.comp_apply, RingHom.comp_apply, h_eq_hyp_1426, h_step_hyp_53056, abelianHeightsDef_74]
    field_simp
  have hX : ι ((e v).xRep 0) + ι (algebraMap K L W.b₂) / 12 = (Λ.ω₂ ^ 2)⁻¹ * zmodZmodDef_50 p v τ := by
    rw [hx v core_arithmetic_eq_lem_15176, sub_add_cancel, zmodZmodDef_50, ← abelian_heights_eq_lem_1398 Λ (abelianHeightsDef_192 τ) Λ.ω₂ hω h]
    congr 1
    rw [polynomialRingsDef_88, hτ', ← mul_div_assoc]
    congr 1
    field_simp
  have hk : ((Λ.ω₂ ^ 4)⁻¹) ^ 3 ≠ 0 := by simp [hω]
  fin_cases k
  all_goals
    simp only [abelianHeightsDef_476, absZmodDef_24, map_mul, map_div₀, map_pow, map_natCast, map_add, map_ofNat,
      h_eq_hyp_1426, h_step_hyp_53056, hD, hX]
    congr 1
  · rw [← mul_div_mul_left (abelianHeightsDef_246 τ * abelianHeightsDef_328 τ * zmodZmodDef_50 p v τ) (abelianHeightsDef_74 τ) hk]
    congr 1
    field_simp
  · rw [← mul_div_mul_left (abelianHeightsDef_246 τ ^ 2 * zmodZmodDef_50 p v τ ^ 2) (abelianHeightsDef_74 τ) hk]
    congr 1
    field_simp
  · rw [← mul_div_mul_left (abelianHeightsDef_328 τ * zmodZmodDef_50 p v τ ^ 3) (abelianHeightsDef_74 τ) hk]
    congr 1
    field_simp

end Corollaries
