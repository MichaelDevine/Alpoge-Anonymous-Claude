module
public import Proofs.AbelianHeights.CorollariesTorsionPrimeSpectrumAbs
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma matrix_ne_zero_lem_36 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private lemma abelian_heights_iff_lem_96 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) {z : ℂ} :
    z ∈ (abelianHeightsDef_192 τ).lattice ↔ Λ.ω₂ * z ∈ Λ.lattice := by
  have hc := matrix_ne_zero_lem_36 Λ
  simp only [PeriodPair.mem_lattice, abelianHeightsDef_192, hτ]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, h⟩
    refine ⟨n, m, mul_left_cancel₀ hc ?_⟩
    rw [← h]
    field_simp
    ring

private noncomputable def abelianHeightsDef_648 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    Λ.lattice ≃ (abelianHeightsDef_192 τ).lattice where
  toFun l := ⟨l / Λ.ω₂, (abelian_heights_iff_lem_96 hτ).2 <| by
    rw [mul_div_cancel₀ _ (matrix_ne_zero_lem_36 Λ)]; exact l.2⟩
  invFun l := ⟨Λ.ω₂ * l, (abelian_heights_iff_lem_96 hτ).1 l.2⟩
  left_inv l := Subtype.ext <| mul_div_cancel₀ _ (matrix_ne_zero_lem_36 Λ)
  right_inv l := Subtype.ext <| mul_div_cancel_left₀ _ (matrix_ne_zero_lem_36 Λ)

private lemma abelian_heights_eq_lem_1486 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (n : ℕ) :
    (abelianHeightsDef_192 τ).G n = Λ.ω₂ ^ n * Λ.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (abelianHeightsDef_648 hτ).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((l / Λ.ω₂ : ℂ) ^ n)⁻¹ = Λ.ω₂ ^ n * ((l : ℂ) ^ n)⁻¹
  rw [div_pow, inv_div, div_eq_mul_inv]

private lemma abelian_heights_eq_lem_2668 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (z : ℂ) :
    (abelianHeightsDef_192 τ).weierstrassP z = Λ.ω₂ ^ 2 * Λ.weierstrassP (Λ.ω₂ * z) := by
  have hc := matrix_ne_zero_lem_36 Λ
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (abelianHeightsDef_648 hτ).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (z - (l : ℂ) / Λ.ω₂) ^ 2 - 1 / ((l : ℂ) / Λ.ω₂) ^ 2 =
    Λ.ω₂ ^ 2 * (1 / (Λ.ω₂ * z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [show z - (l : ℂ) / Λ.ω₂ = (Λ.ω₂ * z - l) / Λ.ω₂ by
    rw [sub_div, mul_div_cancel_left₀ _ hc]]
  simp only [div_pow, one_div_div]
  ring

noncomputable def zmodDef_116 {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (k : Fin 3) (a : Fin 2 → ZMod p) : L :=
  match k with
  | 0 => algebraMap F L W.c₄ * algebraMap F L W.c₆ * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) /
      algebraMap F L W.Δ
  | 1 => algebraMap F L W.c₄ ^ 2 * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 2 / algebraMap F L W.Δ
  | 2 => algebraMap F L W.c₆ * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 3 / algebraMap F L W.Δ

theorem abelian_heights_eq_of_prime_zmod_lem_20 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ) (k : Fin 3) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ι (zmodDef_116 P.e k a) = absZmodDef_24 k p a P.τ := by
  obtain ⟨Λ, ⟨hg₂, hg₃⟩, hτ, hx⟩ := P.lattice
  have hc := matrix_ne_zero_lem_36 Λ
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [PeriodPair.g₂, WeierstrassCurve.map_c₄, RingHom.comp_apply] at hg₂
  rw [PeriodPair.g₃, WeierstrassCurve.map_c₆, RingHom.comp_apply] at hg₃
  have hrel := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  have hD : ι (algebraMap F L W.Δ) ≠ 0 := (map_ne_zero ι).2 ((map_ne_zero _).2 hΔ)
  have h_le_hyp_8496 : abelianHeightsDef_246 P.τ = Λ.ω₂ ^ 4 * ι (algebraMap F L W.c₄) := by
    rw [abelianHeightsDef_246, PeriodPair.g₂, abelian_heights_eq_lem_1486 hτ]
    linear_combination (12 * Λ.ω₂ ^ 4) * hg₂
  have h_le_hyp_10510 : abelianHeightsDef_328 P.τ = Λ.ω₂ ^ 6 * ι (algebraMap F L W.c₆) := by
    rw [abelianHeightsDef_328, PeriodPair.g₃, abelian_heights_eq_lem_1486 hτ]
    linear_combination (216 * Λ.ω₂ ^ 6) * hg₃
  have h_step_hyp_55418 : abelianHeightsDef_74 P.τ = Λ.ω₂ ^ 12 * ι (algebraMap F L W.Δ) := by
    rw [abelianHeightsDef_74, h_le_hyp_8496, h_le_hyp_10510]
    linear_combination (-Λ.ω₂ ^ 12 / 1728) * hrel
  have hX : zmodZmodDef_50 p a P.τ =
      Λ.ω₂ ^ 2 * (ι ((P.e a).xRep 0) + ι (algebraMap F L W.b₂) / 12) := by
    rw [zmodZmodDef_50, abelian_heights_eq_lem_2668 hτ, hx a ha, polynomialRingsDef_88]
    congr 2
    rw [sub_add_cancel]
    congr 1
    rw [hτ]
    field_simp
  fin_cases k <;>
    simp only [zmodDef_116, absZmodDef_24, map_div₀, map_mul, map_add, map_pow, map_ofNat, h_le_hyp_8496,
      h_le_hyp_10510, h_step_hyp_55418, hX] <;>
    field_simp

end Corollaries
