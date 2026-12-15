module
public import Proofs.CoreArithmetic.ConvexMeasureNs62DetMatrix4
import Proofs.AbelianHeights.CorollariesNonsingularComplexAnalyticEq
import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma zmod_iff_lem_64 (L : PeriodPair) (p : ℕ) [NeZero p] (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (m : ZMod p) = 0 ∧ (n : ZMod p) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := PeriodPair.mem_lattice.mp h
    rw [eq_div_iff hp'] at e
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp L.indep ((p : ℝ) * k - m) ((p : ℝ) * l - n)
      (by simp only [Complex.real_smul]; push_cast; linear_combination e)
    exact ⟨⟨k, by exact_mod_cast (sub_eq_zero.mp h₁).symm⟩,
      ⟨l, by exact_mod_cast (sub_eq_zero.mp h₂).symm⟩⟩
  · rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
    exact PeriodPair.mem_lattice.mpr ⟨k, l, by push_cast; field_simp⟩

private lemma abelian_heights_iff_of_zmod_lem_2 (p : ℕ) [NeZero p] (τ : ℍ) (v : Fin 2 → ZMod p)
    (m n : ℤ) : polynomialRingsDef_88 p v τ - ((m : ℂ) - n * τ) / p ∈ (abelianHeightsDef_192 τ).lattice ↔
      v 0 = m ∧ v 1 = n := by
  have e : polynomialRingsDef_88 p v τ - ((m : ℂ) - n * τ) / p =
      (((((v 0).val : ℤ) - m : ℤ) : ℂ) * (abelianHeightsDef_192 τ).ω₁ +
        (((n - ((v 1).val : ℤ)) : ℤ) : ℂ) * (abelianHeightsDef_192 τ).ω₂) / p := by
    simp only [polynomialRingsDef_88, abelianHeightsDef_192]
    push_cast
    ring
  rw [e, zmod_iff_lem_64]
  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
  exact and_congr Iff.rfl eq_comm

theorem zmod_eq_of_prime_lem_44 {W' : WeierstrassCurve ℂ} {Λ : PeriodPair} {c : ℂ} (τ : ℍ)
    (p : ℕ) [Fact p.Prime] (hΛ : IsAbelianHeightsEqPred336 W' Λ) (hc : c ≠ 0)
    (h_card_le_hyp_218 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (abelianHeightsDef_192 τ).lattice, z = c * ω) :
    ∃ e : (Fin 2 → ZMod p) →+ W'.toAffine.Point, IsZmodPropPred20 W' p e ∧
      ∀ v, e v = matrixMatrixDef_236 W' Λ (c * polynomialRingsDef_88 p v τ) := by
  have hF := deriv_eq_lem_500
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h_lt_hyp_808 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmul : ∀ ω, c * ω ∈ Λ.lattice ↔ ω ∈ (abelianHeightsDef_192 τ).lattice := fun ω ↦
    ⟨fun h ↦ by
      obtain ⟨ω', h_step_hyp_25444, e⟩ := (h_card_le_hyp_218 _).mp h
      rwa [mul_left_cancel₀ hc e],
    fun h ↦ (h_card_le_hyp_218 _).mpr ⟨ω, h, rfl⟩⟩
  have heq : ∀ a b, a - b ∈ Λ.lattice → matrixMatrixDef_236 W' Λ a = matrixMatrixDef_236 W' Λ b := by
    intro a b h
    rw [← sub_add_cancel a b, add_comm, core_arithmetic_eq_of_matrix_lem_88 hF hΛ,
      (abelian_heights_iff_lem_158 hF hΛ _).mpr h, add_zero]
  let e : (Fin 2 → ZMod p) →+ W'.toAffine.Point :=
    AddMonoidHom.mk' (fun v ↦ matrixMatrixDef_236 W' Λ (c * polynomialRingsDef_88 p v τ)) fun v w ↦ by
      rw [← core_arithmetic_eq_of_matrix_lem_88 hF hΛ]
      apply heq
      rw [← mul_add, ← mul_sub, hmul]
      have hsum : polynomialRingsDef_88 p v τ + polynomialRingsDef_88 p w τ =
          ((((v 0).val + (w 0).val : ℤ) : ℂ) - (((v 1).val + (w 1).val : ℤ) : ℂ) * τ) / p := by
        simp only [polynomialRingsDef_88]
        push_cast
        ring
      rw [hsum, abelian_heights_iff_of_zmod_lem_2]
      simp
  refine ⟨e, ⟨(injective_iff_map_eq_zero e).mpr fun v core_arithmetic_eq_lem_15176 ↦ ?_, fun T hT ↦ ?_⟩, fun v ↦ rfl⟩
  · have h := (hmul _).mp ((abelian_heights_iff_lem_158 hF hΛ _).mp core_arithmetic_eq_lem_15176)
    have h0 := (abelian_heights_iff_of_zmod_lem_2 p τ v 0 0).mp (by simpa using h)
    funext i
    fin_cases i
    · simpa using h0.1
    · simpa using h0.2
  · obtain ⟨z, rfl⟩ := surj_prop_lem_78 hF hΛ T
    have hz : (p : ℂ) * z ∈ Λ.lattice := by
      rw [← abelian_heights_iff_lem_158 hF hΛ, ← nsmul_eq_mul]
      change abelianHeightsDef_606 hF hΛ (p • z) = 0
      rw [map_nsmul]
      exact hT
    obtain ⟨ω, hω, h_step_hyp_29726⟩ := (h_card_le_hyp_218 _).mp hz
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hω
    refine ⟨![(m : ZMod p), ((-n : ℤ) : ZMod p)], heq _ _ ?_⟩
    have hz' : z = c * (((m : ℂ) - ((-n : ℤ) : ℂ) * τ) / p) := by
      rw [mul_div_assoc', eq_div_iff h_lt_hyp_808, mul_comm z, h_step_hyp_29726, ← hmn]
      simp only [abelianHeightsDef_192]
      push_cast
      ring
    rw [hz', ← mul_sub, hmul, abelian_heights_iff_of_zmod_lem_2]
    simp

end Corollaries.ConvexMeasureNs62
