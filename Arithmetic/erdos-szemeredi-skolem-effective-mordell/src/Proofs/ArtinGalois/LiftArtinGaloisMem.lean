module
public import Proofs.ArtinGalois.LiftArtinGaloisNs2676
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.Lift
open Module Polynomial IntermediateField

namespace ArtinGaloisNs2676

variable {E F : Type} [Field E] [Field F] [Algebra E F]

theorem artin_galois_mem_of_finrank_prime_lem {l : ℕ} (σ : F ≃ₐ[E] F) (hl : l.Prime) (hd : finrank E F = l) (hσ : σ ≠ 1) :
    orderOf σ = l ∧ ∀ y : F, σ y = y → y ∈ Set.range (algebraMap E F) := by
  have : FiniteDimensional E F := Module.finite_of_finrank_pos (hd ▸ hl.pos)
  set K := fixedField (Subgroup.zpowers σ) with hK
  have h_le_hyp_5402 : finrank K F = orderOf σ := by
    rw [hK, finrank_fixedField_eq_card, Nat.card_zpowers]
  have h_finrank_hyp_4 := Module.finrank_mul_finrank E K F
  rw [h_le_hyp_5402, hd] at h_finrank_hyp_4
  have hdvd : orderOf σ ∣ l := ⟨finrank E K, by rw [← h_finrank_hyp_4, mul_comm]⟩
  have coeff_ne_zero_of_val_lem : orderOf σ ≠ 1 := fun h => hσ (orderOf_eq_one_iff.mp h)
  have h_step_hyp_30152 : orderOf σ = l := (hl.eq_one_or_self_of_dvd _ hdvd).resolve_left coeff_ne_zero_of_val_lem
  refine ⟨h_step_hyp_30152, fun y hy => ?_⟩
  have h_step_hyp_9670 : finrank E K = 1 := by
    rw [h_step_hyp_30152] at h_finrank_hyp_4
    exact Nat.eq_of_mul_eq_mul_right hl.pos (by rw [one_mul]; exact h_finrank_hyp_4)
  have hbot : K = ⊥ := finrank_eq_one_iff.mp h_step_hyp_9670
  have h_step_hyp_17542 : y ∈ K := by
    rw [hK, mem_fixedField_iff]
    intro τ hτ
    have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, (σ ^ n) y = y := by
      intro n
      induction n with
      | zero => simp
      | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, hy, ih]
    obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hτ
    exact deriv_coeff_nat_deg_le_lem_6 n
  rw [hbot] at h_step_hyp_17542
  exact mem_bot.mp h_step_hyp_17542

end ArtinGaloisNs2676

public theorem artin_galois_eq_lem_4560 : ArtinGaloisNs2676 := by
  intro E F _ _ _ _ _ _ l σ hl hd hσ
  have : FiniteDimensional E F := Module.finite_of_finrank_pos (hd ▸ hl.pos)
  obtain ⟨h_step_hyp_30152, hfix⟩ := ArtinGaloisNs2676.artin_galois_mem_of_finrank_prime_lem σ hl hd hσ
  haveI : NeZero (l : ArtinGaloisStruct462) := ⟨Nat.cast_ne_zero.mpr hl.ne_zero⟩
  obtain ⟨ζ, h_step_hyp_36024⟩ := IsAlgClosed.exists_root (cyclotomic l ArtinGaloisStruct462) (degree_cyclotomic_pos l ArtinGaloisStruct462 hl.pos).ne'
  have hζ : IsPrimitiveRoot ζ l := isRoot_cyclotomic_iff.mp h_step_hyp_36024
  have h_step_hyp_36400 : IsPrimitiveRoot (algebraMap ArtinGaloisStruct462 E ζ) l := hζ.map_of_injective (algebraMap ArtinGaloisStruct462 E).injective
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : IsRoot (minpoly E σ.toLinearMap) (algebraMap ArtinGaloisStruct462 E ζ) := by
    rw [minpoly_algEquiv_toLinearMap σ (isOfFinOrder_of_finite σ), h_step_hyp_30152]
    simp [h_step_hyp_36400.pow_eq_one]
  obtain ⟨z, hz⟩ := (Module.End.hasEigenvalue_of_isRoot witt_subspace_prop_of_mvpoly_poly_lem_138).exists_hasEigenvector
  have h_step_hyp_25610 : σ z = algebraMap ArtinGaloisStruct462 F ζ * z := by
    have h := hz.apply_eq_smul
    rw [AlgEquiv.toLinearMap_apply] at h
    rw [h, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have h_step_hyp_21172 : z ≠ 0 := hz.2
  have hζ1 : ζ ≠ 1 := hζ.ne_one hl.one_lt
  refine ⟨ζ, z, hζ, h_step_hyp_21172, h_step_hyp_25610, ?_, ?_⟩
  · apply hfix
    rw [map_pow, h_step_hyp_25610, mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul]
  · have h_finrank_hyp_4 := Module.finrank_mul_finrank E E⟮z⟯ F
    rw [hd] at h_finrank_hyp_4
    rcases hl.eq_one_or_self_of_dvd _ ⟨_, h_finrank_hyp_4.symm⟩ with h1 | hl'
    · exfalso
      have h_mem_hyp_3538 : z ∈ (⊥ : IntermediateField E F) := finrank_eq_one_iff.mp h1 ▸ mem_adjoin_simple_self E z
      obtain ⟨e, rfl⟩ := mem_bot.mp h_mem_hyp_3538
      rw [AlgEquiv.commutes] at h_step_hyp_25610
      have h0 : (algebraMap ArtinGaloisStruct462 F ζ - 1) * algebraMap E F e = 0 := by
        rw [sub_mul, ← h_step_hyp_25610, one_mul, sub_self]
      rcases mul_eq_zero.mp h0 with h | h
      · apply hζ1
        rw [sub_eq_zero, ← map_one (algebraMap ArtinGaloisStruct462 F)] at h
        exact (algebraMap ArtinGaloisStruct462 F).injective h
      · exact h_step_hyp_21172 h
    · rw [hl'] at h_finrank_hyp_4
      exact finrank_eq_one_iff_eq_top.mp (Nat.eq_of_mul_eq_mul_left hl.pos (by rw [mul_one]; exact h_finrank_hyp_4))

end Arithmetic2.AbelianHeights.Dual.Lift
