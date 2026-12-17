module
public import Proofs.IntermediateField.IntermediateFieldValuationPoly3
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.Lift
open Module Polynomial IntermediateField

namespace AuxNs5832

variable {E F : Type} [Field E] [Field F] [Algebra E F]

theorem alg_hom_eq_of_finrank_prime_lem_2 {l : ℕ} (σ : F ≃ₐ[E] F) (hl : l.Prime) (hd : finrank E F = l) (hσ : σ ≠ 1) :
    orderOf σ = l ∧ ∀ y : F, σ y = y → y ∈ Set.range (algebraMap E F) := by
  have : FiniteDimensional E F := Module.finite_of_finrank_pos (hd ▸ hl.pos)
  set K := fixedField (Subgroup.zpowers σ) with hK
  have h_step_19436 : finrank K F = orderOf σ := by
    rw [hK, finrank_fixedField_eq_card, Nat.card_zpowers]
  have h_step_7012 := Module.finrank_mul_finrank E K F
  rw [h_step_19436, hd] at h_step_7012
  have hdvd : orderOf σ ∣ l := ⟨finrank E K, by rw [← h_step_7012, mul_comm]⟩
  have aux_sym_8036 : orderOf σ ≠ 1 := fun h => hσ (orderOf_eq_one_iff.mp h)
  have h_step_26621 : orderOf σ = l := (hl.eq_one_or_self_of_dvd _ hdvd).resolve_left aux_sym_8036
  refine ⟨h_step_26621, fun y hy => ?_⟩
  have h_step_8498 : finrank E K = 1 := by
    rw [h_step_26621] at h_step_7012
    exact Nat.eq_of_mul_eq_mul_right hl.pos (by rw [one_mul]; exact h_step_7012)
  have hbot : K = ⊥ := finrank_eq_one_iff.mp h_step_8498
  have h_step_15471 : y ∈ K := by
    rw [hK, mem_fixedField_iff]
    intro τ hτ
    have aux_sym_5406 : ∀ n : ℕ, (σ ^ n) y = y := by
      intro n
      induction n with
      | zero => simp
      | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, hy, ih]
    obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hτ
    exact aux_sym_5406 n
  rw [hbot] at h_step_15471
  exact mem_bot.mp h_step_15471

end AuxNs5832

public theorem aux_lem_14763 : AuxNs5832 := by
  intro E F _ _ _ _ _ _ l σ hl hd hσ
  have : FiniteDimensional E F := Module.finite_of_finrank_pos (hd ▸ hl.pos)
  obtain ⟨h_step_26621, hfix⟩ := AuxNs5832.alg_hom_eq_of_finrank_prime_lem_2 σ hl hd hσ
  haveI : NeZero (l : aux_sym_7787) := ⟨Nat.cast_ne_zero.mpr hl.ne_zero⟩
  obtain ⟨ζ, h_step_31774⟩ := IsAlgClosed.exists_root (cyclotomic l aux_sym_7787) (degree_cyclotomic_pos l aux_sym_7787 hl.pos).ne'
  have hζ : IsPrimitiveRoot ζ l := isRoot_cyclotomic_iff.mp h_step_31774
  have h_step_32120 : IsPrimitiveRoot (algebraMap aux_sym_7787 E ζ) l := hζ.map_of_injective (algebraMap aux_sym_7787 E).injective
  have aux_sym_5102 : IsRoot (minpoly E σ.toLinearMap) (algebraMap aux_sym_7787 E ζ) := by
    rw [minpoly_algEquiv_toLinearMap σ (isOfFinOrder_of_finite σ), h_step_26621]
    simp [h_step_32120.pow_eq_one]
  obtain ⟨z, hz⟩ := (Module.End.hasEigenvalue_of_isRoot aux_sym_5102).exists_hasEigenvector
  have h_step_22632 : σ z = algebraMap aux_sym_7787 F ζ * z := by
    have h := hz.apply_eq_smul
    rw [AlgEquiv.toLinearMap_apply] at h
    rw [h, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have h_step_18726 : z ≠ 0 := hz.2
  have hζ1 : ζ ≠ 1 := hζ.ne_one hl.one_lt
  refine ⟨ζ, z, hζ, h_step_18726, h_step_22632, ?_, ?_⟩
  · apply hfix
    rw [map_pow, h_step_22632, mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul]
  · have h_step_7012 := Module.finrank_mul_finrank E E⟮z⟯ F
    rw [hd] at h_step_7012
    rcases hl.eq_one_or_self_of_dvd _ ⟨_, h_step_7012.symm⟩ with h1 | hl'
    · exfalso
      have h_step_45742 : z ∈ (⊥ : IntermediateField E F) := finrank_eq_one_iff.mp h1 ▸ mem_adjoin_simple_self E z
      obtain ⟨e, rfl⟩ := mem_bot.mp h_step_45742
      rw [AlgEquiv.commutes] at h_step_22632
      have h0 : (algebraMap aux_sym_7787 F ζ - 1) * algebraMap E F e = 0 := by
        rw [sub_mul, ← h_step_22632, one_mul, sub_self]
      rcases mul_eq_zero.mp h0 with h | h
      · apply hζ1
        rw [sub_eq_zero, ← map_one (algebraMap aux_sym_7787 F)] at h
        exact (algebraMap aux_sym_7787 F).injective h
      · exact h_step_18726 h
    · rw [hl'] at h_step_7012
      exact finrank_eq_one_iff_eq_top.mp (Nat.eq_of_mul_eq_mul_left hl.pos (by rw [mul_one]; exact h_step_7012))

end aux_sym_5167.aux_sym_6953.Dual.Lift
