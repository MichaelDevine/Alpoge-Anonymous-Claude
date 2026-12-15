import Mathlib
import Proofs.CoreArithmetic.DeductionArithmeticAction
import Proofs.CoreArithmetic.DeductionMatrixSumEq

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem artin_galois_eq_of_galois_prod_lem [FiniteDimensional K M] [IsGalois K M] [Infinite F]
    (σ : M ≃ₐ[K] M) (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (z : (F ⊗[K] M)ˣ)
    (hz : ∏ i ∈ Finset.range (orderOf σ), arithmeticAction K M F (σ ^ i) z = 1) :
    ∃ t : (F ⊗[K] M)ˣ, (z : F ⊗[K] M) * arithmeticAction K M F σ t = t := by
  classical
  set n := orderOf σ with hn
  have hnpos : 0 < n := (isOfFinOrder_of_finite σ).orderOf_pos
  have h_step_hyp_12912 : σ ^ n = 1 := pow_orderOf_eq_one σ
  let c : ℕ → F ⊗[K] M := fun i => ∏ j ∈ Finset.range i, arithmeticAction K M F (σ ^ j) (z : F ⊗[K] M)
  let T : (F ⊗[K] M) →ₗ[F] (F ⊗[K] M) :=
    ∑ i ∈ Finset.range n, LinearMap.mulLeft F (c i) ∘ₗ (arithmeticAction K M F (σ ^ i)).toLinearMap
  have hT : ∀ a, T a = ∑ i ∈ Finset.range n, c i * arithmeticAction K M F (σ ^ i) a := by
    intro a
    simp [T, LinearMap.sum_apply]
  have mvpoly_poly_supp_mem_lem_114 : ∀ i, (z : F ⊗[K] M) * arithmeticAction K M F σ (c i) = c (i + 1) := by
    intro i
    show (z : F ⊗[K] M) * arithmeticAction K M F σ (∏ j ∈ Finset.range i, arithmeticAction K M F (σ ^ j) (z : F ⊗[K] M)) =
      ∏ j ∈ Finset.range (i + 1), arithmeticAction K M F (σ ^ j) (z : F ⊗[K] M)
    rw [map_prod, Finset.prod_range_succ', pow_zero, core_arithmetic_eq_lem_248, mul_comm (z : F ⊗[K] M)]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← core_arithmetic_eq_lem_24950, ← pow_succ']
  have key : ∀ a, (z : F ⊗[K] M) * arithmeticAction K M F σ (T a) = T a := by
    intro a
    let f : ℕ → F ⊗[K] M := fun i => c i * arithmeticAction K M F (σ ^ i) a
    have h1 : (z : F ⊗[K] M) * arithmeticAction K M F σ (T a) = ∑ i ∈ Finset.range n, f (i + 1) := by
      rw [hT, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← mul_assoc, mvpoly_poly_supp_mem_lem_114, ← core_arithmetic_eq_lem_24950, ← pow_succ']
    have core_arithmetic_mem_lem_832 : c n = 1 := hz
    have h0 : f n = f 0 := by
      show c n * arithmeticAction K M F (σ ^ n) a = c 0 * arithmeticAction K M F (σ ^ 0) a
      rw [core_arithmetic_mem_lem_832, h_step_hyp_12912, pow_zero, core_arithmetic_eq_lem_248]
      simp [c]
    have h2 := Finset.sum_range_succ' f n
    rw [Finset.sum_range_succ, h0] at h2
    rw [h1, hT]
    exact (add_right_cancel h2).symm
  have : IsArtinianRing (F ⊗[K] M) := IsArtinianRing.of_finite F (F ⊗[K] M)
  have hS := IsArtinianRing.setOfPred_isMaximal_finite (F ⊗[K] M)
  let V : Ideal (F ⊗[K] M) → Submodule F (F ⊗[K] M) := fun I => (I.restrictScalars F).comap T
  have hV : ∀ I : Ideal (F ⊗[K] M), I.IsMaximal → V I ≠ ⊤ := by
    intro I hI h_step_hyp_58730
    have := hI
    let q := Ideal.Quotient.mk I
    let ψ : M →+* (F ⊗[K] M) ⧸ I :=
      q.comp (Algebra.TensorProduct.includeRight : M →ₐ[K] F ⊗[K] M).toRingHom
    have hψ : Function.Injective ψ := ψ.injective
    let φ : Fin n → (M →* (F ⊗[K] M) ⧸ I) := fun i =>
      (ψ.comp ((σ ^ (i : ℕ)).toAlgHom.toRingHom)).toMonoidHom
    have h_inj_hyp_330 : Function.Injective φ := by
      intro i j hij
      have h1 : σ ^ (i : ℕ) = σ ^ (j : ℕ) := by
        ext m
        apply hψ
        exact DFunLike.congr_fun hij m
      rw [pow_eq_pow_iff_modEq, Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h1
      exact Fin.ext h1
    have hli := (linearIndependent_monoidHom M ((F ⊗[K] M) ⧸ I)).comp φ h_inj_hyp_330
    have hsum : ∑ i : Fin n, q (c i) • ((φ i : M →* _) : M → (F ⊗[K] M) ⧸ I) = 0 := by
      funext m
      have hm : T (1 ⊗ₜ[K] m) ∈ I := by
        have hmem : (1 ⊗ₜ[K] m : F ⊗[K] M) ∈ V I := h_step_hyp_58730 ▸ Submodule.mem_top
        exact hmem
      have hq : q (T (1 ⊗ₜ[K] m)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
      rw [hT, map_sum, Finset.sum_range] at hq
      simpa [φ, ψ, q, matrix_sum_eq_lem_116, Finset.sum_apply] using hq
    have h0 := Fintype.linearIndependent_iff.mp hli (fun i => q (c i)) hsum ⟨0, hnpos⟩
    simp [c] at h0
  obtain ⟨a, ha⟩ : ∃ a, a ∉ ⋃ p ∈ hS.toFinset.image V, (p : Set (F ⊗[K] M)) := by
    have coeff_ne_zero_of_val_lem := Subspace.biUnion_ne_univ_of_top_notMem (s := hS.toFinset.image V) (by
      intro hmem
      obtain ⟨I, hI, h_eq_hyp_6096⟩ := Finset.mem_image.mp hmem
      exact hV I ((Set.Finite.mem_toFinset hS).mp hI) h_eq_hyp_6096)
    by_contra h
    push Not at h
    exact coeff_ne_zero_of_val_lem (Set.eq_univ_of_forall h)
  have hu : IsUnit (T a) := by
    by_contra h_eq_hyp_2426
    obtain ⟨I, hI, h_step_hyp_51326⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr h_eq_hyp_2426)
    apply ha
    simp only [Set.mem_iUnion]
    exact ⟨V I, Finset.mem_image.mpr ⟨I, (Set.Finite.mem_toFinset hS).mpr hI, rfl⟩, h_step_hyp_51326⟩
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec]
  exact key a

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
