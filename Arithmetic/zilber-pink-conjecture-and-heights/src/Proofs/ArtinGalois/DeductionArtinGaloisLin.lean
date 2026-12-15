import Mathlib
import Proofs.ArtinGalois.DeductionArtinGaloisMem
import Proofs.ArtinGalois.DeductionArtinGaloisExistsPart2
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart2
import Proofs.ArtinGalois.DeductionIdealExistsGalois
import Proofs.MatrixLinear.DeductionIdealMem90
import Proofs.AbelianHeights.DeductionAbelianHeightsLe

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem artin_galois_prop_of_lin_indep_lem_4 (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (hint : IsIntegral ℤ α) (c : ℕ) (h1 : (1 : (v.adicCompletion K ⊗[K] M)) ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (-(c : ℤ)))
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α i → y ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j →
      x * y ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) :
    let W : Subgroup Mˣ := (submoduleMatrixDef_18 K M v α j).comap
      (Units.map (Algebra.TensorProduct.includeRight : M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom)
    (∀ σ : Gal(M/K), ∀ w ∈ W, Units.map (σ : M →* M) w ∈ W) ∧
    (∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal → W ≤ IsAbsIdealExistsPred M Q 0) ∧
    ∃ k : ℕ, (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal), IsAbsIdealExistsPred M Q k) ≤ W := by
  intro W
  classical
  obtain ⟨B, hB, h_step_hyp_33498⟩ := artin_galois_iff_of_lin_indep_lem (v := v) α hα
  have hcard : Fintype.card Gal(M/K) = Module.finrank K M := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K M
  let b : Module.Basis Gal(M/K) K M := basisOfLinearIndependentOfCardEqFinrank hα hcard
  have hb : ∀ τ, b τ = τ α := fun τ => by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have h_step_hyp_46074 : ∀ (m : M) τ, B.repr ((1 : v.adicCompletion K) ⊗ₜ[K] m) τ =
      algebraMap K (v.adicCompletion K) (b.repr m τ) := by
    intro m τ
    have hsum : (1 : v.adicCompletion K) ⊗ₜ[K] m =
        ∑ σ, algebraMap K (v.adicCompletion K) (b.repr m σ) • B σ := by
      conv_lhs => rw [← b.sum_repr m]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hB σ, TensorProduct.tmul_smul, algebraMap_smul, hb σ]
    rw [hsum, B.repr_sum_self]
  have zmodDef_48 : ∀ a : K, Valued.v (algebraMap K (v.adicCompletion K) a) = v.valuation K a := fun a =>
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v a
  have hmem : ∀ (m : M) (i : ℤ), (1 : v.adicCompletion K) ⊗ₜ[K] m ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α i ↔
      ∀ τ, v.valuation K (b.repr m τ) ≤ artinGaloisDef_718 i := by
    intro m i
    rw [h_step_hyp_33498]
    simp only [h_step_hyp_46074, zmodDef_48]
  have hWl : ∀ y : Mˣ, y ∈ W ↔ (1 : v.adicCompletion K) ⊗ₜ[K] ((y : M) - 1) ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j := by
    intro y
    change Units.map _ y ∈ submoduleMatrixDef_18 K M v α j ↔ _
    rw [artin_galois_iff_of_lin_indep_lem_2 α hα c hmul j hj]
    simp only [Units.coe_map, MonoidHom.coe_coe, AlgHom.coe_toMonoidHom,
      Algebra.TensorProduct.includeRight_apply]
    rw [TensorProduct.tmul_sub, ← Algebra.TensorProduct.one_def]
    rfl
  have hW : ∀ y : Mˣ, y ∈ W ↔ ∀ τ, v.valuation K (b.repr ((y : M) - 1) τ) ≤ artinGaloisDef_718 j := by
    intro y
    rw [hWl, hmem]
  have hcoe : ∀ r : 𝓞 K, algebraMap (𝓞 M) M (algebraMap (𝓞 K) (𝓞 M) r) =
      algebraMap K M (algebraMap (𝓞 K) K r) := fun r => rfl
  have matrix_linear_eq_lem_5150 : artinGaloisDef_718 j < 1 := by
    unfold artinGaloisDef_718
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
    omega
  refine ⟨fun σ w hw => ?_, fun Q hQ hQp => ?_, ?_⟩
  · rw [hWl] at hw ⊢
    have hact : (1 : v.adicCompletion K) ⊗ₜ[K] ((Units.map (σ : M →* M) w : M) - 1) =
        arithmeticAction K M (v.adicCompletion K) σ ((1 : v.adicCompletion K) ⊗ₜ[K] ((w : M) - 1)) := by
      simp [arithmeticAction, map_sub]
    rw [hact]
    exact artin_galois_mem_lem_742 α σ j _ hw
  · intro y hy
    rw [hW] at hy
    have matrix_linear_eq_lem_12664 : ∀ r : 𝓞 K, r ∈ v.asIdeal → algebraMap (𝓞 K) (𝓞 M) r ∈ Q := by
      intro r hr
      rw [← hQp] at hr
      exact hr
    have key : ∀ s : Finset Gal(M/K), ∃ (t : 𝓞 K) (z : 𝓞 M), t ∉ v.asIdeal ∧ z ∈ Q ∧
        algebraMap K M (t : K) * (∑ τ ∈ s, b.repr ((y : M) - 1) τ • τ α) = (z : M) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, 0, v.isPrime.ne_top ∘ (Ideal.eq_top_iff_one _).mpr, Q.zero_mem, by simp⟩
      | insert τ s hτ ih =>
        obtain ⟨t, z, ht, hz, h_step_hyp_18114⟩ := ih
        have hle : v.valuation K (b.repr ((y : M) - 1) τ) ≤ 1 := (hy τ).trans matrix_linear_eq_lem_5150.le
        obtain ⟨n, d, hnd⟩ :=
          IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v _ hle
        have core_arithmetic_eq_lem_3242 : v.valuation K (algebraMap (𝓞 K) K (d : 𝓞 K)) = 1 := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
          exact (v.intValuation_eq_one_iff_mem_primeCompl _).mpr d.2
        have hn : n ∈ v.asIdeal := by
          rw [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
          have := congrArg (v.valuation K) hnd
          rw [map_mul, core_arithmetic_eq_lem_3242, mul_one] at this
          change v.valuation K (algebraMap (𝓞 K) K n) < 1
          rw [← this]
          exact (hy τ).trans_lt matrix_linear_eq_lem_5150
        have h_step_hyp_35914 : IsIntegral ℤ (τ α) := hint.map (τ : M →ₐ[K] M)
        refine ⟨t * d, z * algebraMap (𝓞 K) (𝓞 M) d + algebraMap (𝓞 K) (𝓞 M) (t * n) * ⟨τ α, h_step_hyp_35914⟩,
          ?_, ?_, ?_⟩
        · intro hmem
          rcases v.isPrime.mem_or_mem hmem with h | h
          · exact ht h
          · exact d.2 h
        · exact Q.add_mem (Q.mul_mem_right _ hz) (Q.mul_mem_right _ (matrix_linear_eq_lem_12664 _ (v.asIdeal.mul_mem_left _ hn)))
        · have h_step_hyp_410 := congrArg (algebraMap K M) hnd
          rw [map_mul] at h_step_hyp_410
          rw [Finset.sum_insert hτ]
          simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, hcoe, RingOfIntegers.map_mk,
            Algebra.smul_def] at h_step_hyp_18114 h_step_hyp_410 ⊢
          have hp : (algebraMap (𝓞 M) M) ((algebraMap (𝓞 K) (𝓞 M)) t * (algebraMap (𝓞 K) (𝓞 M)) n *
              ⟨τ α, h_step_hyp_35914⟩) = algebraMap K M (algebraMap (𝓞 K) K t) *
              algebraMap K M (algebraMap (𝓞 K) K n) * τ α := rfl
          linear_combination (algebraMap K M (algebraMap (𝓞 K) K d)) * h_step_hyp_18114 +
            (algebraMap K M (algebraMap (𝓞 K) K t) * τ α) * h_step_hyp_410 - hp
    obtain ⟨t, z, ht, hz, h_step_hyp_18114⟩ := key Finset.univ
    have hsum : (∑ τ ∈ Finset.univ, b.repr ((y : M) - 1) τ • τ α) = (y : M) - 1 := by
      conv_rhs => rw [← b.sum_repr ((y : M) - 1)]
      simp only [hb]
    rw [hsum] at h_step_hyp_18114
    have h_step_hyp_22374 : algebraMap (𝓞 K) (𝓞 M) t ∉ Q := by
      intro h
      apply ht
      rw [← hQp]
      exact h
    apply Subgroup.subset_closure
    refine ⟨z + algebraMap (𝓞 K) (𝓞 M) t, algebraMap (𝓞 K) (𝓞 M) t, ?_, h_step_hyp_22374, ?_, by simp⟩
    · intro h
      exact h_step_hyp_22374 (by simpa using Q.sub_mem h hz)
    · simp only [RingOfIntegers.coe_eq_algebraMap, map_add, hcoe] at h_step_hyp_18114 ⊢
      rw [← h_step_hyp_18114]
      ring
  · obtain ⟨N, hN⟩ := ArtinGaloisNs1918.ideal_mem_lem_90 (M := M) v.isMaximal v.ne_bot
    obtain ⟨e, he⟩ := ArtinGaloisNs1918.ideal_val_le_of_prime_spectrum_lem b v
    refine ⟨N * (j + e).toNat, fun y hy => ?_⟩
    rw [hW]
    have hloc : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal →
        ∃ y' z : 𝓞 M, y' ∉ Q ∧ z ∈ Q ^ (N * (j + e).toNat) ∧ ((y : M) - 1) * (y' : M) = (z : M) := by
      intro Q hQ hQp
      have h_step_hyp_55972 := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hy Q) ⟨hQ, hQp⟩
      haveI := hQ.isPrime
      obtain ⟨x, y', hx, hy', hxy, hsub⟩ := (artin_galois_mem_of_ideal_prime_lem_12 Q _ y).mp h_step_hyp_55972
      refine ⟨y', x - y', hy', hsub, ?_⟩
      simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at hxy ⊢
      rw [sub_mul, one_mul, hxy]
    obtain ⟨t, w, ht, hw, h_step_hyp_57022⟩ := ArtinGaloisNs1918.ideal_exists_of_galois_lem v.isMaximal _ _ hloc
    have h_lt_hyp_1256 := hN _ w hw
    intro τ
    have h2 := he _ w h_lt_hyp_1256 τ
    rw [← h_step_hyp_57022, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul] at h2
    have core_arithmetic_eq_lem_1284 : v.valuation K (t : K) = 1 := by
      rw [RingOfIntegers.coe_eq_algebraMap, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact (v.intValuation_eq_one_iff_mem_primeCompl _).mpr ht
    rw [core_arithmetic_eq_lem_1284, one_mul] at h2
    refine h2.trans ?_
    unfold artinGaloisDef_718
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
    omega

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
