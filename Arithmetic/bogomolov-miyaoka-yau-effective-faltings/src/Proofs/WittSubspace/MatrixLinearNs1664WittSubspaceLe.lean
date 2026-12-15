import Proofs.WittSubspace.MatrixLinearNs1664ProdEqNat

noncomputable section

open NumberField Module Polynomial

namespace Arithmetic2.MilnorWood.MatrixLinearNs1664
open MatrixLinearNs110

namespace WittSubspaceNs990

variable {F : Type} [Field F] [NumberField F]

theorem witt_subspace_le_of_fin_place_lem_68 (w : FinitePlace F) (x : 𝓞 F) : w (algebraMap (𝓞 F) F x) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (R := 𝓞 F) (K := F) (v := w.maximalIdeal) x

theorem fin_place_finrank_ne_of_abs_lem (m : ℕ) (hm : 0 < m) (hS : {w : FinitePlace F | w m ≠ 1}.Finite) :
    primeSum {w : FinitePlace F | w m ≠ 1} ≤ finrank ℚ F * Real.log m := by
  have hdvd : ∏ w ∈ hS.toFinset, w.maximalIdeal.asIdeal ∣ Ideal.span {(m : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime (fun v _ w _ h => ?_) fun w hw => ?_
    · exact IsDedekindDomain.HeightOneSpectrum.isCoprime_of_ne _ _ (FinitePlace.maximalIdeal_injective.ne h)
    · rw [Ideal.dvd_span_singleton]
      by_contra h
      have h1 := (FinitePlace.norm_eq_one_iff_notMem (R := 𝓞 F) (K := F) (v := w.maximalIdeal) _).mpr h
      rw [FinitePlace.norm_embedding_eq, map_natCast] at h1
      exact (hS.mem_toFinset.mp hw) h1
  have hnorm := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hnorm
  have hle := Nat.le_of_dvd (pow_pos hm _) hnorm
  have coeff_ne_zero_of_val_lem : ∀ w : FinitePlace F, (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≠ 0 := fun w => by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  rw [primeSum, finsum_mem_eq_finite_toFinset_sum _ hS, ← Real.log_prod fun w _ => coeff_ne_zero_of_val_lem w, ← Real.log_pow]
  refine Real.log_le_log (Finset.prod_pos fun w _ => (Nat.cast_nonneg _).lt_of_ne' (coeff_ne_zero_of_val_lem w)) ?_
  exact_mod_cast hle

end WittSubspaceNs990

theorem discr_exists_lem : IsWittSubspaceEqPred1054 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 discr n F _ _ u m hn hm hu h
  obtain ⟨u, rfl⟩ : ∃ x : 𝓞 F, algebraMap (𝓞 F) F x = u := ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨hmonic, -, h_step_hyp_6262, -⟩ := discr n F (algebraMap (𝓞 F) F u) hn
  have hS : {w : FinitePlace F | w m ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) (Nat.cast_ne_zero.mpr hm.ne')
  have hsub : {w | ¬ ArtinGaloisNs3078 (mvpolyPolyAbsDef n (algebraMap (𝓞 F) F u)) w} ⊆ {w : FinitePlace F | w m ≠ 1} := by
    intro w hw h1
    refine hw ⟨1, 0, 1, mvpolyPolyAbsDef n (algebraMap (𝓞 F) F u), one_ne_zero, by simp, hmonic, fun i => ?_, ?_⟩
    · rw [← artin_galois_eq_lem_2092, coeff_map]
      exact WittSubspaceNs990.witt_subspace_le_of_fin_place_lem_68 w _
    · have h2 := h w h1
      rw [map_mul] at h2
      have hn1 : w n ≤ 1 := by simpa using WittSubspaceNs990.witt_subspace_le_of_fin_place_lem_68 w n
      have core_arithmetic_eq_lem_3242 : w (algebraMap (𝓞 F) F u ^ (n + 1) - (n + 1) ^ (n + 1)) ≤ 1 := by
        simpa using WittSubspaceNs990.witt_subspace_le_of_fin_place_lem_68 w (u ^ (n + 1) - (n + 1) ^ (n + 1))
      have hn2 : w n = 1 := hn1.antisymm (by nlinarith [apply_nonneg w (n : F)])
      rw [hn2, one_mul] at h2
      have h3 := congrArg w h_step_hyp_6262
      rw [map_pow, map_pow, map_mul, map_pow, hn2, h2, one_pow, one_mul, one_pow] at h3
      exact (pow_eq_one_iff_of_nonneg (apply_nonneg w _) two_ne_zero).mp h3
  exact ⟨hS.subset hsub, ((witt_subspace_eq_of_mvpoly_poly_lem_350.1 F _ _).2 hS hsub).trans (WittSubspaceNs990.fin_place_finrank_ne_of_abs_lem m hm hS)⟩

end Arithmetic2.MilnorWood.MatrixLinearNs1664
