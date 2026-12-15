module
public import Proofs.WittSubspace.Subspace2WittSubspace726
public import Proofs.WittSubspace.Subspace2InfPlaceAbsPart2
public import Proofs.WittSubspace.WittSubspaceNs58IdealEq160

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

private lemma witt_subspace_iff_of_fin_place_prime_lem (v : FinitePlace ℚ) :
    ∃ p : ℕ, p.Prime ∧ ∀ k : ℤ, v (k : ℚ) = 1 ↔ ¬ (p : ℤ) ∣ k := by
  obtain ⟨e, he⟩ := Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58.prime_spectrum_fin_place_ideal_eq_lem_6
  refine ⟨e v, (e v).2, fun k => ?_⟩
  have := Fact.mk (e v).2
  rw [(he v).2]
  simp only [Arithmetic2.V.MatrixLinearNs1664.padicNormAbsPrimeDef, Option.elim_some]
  rw [← Rat.cast_one (α := ℝ), Rat.cast_inj, padicNorm.int_eq_one_iff]

private lemma witt_subspace_eq_of_fin_place_lem_50 {n : ℕ} (v : FinitePlace ℚ) (a : Fin (n + 1) → ℤ)
    (hg : Finset.univ.gcd a = 1) : finiteNorm v (fun i => (a i : ℚ)) = 1 := by
  obtain ⟨p, hp, core_arithmetic_eq_lem_15176⟩ := witt_subspace_iff_of_fin_place_prime_lem v
  obtain ⟨i₀, hi₀⟩ : ∃ i, v (a i : ℚ) = 1 := by
    by_contra h
    simp only [not_exists] at h
    have hdvd : (p : ℤ) ∣ Finset.univ.gcd a :=
      Finset.dvd_gcd fun i _ => not_not.1 fun hn => h i ((core_arithmetic_eq_lem_15176 _).2 hn)
    rw [hg] at hdvd
    have h1 : p ∣ 1 := by exact_mod_cast hdvd
    exact hp.not_dvd_one h1
  apply le_antisymm
  · exact ciSup_le fun i => witt_subspace_le_of_fin_place_lem_24 v (a i)
  · have h := le_ciSup (Set.finite_range fun i => v (a i : ℚ)).bddAbove i₀
    rw [hi₀] at h
    exact h

private lemma prime_dvd_of_fin_place_lem (m : ℕ) (hm0 : m ≠ 0) :
    ∃ T : Finset (FinitePlace ℚ), finPlaceIdealNormIdealDef_4 T = (prodDef_30 m : ℝ) ∧
      ∀ v : FinitePlace ℚ, v ∉ T → ∀ k : ℤ,
        (∀ p : ℕ, p.Prime → p ∣ k.natAbs → p ∣ m) → v (k : ℚ) = 1 := by
  obtain ⟨e, he⟩ := Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58.prime_spectrum_fin_place_ideal_eq_lem_6
  let f : {p // p ∈ m.primeFactors} ↪ FinitePlace ℚ :=
    ⟨fun p => e.symm ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩,
      fun p q h => Subtype.ext (congrArg (fun r : Nat.Primes => (r : ℕ)) (e.symm.injective h))⟩
  refine ⟨m.primeFactors.attach.map f, ?_, ?_⟩
  · unfold finPlaceIdealNormIdealDef_4 prodDef_30
    rw [Finset.prod_map, Nat.cast_prod, ← Finset.prod_attach m.primeFactors]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [(he _).1]
    exact congrArg (fun r : Nat.Primes => ((r : ℕ) : ℝ)) (e.apply_symm_apply _)
  · intro v core_arithmetic_eq_lem_15176 k log_height_le_lem_26
    have hp : (e v : ℕ).Prime := (e v).2
    have := Fact.mk hp
    rw [(he v).2]
    simp only [Arithmetic2.V.MatrixLinearNs1664.padicNormAbsPrimeDef, Option.elim_some]
    have hnd : ¬ ((e v : ℕ) : ℤ) ∣ k := by
      intro h
      apply core_arithmetic_eq_lem_15176
      have hn : (e v : ℕ) ∣ m := log_height_le_lem_26 _ hp (Int.natCast_dvd.1 h)
      exact Finset.mem_map.2 ⟨⟨e v, Nat.mem_primeFactors.2 ⟨hp, hn, hm0⟩⟩,
        Finset.mem_attach _ _, e.symm_apply_eq.2 rfl⟩
    rw [(padicNorm.int_eq_one_iff k).2 hnd]
    simp

private lemma ideal_norm_ideal_le_of_fin_place_lem_24 (v : FinitePlace ℚ) :
    0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)

theorem prod_ne_zero_lem_28 : IsLogAbsProdNeZeroPred := by
  intro n a hg ha0
  have hm0 : (∏ j, (a j).natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => Int.natAbs_ne_zero.2 (ha0 j)
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · have hw : ∀ w : InfinitePlace ℚ, infiniteNorm w (fun i => (a i : ℚ)) ^ w.mult = absDef_380 a := fun w => by
      rw [inf_place_sum_le_lem_4, pow_one, witt_subspace_eq_of_inf_place_lem_32]
    unfold affineHeight relativeLogHeight
    rw [finprod_congr fun v => witt_subspace_eq_of_fin_place_lem_50 v a hg, finprod_one, mul_one,
      Finset.prod_congr rfl fun w _ => hw w, Finset.prod_const, Finset.card_univ,
      inf_place_card_eq_lem, pow_one, Module.finrank_self, Nat.cast_one, div_one]
  · obtain ⟨T, hT, hout⟩ := prime_dvd_of_fin_place_lem _ hm0
    have matrix_linear_le_lem_796 : ∀ v : FinitePlace ℚ, v ∉ T → ∀ j, v (a j : ℚ) = 1 := fun v core_arithmetic_eq_lem_15176 j =>
      hout v core_arithmetic_eq_lem_15176 (a j) fun p _ h =>
        h.trans (Finset.dvd_prod_of_mem (fun j => (a j).natAbs) (Finset.mem_univ j))
    have hsupp : Function.support (fun v : FinitePlace ℚ =>
        if ∃ i j, v (a i : ℚ) ≠ v (a j : ℚ) then
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ⊆ ↑T := by
      intro v core_arithmetic_eq_lem_15176
      by_contra h_step_hyp_43026
      apply core_arithmetic_eq_lem_15176
      refine ite_eq_right_iff.2 fun h => absurd h ?_
      simp only [not_exists, not_not]
      intro i j
      rw [matrix_linear_le_lem_796 v h_step_hyp_43026 i, matrix_linear_le_lem_796 v h_step_hyp_43026 j]
    unfold IsFinPlaceIdealNormIdealExistsPred4
    rw [Module.finrank_self, Nat.cast_one, div_one, finsum_eq_sum_of_support_subset _ hsupp]
    calc _ ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
          Finset.sum_le_sum fun v _ => by
            split_ifs
            exacts [le_rfl, ideal_norm_ideal_le_of_fin_place_lem_24 v]
      _ = Real.log (finPlaceIdealNormIdealDef_4 T) := by
          unfold finPlaceIdealNormIdealDef_4
          rw [Real.log_prod]
          intro v _
          exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)).ne'
      _ = Real.log (prodDef_30 (∏ j, (a j).natAbs)) := by rw [hT]
  · have h : 0 < prodDef_30 (∏ j, (a j).natAbs) :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact_mod_cast h
  · exact le_ciSup (Finite.bddAbove_range fun i => |(a i : ℝ)|) i

end Arithmetic2.Roth.Subspace2
