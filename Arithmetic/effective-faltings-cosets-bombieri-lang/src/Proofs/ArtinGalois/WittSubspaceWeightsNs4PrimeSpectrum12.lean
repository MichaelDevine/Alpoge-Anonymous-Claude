module
public import Proofs.ArtinGalois.WittSubspaceWeightsNs4GaloisStruct26
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
open NumberField IsDedekindDomain Arithmetic2.WittSubspaceWeightNs10.Core

section
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L))

abbrev primeSpectrumDef_12 : Subgroup (L ≃ₐ[ℚ] L) := w.asIdeal.inertia (L ≃ₐ[ℚ] L)

abbrev artin_galois_eq_lem_9026 : IntermediateField ℚ L := FixedPoints.intermediateField (primeSpectrumDef_12 w)

instance : IsGaloisGroup (primeSpectrumDef_12 w) (𝓞 (artin_galois_eq_lem_9026 w)) (𝓞 L) :=
  IsGaloisGroup.of_isFractionRing (primeSpectrumDef_12 w) (𝓞 (artin_galois_eq_lem_9026 w)) (𝓞 L) (artin_galois_eq_lem_9026 w) L

def primeSpectrumDef_26 (A : Type) [CommRing A] [IsDomain A] [Algebra A (𝓞 L)] [Algebra.IsIntegral A (𝓞 L)] :
    HeightOneSpectrum A where
  asIdeal := w.asIdeal.under A
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot A w.ne_bot

instance (A : Type) [CommRing A] [IsDomain A] [Algebra A (𝓞 L)] [Algebra.IsIntegral A (𝓞 L)] :
    w.asIdeal.LiesOver (primeSpectrumDef_26 w A).asIdeal := ⟨rfl⟩

theorem artin_galois_eq_lem_7116 (g : L ≃ₐ[ℚ] L) (hg : g ∈ primeSpectrumDef_12 w) : IsCoreArithmeticLePred428 w g := by
  intro y hy
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (K := L) (v := w) y hy
  have hd : (d : 𝓞 L) ∉ w.asIdeal := d.prop
  have hgd : g • (d : 𝓞 L) ∉ w.asIdeal := fun h => hd (by
    simpa using sub_mem h (hg (d : 𝓞 L)))
  have h1 : g y * g (algebraMap (𝓞 L) L d) = g (algebraMap (𝓞 L) L n) := by rw [← map_mul, hnd]
  have key : (g y - y) * algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L)) =
      algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d)) := by
    have e1 : algebraMap (𝓞 L) L (g • (d : 𝓞 L)) = g (algebraMap (𝓞 L) L d) := rfl
    have e2 : algebraMap (𝓞 L) L (g • n) = g (algebraMap (𝓞 L) L n) := rfl
    simp only [map_mul, map_sub, e1, e2]
    linear_combination (algebraMap (𝓞 L) L d) * h1 - g (algebraMap (𝓞 L) L d) * hnd
  have core_arithmetic_eq_lem_15176 : w.valuation L (algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L))) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr
      fun h => (w.isPrime.mem_or_mem h).elim hd hgd
  have hlt : w.valuation L (algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w
    ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))).mpr
    (sub_mem (Ideal.mul_mem_right _ _ (hg n)) (Ideal.mul_mem_left _ _ (hg (d : 𝓞 L))))
  rw [← key, map_mul, core_arithmetic_eq_lem_15176, mul_one] at hlt
  exact hlt

theorem artin_galois_eq_lem_9006 {A K : Type} [CommRing A] [IsDedekindDomain A] [Algebra A (𝓞 L)]
    [Module.IsTorsionFree A (𝓞 L)] [Field K] [Algebra K L] [Algebra A K] [IsFractionRing A K]
    [Algebra A L] [IsScalarTower A K L] [IsScalarTower A (𝓞 L) L] (v : HeightOneSpectrum A)
    [w.asIdeal.LiesOver v.asIdeal] (x : K) :
    nat_deg_exists_lem w (algebraMap K L x) =
      (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * -WithZero.log (v.valuation K x) := by
  rw [nat_deg_exists_lem, ← HeightOneSpectrum.valuation_liesOver L v w x, WithZero.log_pow, nsmul_eq_mul]
  ring

theorem ideal_eq_lem_258 (q : ℕ) (h : Over w q) : w.asIdeal.under ℤ = Ideal.span {(q : ℤ)} := by
  haveI := Fact.mk h.1
  refine ((Int.ideal_span_isMaximal_of_prime q).eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
  exact h.2

theorem ideal_eq_lem_384 (q : ℕ) (h : Over w q) :
    nat_deg_exists_lem w (q : L) = ((primeSpectrumDef_26 w ℤ).asIdeal.ramificationIdx' w.asIdeal : ℤ) := by
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast h.1.ne_zero
  have zmodDef_48 : (primeSpectrumDef_26 w ℤ).valuation ℚ (q : ℚ) = WithZero.exp (-1 : ℤ) := by
    rw [show (q : ℚ) = algebraMap ℤ ℚ (q : ℤ) by simp, HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_singleton _ hq (ideal_eq_lem_258 w q h)
  have := artin_galois_eq_lem_9006 w (primeSpectrumDef_26 w ℤ) (q : ℚ)
  rw [map_natCast, zmodDef_48, WithZero.log_exp] at this
  rw [this]
  ring

theorem ideal_card_eq_lem_4 :
    ((primeSpectrumDef_26 w ℤ).asIdeal.ramificationIdx' w.asIdeal : ℕ) = Nat.card (primeSpectrumDef_12 w) := by
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (primeSpectrumDef_26 w ℤ).asIdeal w.asIdeal (primeSpectrumDef_26 w ℤ).ne_bot,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (primeSpectrumDef_26 w ℤ).asIdeal w.asIdeal (L ≃ₐ[ℚ] L),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[ℚ] L) (primeSpectrumDef_26 w ℤ).asIdeal w.asIdeal]

theorem ideal_card_eq_lem :
    ((primeSpectrumDef_26 w (𝓞 (artin_galois_eq_lem_9026 w))).asIdeal.ramificationIdx' w.asIdeal : ℕ) =
      Nat.card (primeSpectrumDef_12 w) := by
  have htop : w.asIdeal.inertia (primeSpectrumDef_12 w) = ⊤ :=
    (Subgroup.eq_top_iff' _).mpr fun h x => h.2 x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (primeSpectrumDef_26 w (𝓞 (artin_galois_eq_lem_9026 w))).asIdeal w.asIdeal
      (primeSpectrumDef_26 w _).ne_bot,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (primeSpectrumDef_26 w (𝓞 (artin_galois_eq_lem_9026 w))).asIdeal
      w.asIdeal (primeSpectrumDef_12 w),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := primeSpectrumDef_12 w)
      (primeSpectrumDef_26 w (𝓞 (artin_galois_eq_lem_9026 w))).asIdeal w.asIdeal, htop, Subgroup.card_top]

end

theorem artin_galois_mem_lem_842 : GaloisStruct26 := by
  intro L _ _ _ w q y val_fld_1804 hfix
  have h_submodule_mem_hyp_62 : y ∈ artin_galois_eq_lem_9026 w := fun g => hfix g (artin_galois_eq_lem_7116 w g g.2)
  let x : artin_galois_eq_lem_9026 w := ⟨y, h_submodule_mem_hyp_62⟩
  let v := primeSpectrumDef_26 w (𝓞 (artin_galois_eq_lem_9026 w))
  have h1 := artin_galois_eq_lem_9006 w v x
  have h2 := ideal_eq_lem_384 w q val_fld_1804
  rw [ideal_card_eq_lem_4, ← ideal_card_eq_lem] at h2
  have coeff_ne_zero_of_val_lem : ((v.asIdeal.ramificationIdx' w.asIdeal : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  refine ⟨-WithZero.log (v.valuation (artin_galois_eq_lem_9026 w) x), ?_⟩
  have hy : algebraMap (artin_galois_eq_lem_9026 w) L x = y := rfl
  rw [matrix_linear_eventually_lem_124, ← hy, h1, h2, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ coeff_ne_zero_of_val_lem]

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
