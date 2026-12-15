module
public import Proofs.AbelianHeights.CorollariesZmodNeZero
public import Proofs.ArtinGalois.CorollariesGaloisEq18
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart28

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem abelian_heights_eq_lem_2696 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valPrimeSpectrumDef_6 v (x * y) = valPrimeSpectrumDef_6 v x + valPrimeSpectrumDef_6 v y := by
  simp only [valPrimeSpectrumDef_6, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem abelian_heights_eq_lem_2252 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : valPrimeSpectrumDef_6 v (x ^ n) = n * valPrimeSpectrumDef_6 v x := by
  simp only [valPrimeSpectrumDef_6, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private theorem sum_prod_mem_of_prime_spectrum_lem {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, f i ≠ 0) : valPrimeSpectrumDef_6 v (∏ i ∈ s, f i) = ∑ i ∈ s, valPrimeSpectrumDef_6 v (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [valPrimeSpectrumDef_6]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons,
      abelian_heights_eq_lem_2696 v (hf a (Finset.mem_cons_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

open Classical in
private theorem abelian_heights_mem_of_prime_zmod_lem_12 {F : Type} [Field F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (he : IsInjZmodEqZeroPred W p e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, schemesCurvesDef_452 W σ (e a) = e (c • a)) (c : Option (ZMod p)) :
    addOrderOf (e (IsAbsZmodPropPred12 p c)) = p ∧
      ∀ σ, schemesCurvesDef_452 W σ (e (IsAbsZmodPropPred12 p c)) ∈ AddSubgroup.zmultiples (e (IsAbsZmodPropPred12 p c)) := by
  refine ⟨addOrderOf_eq_prime ?_ ?_, fun σ => ?_⟩
  · rw [← map_nsmul]
    have h : p • IsAbsZmodPropPred12 p c = 0 := by
      ext i
      simp
    rw [h, map_zero]
  · intro h
    have h0 : IsAbsZmodPropPred12 p c = 0 := he.1 (h.trans (map_zero e).symm)
    cases c with
    | none => simpa [IsAbsZmodPropPred12] using congrFun h0 1
    | some t => simpa [IsAbsZmodPropPred12] using congrFun h0 0
  · obtain ⟨c', hc'⟩ := hs σ
    rw [hc', ← ZMod.natCast_zmod_val c', Nat.cast_smul_eq_nsmul, map_nsmul]
    exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _
open Classical in
theorem prime_spectrum_sum_eq_of_prime_zmod_lem (h_step_hyp_44922 : PrimeProdZmodStruct) {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (he : IsInjZmodEqZeroPred W p e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, schemesCurvesDef_452 W σ (e a) = e (c • a)) :
    ∃ ρ : Option (ZMod p) → F, (∀ c, algebraMap F (AlgebraicClosure F) (ρ c) =
      abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p (e (IsAbsZmodPropPred12 p c))) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), ∑ c, valPrimeSpectrumDef_6 v (ρ c) = -12 * valPrimeSpectrumDef_6 v (p : F) := by
  have hpp : p.Prime := Fact.out
  choose ρ hρ using fun c => galois_eq_lem_18 abelian_heights_eq_lem_3224 abelian_heights_eq_lem_324 F W p
    _ hpp (abelian_heights_mem_of_prime_zmod_lem_12 W p e he hs c).1 (abelian_heights_mem_of_prime_zmod_lem_12 W p e he hs c).2
  refine ⟨ρ, hρ, fun v => ?_⟩
  have mvpoly_poly_tot_deg_le_lem_206 := zmod_eq_of_prime_prod_lem h_step_hyp_44922 W p hΔ hp e he
  simp only [← hρ] at mvpoly_poly_tot_deg_le_lem_206
  have hF : (p : F) ^ (12 * (p - 1)) * ∏ c, ρ c ^ (p - 1) = 1 := by
    apply (algebraMap F (AlgebraicClosure F)).injective
    rw [map_mul, map_pow, map_natCast, map_prod, map_one]
    simpa only [map_pow] using mvpoly_poly_tot_deg_le_lem_206
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  have hP : ∏ c, ρ c ^ (p - 1) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hF
    exact zero_ne_one hF
  have coeff_ne_zero_of_val_lem : ∀ c, ρ c ^ (p - 1) ≠ 0 := fun c => Finset.prod_ne_zero_iff.mp hP c (Finset.mem_univ _)
  have h_step_hyp_30152 := congrArg (valPrimeSpectrumDef_6 v) hF
  rw [abelian_heights_eq_lem_2696 v (pow_ne_zero _ hp0) hP, abelian_heights_eq_lem_2252,
    sum_prod_mem_of_prime_spectrum_lem v _ _ fun c _ => coeff_ne_zero_of_val_lem c] at h_step_hyp_30152
  simp only [abelian_heights_eq_lem_2252, ← Finset.mul_sum] at h_step_hyp_30152
  have h1 : ((p - 1 : ℕ) : ℤ) ≠ 0 := by have := hpp.two_le; omega
  have h2 : ((p - 1 : ℕ) : ℤ) * (12 * valPrimeSpectrumDef_6 v (p : F) + ∑ c, valPrimeSpectrumDef_6 v (ρ c)) = 0 := by
    have h3 : valPrimeSpectrumDef_6 v (1 : F) = 0 := by simp [valPrimeSpectrumDef_6]
    rw [h3] at h_step_hyp_30152
    rw [← h_step_hyp_30152]
    push_cast
    ring
  have h4 := (mul_eq_zero.mp h2).resolve_left h1
  linarith

end Corollaries
