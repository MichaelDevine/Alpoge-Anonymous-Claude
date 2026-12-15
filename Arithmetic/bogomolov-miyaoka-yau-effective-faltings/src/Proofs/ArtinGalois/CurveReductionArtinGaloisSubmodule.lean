module
public import Proofs.MatrixLinear.CurveReductionSumEq866
public import Proofs.ArtinGalois.CurveReductionArtinGaloisMemPart5
public import Proofs.ArtinGalois.CurveReductionPrimeSpectrumNe

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace MatrixLinearNs2866

variable {S : MatrixLinearNs2866 F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F}
  {n D B k m N₀ : ℕ}
  {f : Fin m → K}

theorem artin_galois_prop_of_submodule_val_lem_2 (hE : S.PrimeSpectrumInfPlaceStruct E k n D)
    (mvpoly_poly_submodule_exists_lem_6 : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.submodule_eq_lem_8 E k) (hN₀ : N₀ ≠ 0)
    (hN : ∀ s ∈ S.submodule_eq_lem_8 E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {r : F} (hr0 : r ≠ 0) (hr : l.valuation F r < 1) {s : K} (hs : s ∈ E)
    (h : ∀ c ∈ S.prime_spectrum_fld_2 l, ∀ γ : Fin m → ℕ, ∑ a, γ a < n → ∀ i ≤ n * D,
      l.valuation F ((S.frame c).primeSpectrumSubmoduleCoeffDef k f γ i s) ≤ 1) :
    ((n.factorial : F) * (N₀ : F) ^ (n - 1) * r ^ (n - 1)) • s ∈ S.core_arithmetic_mem_lem_4 E k l := by
  set U : F := (n.factorial : F) * (N₀ : F) ^ (n - 1) * r ^ (n - 1) with hU
  have hfE : ∀ a, f a ∈ E := fun a => mvpoly_poly_submodule_exists_lem_6 ▸ Submodule.subset_span ⟨a, rfl⟩
  have h_ne_zero_hyp_128 : (N₀ : F) ≠ 0 := Nat.cast_ne_zero.2 hN₀
  have h_val_hyp_96 : l.valuation F (N₀ : F) ≤ 1 := by simpa using l.valuation_le_one (N₀ : 𝓞 F)
  have key : ∀ t : ℕ, r ^ (t + 1) • U • s ∈ S.core_arithmetic_mem_lem_4 E k l → r ^ t • U • s ∈ S.core_arithmetic_mem_lem_4 E k l := by
    intro t h1
    rw [show r ^ t • U • s = r⁻¹ • r ^ (t + 1) • U • s by
      rw [smul_smul r⁻¹, pow_succ', inv_mul_cancel_left₀ hr0]]
    obtain ⟨val_fld_2826, hint⟩ := complex_analytic_mem_lem_6.1 h1
    obtain ⟨x, hx, hxs⟩ := val_sum_le_of_submodule_lem mvpoly_poly_submodule_exists_lem_6 hf hN h1
    refine complex_analytic_mem_lem_6.2 ⟨E.smul_mem _ val_fld_2826, fun c hc => ?_⟩
    have hu := hint c hc
    rw [map_smul]
    refine Frame.artin_galois_mem_of_val_lem_2 hu hr0 hr.le (hE.degree_le c) fun j hj => ?_
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt (hj.trans_le (hE.degree_le c))
    have hw : (S.frame c).MatrixLinearNs102 D ((S.frame c).triv k s) := hE.isBounded c s hs
    have hg : ∀ a, (S.frame c).MatrixLinearNs102 D ((S.frame c).triv k (f a)) := fun a => hE.isBounded c _ (hfE a)
    have e1 : (S.frame c).triv k (r ^ (t + 1) • U • s) = (r ^ (t + 1) * U) • (S.frame c).triv k s := by
      rw [map_smul, map_smul, smul_smul]
    have hX : (S.frame c).triv k (∑ a, x a • f a) = (N₀ : F) • (S.frame c).triv k (r ^ (t + 1) • U • s) := by
      rw [← hxs, map_smul]
    have h_step_hyp_62182 : (S.frame c).LinearRecurrenceNs ((S.frame c).triv k (∑ a, x a • f a)) := by
      rw [hX]; exact IsIntegral.smul _ (Frame.artin_galois_eq_lem_2256 hu)
    have deriv_coeff_nat_deg_le_lem_6 : (S.frame c).triv k (r ^ (t + 1) • U • s) ^ (j + 1) = (((N₀ : F) ^ j)⁻¹ * (r ^ (t + 1) * U)) •
        ((S.frame c).triv k s * (S.frame c).triv k (∑ a, x a • f a) ^ j) := by
      rw [hX, e1]
      simp only [_root_.smul_pow, mul_smul_comm, smul_smul, ← pow_succ']
      congr 1
      field_simp
      ring
    rw [deriv_coeff_nat_deg_le_lem_6, Frame.artin_galois_eq_lem_860 (IsIntegral.mul hw.1 (IsIntegral.pow h_step_hyp_62182 j)), smul_smul]
    intro i
    rw [Polynomial.coeff_smul, smul_eq_mul]
    have hfac : ((j + q + 1).factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hc' : (((j + q + 1).factorial : F) * r ^ (j + q + 1))⁻¹ * (((N₀ : F) ^ j)⁻¹ * (r ^ (t + 1) * U)) =
        r ^ t * (N₀ : F) ^ q := by
      rw [hU, show j + q + 1 - 1 = j + q by omega]
      field_simp
      ring
    rw [hc', map_mul, map_mul, map_pow, map_pow]
    refine mul_le_one' (mul_le_one' (pow_le_one' hr.le _) (pow_le_one' h_val_hyp_96 _)) ?_
    obtain ⟨γ, hγ, h_step_hyp_40776⟩ := Frame.prod_prop_of_coeff_sum_lem (fun a => (hg a).1) hw.1 x j i
    rw [h_step_hyp_40776]
    refine Valuation.map_sum_le _ fun τ _ => ?_
    rw [map_mul, map_prod]
    refine mul_le_one' (Finset.prod_le_one fun b _ => hx _) ?_
    by_cases hi : i ≤ (j + q + 1) * D
    · exact h c hc (γ τ) (by rw [hγ τ]; omega) i hi
    · rw [Frame.matrix_linear_eq_zero_of_sum_lem_2 (n := j + q + 1) hg hw (by rw [hγ τ]; omega) (not_le.1 hi), map_zero]
      exact zero_le
  obtain ⟨t, ht⟩ := artin_galois_mem_of_submodule_val_lem_2 mvpoly_poly_submodule_exists_lem_6 hf hr (E.smul_mem U hs)
  induction t with
  | zero => simpa using ht
  | succ t ih => exact ih (key t ht)

end MatrixLinearNs2866

end Arithmetic2.CurveReduction
