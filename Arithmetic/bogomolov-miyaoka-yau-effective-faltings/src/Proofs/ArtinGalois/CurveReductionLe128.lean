module
public import Proofs.MatrixLinear.CurveReductionSumEq866
public import Proofs.ArtinGalois.CurveReductionArtinGaloisMemPart5
public import Proofs.ArtinGalois.CurveReductionCoeffNormSum

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace MatrixLinearNs2866

variable {S : MatrixLinearNs2866 F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F}
  {n D B k m N₀ : ℕ}
  {b : Fin m → K}

private theorem val_le_lem_128 (N : ℕ) : l.valuation F (N : F) ≤ 1 := by
  simpa using l.valuation_le_one (N : 𝓞 F)

theorem artin_galois_mem_of_coeff_val_lem (hE : S.PrimeSpectrumInfPlaceStruct E k n D) {s : K} (hs : s ∈ E) {N : ℕ}
    (h : ∀ c j i, j < n →
      l.valuation F (N * ((S.frame c).artinGaloisDef_116 ((S.frame c).triv k s ^ (j + 1))).coeff i) ≤ 1) :
    ((n.factorial * N : ℕ) : F) • s ∈ S.core_arithmetic_mem_lem_4 E k l := by
  refine complex_analytic_mem_lem_6.2 ⟨E.smul_mem _ hs, fun c _ => ?_⟩
  have hu := (hE.isBounded c s hs).1
  have hf : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [map_smul]
  refine Frame.artin_galois_mem_lem_820 (IsIntegral.smul _ hu) (hE.degree_le c) fun j hj i => ?_
  have key : ∀ x : F, (n.factorial : F)⁻¹ * (((n.factorial * N : ℕ) : F) ^ (j + 1) * x) =
      ((n.factorial * N : ℕ) : F) ^ j * (N * x) := fun x => by push_cast; field_simp; ring
  rw [_root_.smul_pow, Frame.artin_galois_eq_lem_860 (hu.pow _), coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul, key,
    map_mul, map_pow]
  exact mul_le_one' (pow_le_one' (val_le_lem_128 _) _) (h c j i (hj.trans_le (hE.degree_le c)))

theorem artin_galois_le_of_coeff_lem_4 [Finite Φ] (hE : S.PrimeSpectrumInfPlaceStruct E k n D) {s : K} (hs : s ∈ E) {A : ℝ}
    (h : ∀ c j i, j < n → v (((S.frame c).artinGaloisDef_116 ((S.frame c).triv k s ^ (j + 1))).coeff i) ≤ A) :
    S.norm B k v s ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * A)) := by
  obtain ⟨c, hc, heq⟩ := artin_galois_exists_lem_14 (S := S) (B := B) (k := k) (v := v) s
  rw [heq]
  exact Frame.artin_galois_le_of_coeff_lem_16 (hE.isBounded c s hs) (hE.degree_le c)
    fun j hj i => h c j i (hj.trans_le (hE.degree_le c))

theorem val_le_of_sum_lem_4 {N : ℕ} (hb : ∀ a, (N : F) • b a ∈ S.core_arithmetic_mem_lem_4 E k l) {c : Φ}
    (hc : c ∈ S.prime_spectrum_fld_2 l) {s : K} (hs : s ∈ S.core_arithmetic_mem_lem_4 E k l) (hN : N ≠ 0) {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n)
    (i : ℕ) : l.valuation F ((N : F) ^ (n - 1) * (S.frame c).primeSpectrumSubmoduleCoeffDef k b γ i s) ≤ 1 := by
  classical
  have mvpoly_poly_supp_mem_lem_114 := (complex_analytic_mem_lem_6.1 hs).2 c hc
  have hN' : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hy : ∀ a, (N : F) • (S.frame c).triv k (b a) ∈ (S.frame c).valPrimeDef l := fun a => by
    rw [← map_smul]; exact (complex_analytic_mem_lem_6.1 (hb a)).2 c hc
  have hxi : (S.frame c).triv k s * ∏ a, ((N : F) • (S.frame c).triv k (b a)) ^ γ a ∈ (S.frame c).valPrimeDef l :=
    mul_mem mvpoly_poly_supp_mem_lem_114 (prod_mem fun a _ => pow_mem (hy a) _)
  have hxw : (S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a =
      ((N : F) ^ ∑ a, γ a)⁻¹ • ((S.frame c).triv k s * ∏ a, ((N : F) • (S.frame c).triv k (b a)) ^ γ a) := by
    rw [eq_inv_smul_iff₀ (pow_ne_zero _ hN')]
    simp only [Algebra.smul_def, map_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  rw [Frame.primeSpectrumSubmoduleCoeffDef, hxw, Frame.artin_galois_eq_lem_860 (Frame.artin_galois_eq_lem_2256 hxi), coeff_smul, smul_eq_mul,
    ← mul_assoc, ← pow_sub₀ _ hN' (by omega : ∑ a, γ a ≤ n - 1), map_mul, map_pow]
  exact mul_le_one' (pow_le_one' (val_le_lem_128 _) _) (Frame.artin_galois_eq_lem_9058 hxi i)

theorem artin_galois_le_of_sum_lem_24 [Finite Φ] (hE : S.PrimeSpectrumInfPlaceStruct E k n D) (hB : n * D ≤ B) (h_eq_hyp_6258 : ∀ a, b a ∈ E) {A : ℝ}
    (hA : 1 ≤ A) (hb : ∀ a, S.norm B k v (b a) ≤ A) {c : Φ} (hc : c ∈ S.inf_place_fld_4 v) {s : K} (hs : s ∈ E)
    {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n) (i : ℕ) :
    v ((S.frame c).primeSpectrumSubmoduleCoeffDef k b γ i s) ≤ IsCoeffNormSumLePred B * n * A ^ (n - 1) * S.norm B k v s := by
  classical
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ a, (S.frame c).MatrixLinearNs102 D ((S.frame c).triv k (b a)) := fun a => hE.isBounded c _ (h_eq_hyp_6258 a)
  have hu : (S.frame c).MatrixLinearNs102 B ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a) :=
    ((hE.isBounded c s hs).mul (Frame.sum_prod_prop_lem_2 supp_coeff_le_of_mvpoly_poly_lem_80 γ)).mono
      (by nlinarith [Nat.mul_le_mul_right D (show ∑ a, γ a + 1 ≤ n by omega)])
  have mvpoly_poly_tot_deg_le_lem_206 : (S.frame c).matrixMatrixDef_2 v B (∏ a, (S.frame c).triv k (b a) ^ γ a) ≤ A ^ (n - 1) := by
    refine (Frame.prod_le_lem_48 _ _).trans ?_
    calc ∏ a, (S.frame c).matrixMatrixDef_2 v B ((S.frame c).triv k (b a) ^ γ a) ≤ ∏ a, A ^ γ a := by
          refine Finset.prod_le_prod₀ (fun a _ => Frame.artin_galois_le_lem_22 _) fun a _ => ?_
          rw [Frame.artin_galois_eq_lem_4876]
          exact pow_le_pow_left₀ (Frame.artin_galois_le_lem_22 _) ((artin_galois_le_lem_498 hc _).trans (hb a)) _
      _ = A ^ ∑ a, γ a := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ A ^ (n - 1) := pow_le_pow_right₀ hA (by omega)
  have hsup : (S.frame c).matrixMatrixDef_2 v B ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a) ≤
      S.norm B k v s * A ^ (n - 1) :=
    (Frame.artin_galois_le_lem_2718 _ _).trans
      (mul_le_mul (artin_galois_le_lem_498 hc s) mvpoly_poly_tot_deg_le_lem_206 (Frame.artin_galois_le_lem_22 _) (abs_iff_lem s))
  have h0 : 0 ≤ IsCoeffNormSumLePred B := zero_le_one.trans (coeff_nat_deg_norm_le_lem_2 B)
  have IsPolyCoeffNatDegLePred6 : ((S.frame c).degree_2 : ℝ) ≤ n := by exact_mod_cast hE.degree_le c
  refine (hu.coeff_le_lem_98 i).trans ?_
  calc IsCoeffNormSumLePred B * (S.frame c).degree_2 * (S.frame c).matrixMatrixDef_2 v B
        ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a)
      ≤ IsCoeffNormSumLePred B * n * (S.norm B k v s * A ^ (n - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left IsPolyCoeffNatDegLePred6 h0) hsup (Frame.artin_galois_le_lem_22 _)
          (mul_nonneg h0 (Nat.cast_nonneg _))
    _ = _ := by ring

end MatrixLinearNs2866

end Arithmetic2.CurveReduction
