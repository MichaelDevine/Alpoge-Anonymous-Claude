module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisSubmodule
public import Proofs.WittSubspace.CurveReductionMatrixExistsLinPart2
public import Proofs.ArtinGalois.CurveReductionArtinGaloisMem

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace MatrixLinearNs2866

variable {S : MatrixLinearNs2866 F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)}
  {n D k m N₀ : ℕ} {f : Fin m → K}

omit [NumberField F] in
private theorem submodule_sum_mem_lem_12 (mvpoly_poly_submodule_exists_lem_6 : Submodule.span F (Set.range f) = E) (a : Fin m) : f a ∈ E :=
  mvpoly_poly_submodule_exists_lem_6 ▸ Submodule.subset_span ⟨a, rfl⟩

omit [NumberField F] in
private theorem sum_mem_of_submodule_lem_14 (mvpoly_poly_submodule_exists_lem_6 : Submodule.span F (Set.range f) = E) (x : Fin m → F) :
    ∑ a, x a • f a ∈ E :=
  Submodule.sum_mem _ fun a _ => E.smul_mem _ (submodule_sum_mem_lem_12 mvpoly_poly_submodule_exists_lem_6 a)

private theorem val_le_of_lin_indep_submodule_lem (hli : LinearIndependent F f)
    (mvpoly_poly_submodule_exists_lem_6 : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.submodule_eq_lem_8 E k)
    (hN : ∀ s ∈ S.submodule_eq_lem_8 E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {x : Fin m → F} (hs : ∑ a, x a • f a ∈ S.core_arithmetic_mem_lem_4 E k l) (a : Fin m) :
    l.valuation F (N₀ * x a) ≤ 1 := by
  obtain ⟨c, hc, he⟩ := val_sum_le_of_submodule_lem mvpoly_poly_submodule_exists_lem_6 hf hN hs
  have h0 : ∑ b, ((N₀ : F) * x b - c b) • f b = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, he, sub_self]
  rw [sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 a)]
  exact hc a

theorem matrix_sum_exists_of_lin_indep_submodule_lem [Finite Φ] (hE : S.PrimeSpectrumInfPlaceStruct E k n D) (hli : LinearIndependent F f)
    (mvpoly_poly_submodule_exists_lem_6 : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.submodule_eq_lem_8 E k) (hN₀ : N₀ ≠ 0)
    (hN : ∀ s ∈ S.submodule_eq_lem_8 E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {r : F} (hr0 : r ≠ 0) (hr : l.valuation F r < 1) :
    ∃ (c : Fin m → Φ) (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F),
      (∀ e, c e ∈ S.prime_spectrum_fld_2 l ∧ ∑ a, γ e a < n ∧ i e ≤ n * D) ∧
      M * (Matrix.of fun e a => (S.frame (c e)).primeSpectrumSubmoduleCoeffDef k f (γ e) (i e) (f a)) = 1 ∧
      ∀ a e, l.valuation F (n.factorial * (N₀ : F) ^ n * r ^ (n - 1) * M a e) ≤ 1 := by
  have hfE := submodule_sum_mem_lem_12 mvpoly_poly_submodule_exists_lem_6
  have hreg : ∀ c a, (S.frame c).LinearRecurrenceNs ((S.frame c).triv k (f a)) :=
    fun c a => (hE.isBounded c _ (hfE a)).1
  obtain ⟨c₀, hc₀⟩ := S.prop_fld_1794 l
  have hn : 1 ≤ n := (S.frame c₀).finrank_lt_lem.trans_le (hE.degree_le c₀)
  let A : Matrix (S.prime_spectrum_fld_2 l × Frame.SumStruct172 m n D) (Fin m) F :=
    Matrix.of fun p b => (S.frame p.1).primeSpectrumSubmoduleCoeffDef k f p.2.1.1 p.2.1.2 (f b)
  have hA : LinearIndependent F A.col := by
    refine LinearIndependent.of_comp
      (LinearMap.funLeft F F fun p => ((⟨c₀, hc₀⟩ : S.prime_spectrum_fld_2 l), p)) ?_
    exact Frame.lin_indep_matrix_eq_of_submodule_lem (hE.degree_le c₀)
      (fun a => hE.isBounded c₀ _ (hfE a)) hli fun b => Submodule.subset_span ⟨b, rfl⟩
  obtain ⟨I, M, h_mem_hyp_444, hM⟩ := matrix_exists_of_lin_indep_lem_2 (FinitePlace.mk l).1 A hA
  refine ⟨fun e => (I e).1, fun e => (I e).2.1.1, fun e => (I e).2.1.2, M,
    fun e => ⟨(I e).1.2, (I e).2.2.1, (I e).2.2.2⟩, h_mem_hyp_444, fun a e => ?_⟩
  set t : F := (n.factorial : F) * (N₀ : F) ^ (n - 1) * r ^ (n - 1) with ht
  have hmem : ∑ b, (t * M b e) • f b ∈ S.core_arithmetic_mem_lem_4 E k l := by
    have key := artin_galois_prop_of_submodule_val_lem_2 hE mvpoly_poly_submodule_exists_lem_6 hf hN₀ hN hr0 hr
      (sum_mem_of_submodule_lem_14 mvpoly_poly_submodule_exists_lem_6 fun b => M b e) ?_
    · simpa only [Finset.smul_sum, smul_smul] using key
    intro c hc γ hγ i hi
    rw [Frame.sum_eq_lem_866 (hreg c) (hreg c)]
    have := (fin_place_val_iff_of_prime_spectrum_lem_10 l _).1 (hM (⟨c, hc⟩, ⟨(γ, i), hγ, hi⟩) e)
    simpa only [Matrix.mul_apply, A, Matrix.of_apply, mul_comm] using this
  have h := val_le_of_lin_indep_submodule_lem hli mvpoly_poly_submodule_exists_lem_6 hf hN hmem a
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  convert h using 2
  simp only [ht, Nat.add_sub_cancel, pow_succ]
  ring

private theorem matrix_linear_mem_of_coeff_val_lem (hE : S.PrimeSpectrumInfPlaceStruct E k n D) {c : Φ} (hc : S.prime_spectrum_fld_2 l = {c})
    {W : ValuationSubring K} {y : K} {G : F[X][Y]} (hW : (S.frame c).ArtinGaloisNs1820 l W y G)
    (hy : (S.frame c).MatrixLinearNs102 1 y) {s : K} (hs : s ∈ E)
    (h : ∀ j < (S.frame c).degree_2, ∀ i ≤ D + n,
      l.valuation F (((S.frame c).artinGaloisDef_116 ((S.frame c).triv k s * y ^ j)).coeff i) ≤ 1) :
    s ∈ S.core_arithmetic_mem_lem_4 E k l := by
  refine ⟨hs, fun c' hc' => ?_⟩
  have hcc : c' = c := by rw [hc] at hc'; exact hc'
  rw [hcc]
  have hb := hE.isBounded c s hs
  refine hW.artin_galois_mem_lem_172 hb.1 fun j hj i => ?_
  by_cases hi : i ≤ D + n
  · exact h j hj i hi
  rw [coeff_eq_zero_of_natDegree_lt, map_zero]
  · exact zero_le_one
  have h1 := (hb.mul (hy.pow j)).nat_deg_le_lem_94
  have h2 := hE.degree_le c
  omega

theorem matrix_exists_of_lin_indep_submodule_lem (hE : S.PrimeSpectrumInfPlaceStruct E k n D) (hli : LinearIndependent F f)
    (mvpoly_poly_submodule_exists_lem_6 : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.submodule_eq_lem_8 E k) (hN₀ : N₀ ≠ 0)
    (hN : ∀ s ∈ S.submodule_eq_lem_8 E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {c : Φ} (hc : S.prime_spectrum_fld_2 l = {c}) {W : ValuationSubring K} {y : K} {G : F[X][Y]}
    (hW : (S.frame c).ArtinGaloisNs1820 l W y G) (hy : (S.frame c).MatrixLinearNs102 1 y) :
    ∃ (j i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ e, j e < (S.frame c).degree_2 ∧ i e ≤ D + n) ∧
      M * (Matrix.of fun e a => ((S.frame c).artinGaloisDef_116 ((S.frame c).triv k (f a) * y ^ j e)).coeff (i e)) = 1 ∧
      ∀ a e, l.valuation F (N₀ * M a e) ≤ 1 := by
  have hfE := submodule_sum_mem_lem_12 mvpoly_poly_submodule_exists_lem_6
  have matrixLinearDef_1242 : ∀ (x : Fin m → F) (j i : ℕ),
      ((S.frame c).artinGaloisDef_116 ((S.frame c).triv k (∑ a, x a • f a) * y ^ j)).coeff i =
        ∑ a, x a * ((S.frame c).artinGaloisDef_116 ((S.frame c).triv k (f a) * y ^ j)).coeff i := by
    intro x j i
    rw [map_sum, Finset.sum_mul]
    simp_rw [map_smul, smul_mul_assoc]
    rw [Frame.sum_mem_lem_770 _ _ fun a _ => ((hE.isBounded c _ (hfE a)).mul (hy.pow j)).1,
      finsetSum_coeff]
    simp only [coeff_smul, smul_eq_mul]
  let A : Matrix ((Fin (S.frame c).degree_2) × Fin (D + n + 1)) (Fin m) F :=
    Matrix.of fun p a => ((S.frame c).artinGaloisDef_116 ((S.frame c).triv k (f a) * y ^ (p.1 : ℕ))).coeff p.2
  have hA : LinearIndependent F A.col := by
    rw [Fintype.linearIndependent_iff]
    intro x hx a
    by_contra hxa
    have hz : ∀ z : F, ∑ b, (z * x b) • f b ∈ S.core_arithmetic_mem_lem_4 E k l := by
      intro z
      refine matrix_linear_mem_of_coeff_val_lem hE hc hW hy (sum_mem_of_submodule_lem_14 mvpoly_poly_submodule_exists_lem_6 _) fun j hj i hi => ?_
      have h0 := congrFun hx (⟨j, hj⟩, ⟨i, by omega⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col, Matrix.transpose_apply, A,
        Matrix.of_apply, Pi.zero_apply] at h0
      rw [matrixLinearDef_1242]
      simp_rw [mul_assoc, ← Finset.mul_sum, h0, mul_zero, map_zero]
      exact zero_le_one
    obtain ⟨π, hπ⟩ := l.valuation_exists_uniformizer F
    have nat_deg_lt_fld_2 : π ≠ 0 := by
      rintro rfl
      rw [map_zero] at hπ
      exact WithZero.exp_ne_zero hπ.symm
    have h := val_le_of_lin_indep_submodule_lem hli mvpoly_poly_submodule_exists_lem_6 hf hN (hz ((N₀ * x a * π)⁻¹)) a
    have val_fld_4070 : (N₀ : F) ≠ 0 := Nat.cast_ne_zero.2 hN₀
    rw [show (N₀ : F) * ((N₀ * x a * π)⁻¹ * x a) = π⁻¹ by field_simp, map_inv₀, hπ] at h
    simp at h
  obtain ⟨I, M, h_mem_hyp_444, hM⟩ := matrix_exists_of_lin_indep_lem_2 (FinitePlace.mk l).1 A hA
  refine ⟨fun e => (I e).1, fun e => (I e).2, M, fun e => ⟨(I e).1.2, Nat.le_of_lt_succ (I e).2.2⟩, h_mem_hyp_444,
    fun a e => val_le_of_lin_indep_submodule_lem hli mvpoly_poly_submodule_exists_lem_6 hf hN
      (matrix_linear_mem_of_coeff_val_lem hE hc hW hy (sum_mem_of_submodule_lem_14 mvpoly_poly_submodule_exists_lem_6 fun b => M b e) fun j hj i hi => ?_) a⟩
  rw [matrixLinearDef_1242]
  have := (fin_place_val_iff_of_prime_spectrum_lem_10 l _).1 (hM (⟨j, hj⟩, ⟨i, by omega⟩) e)
  simpa only [Matrix.mul_apply, A, Matrix.of_apply, mul_comm] using this

end MatrixLinearNs2866

end Arithmetic2.CurveReduction
