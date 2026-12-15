module

public import Proofs.CoreArithmetic.WittSubspaceNs470Matrix772
public import Proofs.WittSubspace.AnalyticZeroFreeCoreArithmeticEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticEq

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

theorem poly_coeff_eq_lem_22 {K : Type} [Field K] (c : K) (e : ℕ) (i j : Fin e) :
    matrixDef_736 !![1, -c; 0, 1] e i j = ((Polynomial.X - Polynomial.C c) ^ (j : ℕ)).coeff i := by
  have h0 : matrixMatrixDef_274 !![1, -c; 0, 1] 0 = Polynomial.X - Polynomial.C c := by
    simp [matrixMatrixDef_274, sub_eq_add_neg]
  have h1 : matrixMatrixDef_274 !![1, -c; 0, 1] 1 = 1 := by
    simp [matrixMatrixDef_274]
  simp only [matrixDef_736, h0, h1, one_pow, mul_one]

theorem poly_coeff_sum_mem_lem_10 {K : Type} [Field K] (c : K) (n i : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((Polynomial.X - Polynomial.C c) ^ j).coeff i * ((n.choose j : K) * c ^ (n - j)) =
      if i = n then 1 else 0 := by
  have h_step_hyp_27254 : (Polynomial.X : K[X]) ^ n = ∑ j ∈ Finset.range (n + 1), (Polynomial.X - Polynomial.C c) ^ j * Polynomial.C ((n.choose j : K) * c ^ (n - j)) := by
    have hX : (Polynomial.X : K[X]) = (Polynomial.X - Polynomial.C c) + Polynomial.C c := by ring
    conv_lhs => rw [hX]
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul, C_pow, map_natCast]
    ring
  have h := congrArg (fun p : K[X] => p.coeff i) h_step_hyp_27254
  simp only [coeff_X_pow, finset_sum_coeff, coeff_mul_C] at h
  exact h.symm

theorem combinatorics_graph_eq_lem_250 {K : Type} [Field K] (c : ℤ) (e : ℕ) :
    matrixDef_736 !![1, -(c : K); 0, 1] e * matrixMatrixDef_262 K (matrixDef_772 c e e) = 1 := by
  ext i n
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [poly_coeff_eq_lem_22, matrixMatrixDef_262, Matrix.map_apply, matrixDef_772, Matrix.of_apply]
  push_cast
  let g : ℕ → K := fun j =>
    ((Polynomial.X - Polynomial.C (c : K)) ^ j).coeff (i : ℕ) * (((n : ℕ).choose j : K) * (c : K) ^ ((n : ℕ) - j))
  have hsum : ∑ j : Fin e, g j = ∑ j ∈ Finset.range (n + 1), g j := by
    rw [(Finset.sum_range g).symm]
    symm
    refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
    · simp only [Finset.mem_range] at hj ⊢
      omega
    · simp only [Finset.mem_range, not_lt] at hj
      simp only [g]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  refine (hsum.trans (poly_coeff_sum_mem_lem_10 (c : K) (n : ℕ) (i : ℕ))).trans ?_
  simp [Fin.ext_iff]

theorem combinatorics_graph_eq_lem_274 {K : Type} [Field K] (c : ℤ) (b e : ℕ) :
    matrixMatrixDef_262 K (matrixDef_772 c b e) = matrixMatrixDef_86 !![1, -(c : K); 0, 1] b e := by
  have hinv : (matrixDef_736 !![1, -(c : K); 0, 1] e)⁻¹ = matrixMatrixDef_262 K (matrixDef_772 c e e) :=
    Matrix.inv_eq_right_inv (combinatorics_graph_eq_lem_250 c e)
  rw [matrixMatrixDef_86, hinv]
  ext j n
  rw [Matrix.mul_apply]
  simp only [trunc, matrixMatrixDef_262, Matrix.map_apply, matrixDef_772, Matrix.of_apply]
  by_cases hj : (j : ℕ) < e
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hk
      have : (j : ℕ) ≠ k := fun h => hk (Fin.ext h.symm)
      simp [this]
    · simp
  · have hc : (n : ℕ).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hz : ∀ k : Fin e, (if (j : ℕ) = k then (1 : K) else 0) = 0 := fun k => by
      have : (j : ℕ) ≠ k := by omega
      simp [this]
    simp [hz, hc]

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem tendsto_zmod_eq_of_prime_lem (ℓ : Nat.Primes) {𝔟 : MatrixLinearNs1896 A.M} (h_eq_hyp_258 : 𝔟.ConvexMeasureNs128) (b : ℕ) (m : Fin k) :
    Filter.Tendsto (fun e => (A.pl ℓ).T.artinGaloisDef_56 (primeDef_230 F ℓ 𝔟 b e m)) Filter.atTop
      (nhds (b * 𝔟.artinGaloisDef_56 - AnalyticZeroFree.nat_deg_exists_lem ℓ 𝔟 (F.node m : ZMod ℓ) b)) := by
  have hkv : AnalyticZeroFree.convexMeasureDef_372 ℓ (F.node m : ZMod ℓ) = ((F.node m : ℤ) : PrimeZmodPrimeStruct ℓ) := by
    rw [AnalyticZeroFree.convexMeasureDef_372, ZMod.natCast_val, ZMod.cast_intCast]
    exact dvd_refl _
  have core_arithmetic_eq_lem_15176 : matrixDef_26 (AnalyticZeroFree.zmodZmodDef_76 ℓ (F.node m : ZMod ℓ)) = !![1, -((F.node m : ℤ) : PrimeZmodPrimeStruct ℓ); 0, 1] := by
    simp only [matrixDef_26, AnalyticZeroFree.zmodZmodDef_76, OnePoint.elim_some, hkv]
  have hrk : ∀ e, ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res ℓ).M) ((AnalyticZeroFree.coreArithmeticDef_2066 ℓ 𝔟 e).map
      (matrixMatrixDef_86 (matrixDef_26 (AnalyticZeroFree.zmodZmodDef_76 ℓ (F.node m : ZMod ℓ))) b e)) = (A.pl ℓ).T.artinGaloisDef_56 (primeDef_230 F ℓ 𝔟 b e m) := by
    intro e
    rw [primeDef_230, ← AnalyticZeroFree.witt_subspace_prop_of_matrix_prime_lem_4 ℓ (matrixDef_772 (F.node m) b e) (𝔟.b e), core_arithmetic_eq_lem_15176, combinatorics_graph_eq_lem_274]
    rfl
  have hlim : (b : ℝ) * 𝔟.artinGaloisDef_56 - AnalyticZeroFree.nat_deg_exists_lem ℓ 𝔟 (F.node m : ZMod ℓ) b =
      ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.zmodZmodDef_112 ℓ 𝔟 (F.node m : ZMod ℓ) b) := by
    unfold AnalyticZeroFree.nat_deg_exists_lem
    ring
  rw [hlim]
  exact (AnalyticZeroFree.tendsto_eq_of_zmod_lem_4 ℓ 𝔟 (F.node m : ZMod ℓ) b).congr hrk

end ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470
