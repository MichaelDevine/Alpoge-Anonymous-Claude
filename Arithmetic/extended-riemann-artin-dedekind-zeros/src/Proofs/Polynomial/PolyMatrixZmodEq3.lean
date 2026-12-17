module

public import Proofs.Polynomial.PolyMatrixFinset16
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq13
public import Proofs.Measure.MeasurableMeasureIntegrableEq34

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs2875

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

theorem poly_coeff_eq_lem_8 {K : Type} [Field K] (c : K) (e : ℕ) (i j : Fin e) :
    matrixDef_277 !![1, -c; 0, 1] e i j = ((Polynomial.X - Polynomial.C c) ^ (j : ℕ)).coeff i := by
  have h0 : polyMatrixDef_9 !![1, -c; 0, 1] 0 = Polynomial.X - Polynomial.C c := by
    simp [polyMatrixDef_9, sub_eq_add_neg]
  have h1 : polyMatrixDef_9 !![1, -c; 0, 1] 1 = 1 := by
    simp [polyMatrixDef_9]
  simp only [matrixDef_277, h0, h1, one_pow, mul_one]

theorem poly_finset_eq_lem_8 {K : Type} [Field K] (c : K) (n i : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((Polynomial.X - Polynomial.C c) ^ j).coeff i * ((n.choose j : K) * c ^ (n - j)) =
      if i = n then 1 else 0 := by
  have h_step_24100 : (Polynomial.X : K[X]) ^ n = ∑ j ∈ Finset.range (n + 1), (Polynomial.X - Polynomial.C c) ^ j * Polynomial.C ((n.choose j : K) * c ^ (n - j)) := by
    have hX : (Polynomial.X : K[X]) = (Polynomial.X - Polynomial.C c) + Polynomial.C c := by ring
    conv_lhs => rw [hX]
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul, C_pow, map_natCast]
    ring
  have h := congrArg (fun p : K[X] => p.coeff i) h_step_24100
  simp only [coeff_X_pow, finset_sum_coeff, coeff_mul_C] at h
  exact h.symm

theorem aux_eq_lem_829 {K : Type} [Field K] (c : ℤ) (e : ℕ) :
    matrixDef_277 !![1, -(c : K); 0, 1] e * aux_sym_9362 K (matrixDef_289 c e e) = 1 := by
  ext i n
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [poly_coeff_eq_lem_8, aux_sym_9362, Matrix.map_apply, matrixDef_289, Matrix.of_apply]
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
  refine (hsum.trans (poly_finset_eq_lem_8 (c : K) (n : ℕ) (i : ℕ))).trans ?_
  simp [Fin.ext_iff]

theorem aux_eq_lem_889 {K : Type} [Field K] (c : ℤ) (b e : ℕ) :
    aux_sym_9362 K (matrixDef_289 c b e) = matrixDef_76 !![1, -(c : K); 0, 1] b e := by
  have hinv : (matrixDef_277 !![1, -(c : K); 0, 1] e)⁻¹ = aux_sym_9362 K (matrixDef_289 c e e) :=
    Matrix.inv_eq_right_inv (aux_eq_lem_829 c e)
  rw [matrixDef_76, hinv]
  ext j n
  rw [Matrix.mul_apply]
  simp only [trunc, aux_sym_9362, Matrix.map_apply, matrixDef_289, Matrix.of_apply]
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

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem zmod_tendsto_lem (ℓ : Nat.Primes) {𝔟 : AuxNs4727 A.M} (h_step_1602 : 𝔟.AuxNs586) (b : ℕ) (m : Fin k) :
    Filter.Tendsto (fun e => (A.pl ℓ).T.aux_sym_332 (auxDef_11742 F ℓ 𝔟 b e m)) Filter.atTop
      (nhds (b * 𝔟.aux_sym_332 - aux_sym_9833.aux_sym_61 ℓ 𝔟 (F.node m : ZMod ℓ) b)) := by
  have hkv : aux_sym_9833.aux_sym_4640 ℓ (F.node m : ZMod ℓ) = ((F.node m : ℤ) : aux_sym_7243 ℓ) := by
    rw [aux_sym_9833.aux_sym_4640, ZMod.natCast_val, ZMod.cast_intCast]
    exact dvd_refl _
  have aux_sym_6589 : aux_sym_439 (aux_sym_9833.aux_sym_2053 ℓ (F.node m : ZMod ℓ)) = !![1, -((F.node m : ℤ) : aux_sym_7243 ℓ); 0, 1] := by
    simp only [aux_sym_439, aux_sym_9833.aux_sym_2053, OnePoint.elim_some, hkv]
  have hrk : ∀ e, aux_sym_3844.aux_sym_6360 (M := (A.res ℓ).M) ((aux_sym_9833.auxDef_9907 ℓ 𝔟 e).map
      (matrixDef_76 (aux_sym_439 (aux_sym_9833.aux_sym_2053 ℓ (F.node m : ZMod ℓ))) b e)) = (A.pl ℓ).T.aux_sym_332 (auxDef_11742 F ℓ 𝔟 b e m) := by
    intro e
    rw [auxDef_11742, ← aux_sym_9833.eq_of_matrix_lem_392 ℓ (matrixDef_289 (F.node m) b e) (𝔟.b e), aux_sym_6589, aux_eq_lem_889]
    rfl
  have hlim : (b : ℝ) * 𝔟.aux_sym_332 - aux_sym_9833.aux_sym_61 ℓ 𝔟 (F.node m : ZMod ℓ) b =
      aux_sym_3844.aux_sym_6360 (aux_sym_9833.aux_sym_3935 ℓ 𝔟 (F.node m : ZMod ℓ) b) := by
    unfold aux_sym_9833.aux_sym_61
    ring
  rw [hlim]
  exact (aux_sym_9833.tendsto_nhds_lem_156 ℓ 𝔟 (F.node m : ZMod ℓ) b).congr hrk

end aux_sym_10207.aux_sym_4778.AuxNs2875
