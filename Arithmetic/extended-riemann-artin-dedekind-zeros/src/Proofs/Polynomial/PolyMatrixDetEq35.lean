module
public import Proofs.Integration.IntegralIdealRingHom

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

theorem aux_eq_lem_10539 {K : Type} [Field K] {q n e : ℕ} (h : q ≤ n ∨ e ≤ n) :
    trunc K q n * trunc K n e = trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  by_cases hij : (i : ℕ) = j
  · have hn : (i : ℕ) < n := by omega
    rw [Finset.sum_eq_single ⟨i, hn⟩]
    · simp [hij]
    · intro k _ hk
      have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (i : ℕ) = k
    · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
      simp [this]
    · simp [hk]

theorem sum_lt_lem_22 {K : Type} [Field K] (e i : ℕ) (b : K) (f : ℕ → K) :
    ∑ k : Fin e, (if i = (k : ℕ) then b else 0) * f k = if i < e then b * f i else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (if i = k then b else 0) * f k) e]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem eq_of_matrix_lem_945 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) :
    matrixDef_277 g (e + 1) * trunc K (e + 1) e = auxDef_4167 (g 1 0) (g 1 1) e * matrixDef_277 g e := by
  ext i j
  have hj : (j : ℕ) < e := j.2
  set p : Polynomial K := polyMatrixDef_9 g 0 ^ (j : ℕ) * polyMatrixDef_9 g 1 ^ (e - 1 - j) with hp
  have hL : (matrixDef_277 g (e + 1) * trunc K (e + 1) e) i j = (polyMatrixDef_9 g 1 * p).coeff i := by
    simp only [Matrix.mul_apply, trunc]
    rw [Finset.sum_eq_single (Fin.castSucc j)]
    · have he : e + 1 - 1 - (j : ℕ) = e - 1 - j + 1 := by omega
      simp only [matrixDef_277, Fin.val_castSucc, ite_true, mul_one, he, pow_succ, hp]
      ring_nf
    · intro k _ hk
      have : (k : ℕ) ≠ j := fun h' => hk (Fin.ext h')
      simp [this]
    · simp
  have aux_sym_8921 : p.natDegree ≤ e - 1 := by
    have h0 : (polyMatrixDef_9 g 0).natDegree ≤ 1 := by
      unfold polyMatrixDef_9; compute_degree
    have h1 : (polyMatrixDef_9 g 1).natDegree ≤ 1 := by
      unfold polyMatrixDef_9; compute_degree
    calc p.natDegree ≤ (polyMatrixDef_9 g 0 ^ (j : ℕ)).natDegree + (polyMatrixDef_9 g 1 ^ (e - 1 - j)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (j : ℕ) * 1 + (e - 1 - j) * 1 :=
          add_le_add (Polynomial.natDegree_pow_le_of_le _ h0) (Polynomial.natDegree_pow_le_of_le _ h1)
      _ = e - 1 := by omega
  have hR : (auxDef_4167 (g 1 0) (g 1 1) e * matrixDef_277 g e) i j =
      (∑ k : Fin e, (if (i : ℕ) = (k : ℕ) + 1 then g 1 0 else 0) * p.coeff k) +
        ∑ k : Fin e, (if (i : ℕ) = (k : ℕ) then g 1 1 else 0) * p.coeff k := by
    simp only [Matrix.mul_apply, auxDef_4167, matrixDef_277, add_mul, Finset.sum_add_distrib, hp]
  rw [hL, hR, sum_lt_lem_22 e i (g 1 1) (fun k => p.coeff k)]
  have aux_sym_8385 : polyMatrixDef_9 g 1 = Polynomial.C (g 1 0) * Polynomial.X + Polynomial.C (g 1 1) := rfl
  rw [aux_sym_8385, add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have h_step_29447 : (if (i : ℕ) < e then g 1 1 * p.coeff i else 0) = g 1 1 * p.coeff i := by
    split_ifs with hi
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [h_step_29447]
  congr 1
  rcases Nat.eq_zero_or_pos (i : ℕ) with aux_sym_8999 | h_step_32819
  · rw [aux_sym_8999, Polynomial.coeff_X_mul_zero, mul_zero]
    exact (Finset.sum_eq_zero fun k _ => by simp).symm
  · obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) = n + 1 := ⟨(i : ℕ) - 1, by omega⟩
    rw [hn, Polynomial.coeff_X_mul]
    have aux_sym_8036 : n < e := by have := i.2; omega
    rw [Finset.sum_eq_single ⟨n, aux_sym_8036⟩]
    · simp
    · intro k _ hk
      have : n ≠ (k : ℕ) := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp

theorem eq_of_matrix_det_lem_12 {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q e : ℕ) :
    matrixDef_76 g q (e + 1) * auxDef_4167 (g 1 0) (g 1 1) e = matrixDef_76 g q e := by
  have h1 : IsUnit (matrixDef_277 g (e + 1)).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_22 hg (e + 1))
  have h0 : IsUnit (matrixDef_277 g e).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_22 hg e)
  have key : (matrixDef_277 g (e + 1))⁻¹ * auxDef_4167 (g 1 0) (g 1 1) e = trunc K (e + 1) e * (matrixDef_277 g e)⁻¹ := by
    calc (matrixDef_277 g (e + 1))⁻¹ * auxDef_4167 (g 1 0) (g 1 1) e
        = (matrixDef_277 g (e + 1))⁻¹ * auxDef_4167 (g 1 0) (g 1 1) e * (matrixDef_277 g e * (matrixDef_277 g e)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ h0, Matrix.mul_one]
      _ = (matrixDef_277 g (e + 1))⁻¹ * (auxDef_4167 (g 1 0) (g 1 1) e * matrixDef_277 g e) * (matrixDef_277 g e)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (matrixDef_277 g (e + 1))⁻¹ * (matrixDef_277 g (e + 1) * trunc K (e + 1) e) * (matrixDef_277 g e)⁻¹ := by
          rw [eq_of_matrix_lem_945]
      _ = trunc K (e + 1) e * (matrixDef_277 g e)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
  unfold matrixDef_76
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, aux_eq_lem_10539 (Or.inr (Nat.le_succ e))]

theorem aux_eq_lem_2562 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (s : OnePoint K) (q e : ℕ) (S : M.Sub (Fin e)) :
    S.map (matrixDef_76 (aux_sym_439 s) q e) = (S.aux_sym_254 (matrixDef_277 (aux_sym_439 s) e)).map (trunc K q e) := by
  have hu : IsUnit (matrixDef_277 (aux_sym_439 s) e).det :=
    isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_22 (by rw [det_eq_lem_43]; exact one_ne_zero) e)
  unfold matrixDef_76
  rw [← AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.eq_of_matrix_lem_882 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem aux_mono_lem_11 (𝔟 : AuxNs4727 M) (x : OnePoint (aux_sym_7243 P)) (q : ℕ) :
    Monotone fun e => (Z.auxDef_9907 𝔟 e).map (matrixDef_76 (aux_sym_439 x) q e) := by
  have hg : (aux_sym_439 x).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun e => ?_
  have hmul := Z.aux_lem_15767 𝔟 ((aux_sym_439 x) 1 0) ((aux_sym_439 x) 1 1) e
  calc (Z.auxDef_9907 𝔟 e).map (matrixDef_76 (aux_sym_439 x) q e)
      = ((Z.auxDef_9907 𝔟 e).map (auxDef_4167 ((aux_sym_439 x) 1 0) ((aux_sym_439 x) 1 1) e)).map
          (matrixDef_76 (aux_sym_439 x) q (e + 1)) := by
        rw [AuxStruct26.Sub.aux_eq_lem_195, eq_of_matrix_det_lem_12 hg]
    _ ≤ (Z.auxDef_9907 𝔟 (e + 1)).map (matrixDef_76 (aux_sym_439 x) q (e + 1)) := AuxStruct26.Sub.aux_lem_91 _ hmul

theorem aux_le_lem_9788 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) (x : OnePoint (aux_sym_7243 P)) (q : ℕ) :
    Z.aux_sym_3935 𝔟 x q ≤ (Z.auxDef_10034 𝔟).aux_sym_3864 (aux_sym_439 x) q := by
  refine iSup_le fun e => ?_
  rw [aux_eq_lem_2562]
  unfold AuxNs4727.aux_sym_3864
  exact le_iSup_of_le e (AuxStruct26.Sub.aux_lem_91 _ (AuxStruct26.Sub.aux_lem_427 _ ((Z.aux_le_lem_5633 h).2.2.2 e)))

theorem tendsto_nhds_lem_156 (𝔟 : AuxNs4727 M) (x : OnePoint (aux_sym_7243 P)) (q : ℕ) :
    Filter.Tendsto (fun e => aux_sym_3844.aux_sym_6360 (M := R) ((Z.auxDef_9907 𝔟 e).map (matrixDef_76 (aux_sym_439 x) q e)))
      Filter.atTop (nhds (aux_sym_3844.aux_sym_6360 (Z.aux_sym_3935 𝔟 x q))) := by
  have hmono := Z.aux_mono_lem_11 𝔟 x q
  have hle : ∀ e, (Z.auxDef_9907 𝔟 e).map (matrixDef_76 (aux_sym_439 x) q e) ≤ Z.aux_sym_3935 𝔟 x q :=
    fun e => le_iSup (fun e => (Z.auxDef_9907 𝔟 e).map (matrixDef_76 (aux_sym_439 x) q e)) e
  obtain ⟨b, hb, ht⟩ := aux_sym_3844.tendsto_nhds_le_lem_26 _ hmono ⟨aux_sym_3844.aux_sym_6360 (Z.aux_sym_3935 𝔟 x q), by
    rintro _ ⟨e, rfl⟩; exact aux_sym_3844.aux_sym_4351.monotone (hle e)⟩
  have h1 : aux_sym_3844.aux_sym_6360 (Z.aux_sym_3935 𝔟 x q) ≤ aux_sym_3844.aux_sym_6360 b := aux_sym_3844.aux_sym_4351.monotone (iSup_le hb)
  have h2 : aux_sym_3844.aux_sym_6360 b ≤ aux_sym_3844.aux_sym_6360 (Z.aux_sym_3935 𝔟 x q) :=
    le_of_tendsto' ht fun e => aux_sym_3844.aux_sym_4351.monotone (hle e)
  rwa [le_antisymm h2 h1] at ht

end aux_sym_5890

end aux_sym_9833.Field
