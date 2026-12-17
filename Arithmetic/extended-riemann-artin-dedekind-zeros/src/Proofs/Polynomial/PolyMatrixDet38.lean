module
public import Proofs.Polynomial.PolyMatrixEnnreal2
public import Proofs.Measure.MeasureIntegralPoly7

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs1905.PolyMatrixNs22
open aux_sym_4249 aux_sym_4249.aux_sym_10033 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs1905

section Poly
variable {K : Type} [Field K]

private def polyMatrixCoeffDef_14 (w : K[X]) (e R N : ℕ) : Matrix (Fin N) (Fin (2 * R) × Fin e) K :=
  fun k p => (X ^ (p.2 : ℕ) * w ^ (p.1 : ℕ)).coeff k

private theorem coeff_eq_zero_lem_64 {w : K[X]} {e : ℕ} (hw : X ^ e ∣ w) (r j k : ℕ) (hk : k < e * j + r) :
    (X ^ r * w ^ j).coeff k = 0 := by
  have h : X ^ (e * j + r) ∣ X ^ r * w ^ j := by
    rw [pow_add, pow_mul, mul_comm]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hw j)
  exact (Polynomial.X_pow_dvd_iff.mp h) k hk

private theorem coeff_eq_of_poly_lem_71 (w₀ : K[X]) (e r j : ℕ) :
    (X ^ r * (X ^ e * w₀) ^ j).coeff (e * j + r) = w₀.coeff 0 ^ j := by
  have : X ^ r * (X ^ e * w₀) ^ j = w₀ ^ j * X ^ (e * j + r) := by ring
  have h := Polynomial.coeff_mul_X_pow (w₀ ^ j) (e * j + r) 0
  rw [zero_add] at h
  rw [this, h, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]

private theorem coeff_sum_eq_of_poly_lem_4 (u p : K[X]) {d : ℕ} (hp : p.natDegree < d) (l : ℕ) :
    ∑ m : Fin d, (u * X ^ (m : ℕ)).coeff l * p.coeff m = (u * p).coeff l := by
  conv_rhs => rw [p.as_sum_range' d hp, Finset.mul_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, Polynomial.coeff_C_mul, mul_comm]

private theorem of_poly_lem_92 {F G h_step_2663 : K[X]} {N : ℕ} (hinv : X ^ N ∣ h_step_2663 * F - 1) (r n i : ℕ) (hi : i < n) :
    X ^ N ∣ X ^ r * h_step_2663 ^ (n - 1) * (G ^ i * F ^ (n - 1 - i)) - X ^ r * (G * h_step_2663) ^ i := by
  obtain ⟨m, hm, hn⟩ : ∃ m, n - 1 - i = m ∧ n - 1 = i + m := ⟨n - 1 - i, rfl, by omega⟩
  have : X ^ r * h_step_2663 ^ (n - 1) * (G ^ i * F ^ (n - 1 - i)) - X ^ r * (G * h_step_2663) ^ i =
      X ^ r * G ^ i * h_step_2663 ^ i * ((h_step_2663 * F) ^ m - 1 ^ m) := by
    rw [hm, hn]; ring
  rw [this]
  exact Dvd.dvd.mul_left (hinv.trans (sub_dvd_pow_sub_pow _ _ _)) _

end Poly

section Inv
variable {K : Type} [Field K]

private def auxDef_12105 (e R : ℕ) : Fin (2 * R) × Fin e ≃ Fin (2 * (e * R)) :=
  finProdFinEquiv.trans (finCongr (by ring))

private theorem aux_eq_lem_12951 (e R : ℕ) (p : Fin (2 * R) × Fin e) :
    ((auxDef_12105 e R p : Fin (2 * (e * R))) : ℕ) = e * p.1 + p.2 := by
  simp [auxDef_12105, finProdFinEquiv]
  ring

private theorem matrix_lem_4 (w₀ : K[X]) (hw₀ : w₀.coeff 0 ≠ 0) (e R : ℕ) :
    ∃ Ψ : Matrix (Fin (2 * R) × Fin e) (Fin (2 * (e * R))) K,
      Ψ * polyMatrixCoeffDef_14 (X ^ e * w₀) e R (2 * (e * R)) = 1 := by
  classical
  set σ := auxDef_12105 e R
  set Φ' : Matrix (Fin (2 * (e * R))) (Fin (2 * (e * R))) K :=
    (polyMatrixCoeffDef_14 (X ^ e * w₀) e R (2 * (e * R))).submatrix id σ.symm with h_step_43071
  have h_step_35581 : Φ'.IsLowerTriangular := by
    intro i k hik
    have hik' : (i : ℕ) < e * (σ.symm k).1 + (σ.symm k).2 := by
      have := aux_eq_lem_12951 e R (σ.symm k)
      rw [Equiv.apply_symm_apply] at this
      rw [← this]; exact hik
    exact coeff_eq_zero_lem_64 (dvd_mul_right _ _) _ _ _ hik'
  have aux_sym_6395 : IsUnit Φ'.det := by
    rw [Matrix.det_of_isLowerTriangular _ h_step_35581, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    have hi := aux_eq_lem_12951 e R (σ.symm i)
    rw [Equiv.apply_symm_apply] at hi
    show (X ^ ((σ.symm i).2 : ℕ) * (X ^ e * w₀) ^ ((σ.symm i).1 : ℕ)).coeff i ≠ 0
    rw [hi, coeff_eq_of_poly_lem_71]
    exact pow_ne_zero _ hw₀
  refine ⟨Φ'⁻¹.submatrix σ (Equiv.refl _), ?_⟩
  have hΦ : polyMatrixCoeffDef_14 (X ^ e * w₀) e R (2 * (e * R)) = Φ'.submatrix (Equiv.refl _) σ := by
    ext k p; simp [h_step_43071]
  rw [hΦ, Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ aux_sym_6395, Matrix.submatrix_one_equiv]

end Inv

section Lattice
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

private theorem aux_iff_lem_609 {J : Type} [Fintype J] (A : J → M.Sub Unit) (B : M.Sub J) :
    B ≤ aux_sym_3244 A ↔ ∀ j, ∀ y ∈ B.1, (fun _ : Unit => y j) ∈ (A j).1 := by
  unfold aux_sym_3244
  rw [le_iInf_iff]
  refine forall_congr' fun j => ?_
  constructor
  · intro h y hy
    have := AuxStruct26.Sub.iff_of_matrix_lem.mp (AuxStruct26.Sub.aux_iff_lem_16.mp h hy)
    convert this using 1
    funext u
    erw [aux_sym_9294]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Fintype.sum_eq_single j (fun x hx => by simp [hx])]
    simp
  · intro h
    refine AuxStruct26.Sub.aux_iff_lem_16.mpr fun y hy => AuxStruct26.Sub.iff_of_matrix_lem.mpr ?_
    convert h y hy using 1
    funext u
    erw [aux_sym_9294]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Fintype.sum_eq_single j (fun x hx => by simp [hx])]
    simp

private theorem le_of_poly_lem_36 {w : K[X]} {e R : ℕ} (hw : X ^ e ∣ w) (v : Fin e → M.F) (u : M.F)
    (hvu : ∀ j : ℕ, j < 2 * R → ∀ r : Fin e, ∀ k : ℕ, k < 2 * (e * R) → e * j + (r : ℕ) ≤ k →
      (v r).step ((R : ℝ) - (j : ℝ)) ≤ u.step (((e * R : ℕ) : ℝ) - (k : ℝ)))
    (A : Fin e → M.Sub (Fin (2 * R))) (hA : ∀ r, A r ≤ aux_sym_640 (v r) R) :
    (AuxStruct26.Sub.aux_decl_151 A).map (polyMatrixCoeffDef_14 w e R (2 * (e * R))) ≤ aux_sym_640 u (e * R) := by
  unfold aux_sym_640
  rw [aux_iff_lem_609]
  intro k y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.mp hy
  have hxs : ∀ p : Fin (2 * R) × Fin e, (fun _ : Unit => x p) ∈ ((v p.2).step ((R : ℝ) - ((p.1 : ℕ) : ℝ))).1 := by
    intro p
    have h1 := AuxStruct26.Sub.aux_sym_46.mp hx p.2
    have h2 := (aux_iff_lem_609 _ _).mp (hA p.2) p.1 _ h1
    simpa using h2
  have : (fun _ : Unit => aux_sym_47 M.W (polyMatrixCoeffDef_14 w e R (2 * (e * R))) x k) =
      ∑ p, polyMatrixCoeffDef_14 w e R (2 * (e * R)) k p • (fun _ : Unit => x p) := by
    funext t
    rw [aux_sym_9294, Finset.sum_apply]
    rfl
  rw [this]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : (k : ℕ) < e * p.1 + p.2
  · have : polyMatrixCoeffDef_14 w e R (2 * (e * R)) k p = 0 := coeff_eq_zero_lem_64 hw _ _ _ hp
    rw [this, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    exact AuxStruct26.Sub.aux_iff_lem_16.mp (hvu p.1 p.1.2 p.2 k k.2 (not_lt.mp hp)) (hxs p)

end Lattice

section AuxNs1114
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

private theorem aux_eq_lem_16231 : aux_sym_439 ((0 : K) : OnePoint K) = 1 := by
  simp [aux_sym_439, Matrix.one_fin_two]

private theorem matrix_eq_lem_212 (n : ℕ) : matrixDef_277 (1 : Matrix (Fin 2) (Fin 2) K) n = 1 := by
  ext i j
  simp [matrixDef_277, polyMatrixDef_9, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.val_inj]

private theorem aux_sym_7607 (n : ℕ) : polyMatrixCoeffDef_3 (1 : K[X]) n n = 1 := by
  ext i j
  simp [polyMatrixCoeffDef_3, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.val_inj]

private theorem aux_le_lem_10704 (a : AuxStruct302 M) (n : ℕ) : a n ≤ a.iSupProdDef n := by
  unfold AuxStruct302.iSupProdDef
  refine le_trans ?_ (le_iSup_of_le 0 (le_iSup_of_le (fun i => i.elim0) (le_iSup_of_le (fun i => i.elim0) le_rfl)))
  simp [aux_sym_7607]

private def polyMatrixCoeffDef (w : K[X]) (e R : ℕ) (r : Fin e) : Matrix (Fin (2 * (e * R))) (Fin (2 * R)) K :=
  fun k j => (X ^ (r : ℕ) * w ^ (j : ℕ)).coeff k

private theorem coeff_of_poly_lem_4 (w : K[X]) {e R : ℕ} (hw : X ^ e ∣ w) (r : Fin e) (n : ℕ)
    (k : Fin (2 * (e * R))) (i : Fin n) :
    (polyMatrixCoeffDef w e R r * trunc K (2 * R) n) k i =
      (X ^ (r : ℕ) * w ^ (i : ℕ)).coeff k := by
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < 2 * R
  · rw [Fintype.sum_eq_single ⟨i, hi⟩ (fun j hj => by
      have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp [trunc, this])]
    simp [trunc, polyMatrixCoeffDef]
  · rw [Fintype.sum_eq_zero _ (fun j => by
      have : (j : ℕ) ≠ i := by omega
      simp [trunc, this])]
    refine (coeff_eq_zero_lem_64 hw _ _ _ ?_).symm
    have := k.2
    nlinarith

end AuxNs1114

section h_step_48831
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

private theorem poly_coeff_lem_10 {F G h_step_2663 : K[X]} {N : ℕ} (hinv : X ^ N ∣ h_step_2663 * F - 1) (r n : ℕ)
    (k : Fin N) (i : Fin n) :
    (trunc K N ((X ^ r * h_step_2663 ^ (n - 1)).natDegree + (aux_sym_6382 F G * (n - 1) + 1)) *
      (polyMatrixCoeffDef_3 (X ^ r * h_step_2663 ^ (n - 1)) (aux_sym_6382 F G * (n - 1) + 1)
        ((X ^ r * h_step_2663 ^ (n - 1)).natDegree + (aux_sym_6382 F G * (n - 1) + 1)) * polyMatrixCoeffDef_5 F G (aux_sym_6382 F G) n)) k i =
      (X ^ r * (G * h_step_2663) ^ (i : ℕ)).coeff k := by
  set u := X ^ r * h_step_2663 ^ (n - 1) with hu
  set d := aux_sym_6382 F G * (n - 1) + 1 with hd
  set p := G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)) with hp
  have hpd : p.natDegree < d := by
    have hG : G.natDegree ≤ aux_sym_6382 F G := le_max_right _ _
    have hF : F.natDegree ≤ aux_sym_6382 F G := le_max_left _ _
    have hi : (i : ℕ) + (n - 1 - i) = n - 1 := by omega
    calc p.natDegree ≤ (i : ℕ) * G.natDegree + (n - 1 - i) * F.natDegree :=
          Polynomial.natDegree_mul_le.trans (add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
      _ ≤ (i : ℕ) * aux_sym_6382 F G + (n - 1 - i) * aux_sym_6382 F G :=
          add_le_add (Nat.mul_le_mul_left _ hG) (Nat.mul_le_mul_left _ hF)
      _ = aux_sym_6382 F G * (n - 1) := by rw [← add_mul, hi, mul_comm]
      _ < d := Nat.lt_succ_self _
  have hcong : (u * p).coeff k = (X ^ r * (G * h_step_2663) ^ (i : ℕ)).coeff k := by
    have h := Polynomial.X_pow_dvd_iff.mp (of_poly_lem_92 (G := G) hinv r n i i.2) k k.2
    rw [Polynomial.coeff_sub, sub_eq_zero] at h
    exact h
  rw [← hcong, Matrix.mul_apply]
  by_cases hk : (k : ℕ) < u.natDegree + d
  · rw [Fintype.sum_eq_single ⟨k, hk⟩ (fun l hl => by
      have : (k : ℕ) ≠ l := fun h => hl (Fin.ext h.symm)
      simp [trunc, this])]
    simp only [trunc, ite_true, one_mul, Matrix.mul_apply]
    rw [← coeff_sum_eq_of_poly_lem_4 u p hpd]
    rfl
  · rw [Fintype.sum_eq_zero _ (fun l => by
      have : (k : ℕ) ≠ l := by omega
      simp [trunc, this])]
    refine (Polynomial.coeff_eq_zero_of_natDegree_lt ?_).symm
    calc (u * p).natDegree ≤ u.natDegree + p.natDegree := Polynomial.natDegree_mul_le
      _ < u.natDegree + d := by omega
      _ ≤ k := not_lt.mp hk

end h_step_48831

section h_step_36890
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

private theorem le_of_poly_lem_71 (𝔟 : AuxNs4727 M) {F G h_step_2663 : K[X]} {e R : ℕ} (hw : X ^ e ∣ G * h_step_2663)
    (hinv : X ^ (2 * (e * R)) ∣ h_step_2663 * F - 1) (r : Fin e) :
    (𝔟.aux_sym_3864 (aux_sym_439 ((0 : K) : OnePoint K)) (2 * R)).map (polyMatrixCoeffDef (G * h_step_2663) e R r) ≤
      (polyDef_86 F G (aux_sym_6382 F G) 𝔟).aux_sym_3864 (aux_sym_439 ((0 : K) : OnePoint K)) (2 * (e * R)) := by
  simp only [AuxNs4727.aux_sym_3864, aux_eq_lem_16231, matrix_eq_lem_212, AuxStruct26.Sub.aux_lem_27450]
  rw [aux_sym_3844.i_sup_eq_of_matrix_lem]
  refine iSup_le fun n => ?_
  rw [AuxStruct26.Sub.aux_eq_lem_195]
  set u := X ^ (r : ℕ) * h_step_2663 ^ (n - 1) with hu
  set d := aux_sym_6382 F G * (n - 1) + 1 with hd
  refine le_trans ?_ (le_iSup _ (u.natDegree + d))
  have h1 : ((𝔟.b n).map (polyMatrixCoeffDef_5 F G (aux_sym_6382 F G) n)).map (polyMatrixCoeffDef_3 u d (u.natDegree + d)) ≤
      (polyDef_86 F G (aux_sym_6382 F G) 𝔟).b (u.natDegree + d) := by
    refine le_trans ?_ (aux_le_lem_10704 (polyISupDef_2 F G (aux_sym_6382 F G) 𝔟.b) _)
    unfold polyISupDef_2
    exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le le_rfl le_rfl))
  refine le_trans ?_ (AuxStruct26.Sub.aux_lem_91 _ h1)
  rw [AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.aux_eq_lem_195]
  rw [Matrix.mul_assoc]
  refine le_of_eq (congrArg (fun t => AuxStruct26.Sub.map t (𝔟.b n)) ?_)
  ext k i
  rw [coeff_of_poly_lem_4 _ hw]
  exact (poly_coeff_lem_10 (G := G) hinv (r : ℕ) n k i).symm

end h_step_36890

section Main
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

private theorem finset_le_of_poly_lem (w : K[X]) {e R : ℕ} (A : Fin e → M.Sub (Fin (2 * R))) :
    (AuxStruct26.Sub.aux_decl_151 A).map (polyMatrixCoeffDef_14 w e R (2 * (e * R))) ≤
      Finset.univ.sup fun r => (A r).map (polyMatrixCoeffDef w e R r) := by
  refine AuxStruct26.Sub.aux_iff_lem_16.mpr fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.mp hy
  have hsum : aux_sym_47 M.W (polyMatrixCoeffDef_14 w e R (2 * (e * R))) x =
      ∑ r, aux_sym_47 M.W (polyMatrixCoeffDef w e R r) (fun j => x (j, r)) := by
    funext k
    rw [aux_sym_9294, Finset.sum_apply]
    simp only [aux_sym_9294]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hsum]
  refine Submodule.sum_mem _ fun r _ => ?_
  have hle : (A r).map (polyMatrixCoeffDef w e R r) ≤ Finset.univ.sup fun r => (A r).map (polyMatrixCoeffDef w e R r) :=
    Finset.le_sup (f := fun r => (A r).map (polyMatrixCoeffDef w e R r)) (Finset.mem_univ r)
  exact AuxStruct26.Sub.aux_iff_lem_16.mp hle (AuxStruct26.Sub.aux_sym_206.mpr ⟨_, AuxStruct26.Sub.aux_sym_46.mp hx r, rfl⟩)

private theorem aux_lem_53 {F G : K[X]} {e : ℕ}
    (hψ : polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    (he : aux_sym_7900 ((0 : K) : OnePoint K) (aux_sym_6382 F G) (aux_sym_5435 (polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K)) F G) = e)
    (he0 : e ≠ 0) :
    F.coeff 0 ≠ 0 ∧ ∃ G' : K[X], G = X ^ e * G' ∧ G'.coeff 0 ≠ 0 := by
  have hF : F.eval 0 ≠ 0 := by
    intro h
    simp [polyCoeffEvalDef_11, aux_sym_177, h] at hψ
  rw [hψ] at he
  simp [aux_sym_7900, aux_sym_5435] at he
  refine ⟨by rwa [Polynomial.coeff_zero_eq_eval_zero], ?_⟩
  have hG : G ≠ 0 := by
    rintro rfl
    simp at he
    exact he0 he.symm
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG 0
  simp only [map_zero, sub_zero, he] at hq hnd
  exact ⟨q, hq, fun h => hnd (Polynomial.X_dvd_iff.mpr h)⟩

private theorem aux_lem_182 {F : K[X]} (hF : F.coeff 0 ≠ 0) (N : ℕ) : ∃ h_step_2663 : K[X], X ^ N ∣ h_step_2663 * F - 1 := by
  have h : IsCoprime (X : K[X]) F :=
    (Polynomial.irreducible_X).coprime_iff_not_dvd.mpr fun h => hF (Polynomial.X_dvd_iff.mp h)
  obtain ⟨a, b, hab⟩ := h.pow_left (m := N)
  exact ⟨b, -a, by linear_combination hab⟩

end Main

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {F G : K[X]} {𝔟 : AuxNs4727 M}

theorem sum_le_lem_333 (hFG : IsCoprime F G) (hδ : 1 ≤ aux_sym_6382 F G) (hψ : polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    {e : ℕ} (he : aux_sym_7900 ((0 : K) : OnePoint K) (aux_sym_6382 F G) (aux_sym_5435 (polyCoeffEvalDef_11 F G ((0 : K) : OnePoint K)) F G) = e) (R : ℕ) (v : Fin e → M.F) (u : M.F)
    (hvu : ∀ j : ℕ, j < 2 * R → ∀ r : Fin e, ∀ k : ℕ, k < 2 * (e * R) → e * j + (r : ℕ) ≤ k →
      (v r).step ((R : ℝ) - (j : ℝ)) ≤ u.step (((e * R : ℕ) : ℝ) - (k : ℝ))) :
    ∑ r : Fin e, aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_3864 (aux_sym_439 ((0 : K) : OnePoint K)) (2 * R) ⊓ aux_sym_640 (v r) R) ≤
      aux_sym_3844.aux_sym_6360 (M := M) ((polyDef_86 F G (aux_sym_6382 F G) 𝔟).aux_sym_3864 (aux_sym_439 ((0 : K) : OnePoint K)) (2 * (e * R)) ⊓ aux_sym_640 u (e * R)) := by
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact ENNReal.toReal_nonneg
  obtain ⟨hF, G', hG', h_step_20820⟩ := aux_lem_53 hψ he he0.ne'
  obtain ⟨h_step_2663, hinv⟩ := aux_lem_182 hF (2 * (e * R) + 1)
  have hinv' : X ^ (2 * (e * R)) ∣ h_step_2663 * F - 1 := (pow_dvd_pow X (Nat.le_succ _)).trans hinv
  have h_step_24268 : h_step_2663.coeff 0 ≠ 0 := by
    have h := Polynomial.X_pow_dvd_iff.mp hinv 0 (Nat.succ_pos _)
    rw [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_one_zero, sub_eq_zero] at h
    exact left_ne_zero_of_mul_eq_one h
  set w₀ := G' * h_step_2663 with h_step_39079
  have hw : G * h_step_2663 = X ^ e * w₀ := by rw [hG', h_step_39079]; ring
  have hw₀ : w₀.coeff 0 ≠ 0 := by
    rw [h_step_39079, Polynomial.mul_coeff_zero]
    exact mul_ne_zero h_step_20820 h_step_24268
  obtain ⟨Ψ, hΨ⟩ := matrix_lem_4 w₀ hw₀ e R
  set A : Fin e → M.Sub (Fin (2 * R)) := fun r => 𝔟.aux_sym_3864 (aux_sym_439 ((0 : K) : OnePoint K)) (2 * R) ⊓ aux_sym_640 (v r) R
    with hA
  set Φ := polyMatrixCoeffDef_14 (X ^ e * w₀) e R (2 * (e * R)) with hΦ
  have h_step_6662 : (AuxStruct26.Sub.aux_decl_151 A).map Φ ≤ aux_sym_640 u (e * R) :=
    le_of_poly_lem_36 (dvd_mul_right _ _) v u hvu A fun r => inf_le_right
  have h_step_31635 : (AuxStruct26.Sub.aux_decl_151 A).map Φ ≤
      (polyDef_86 F G (aux_sym_6382 F G) 𝔟).aux_sym_3864 (aux_sym_439 ((0 : K) : OnePoint K)) (2 * (e * R)) := by
    refine (finset_le_of_poly_lem _ A).trans (Finset.sup_le fun r _ => ?_)
    refine (AuxStruct26.Sub.aux_lem_91 _ inf_le_left).trans ?_
    have := le_of_poly_lem_71 𝔟 (h_step_2663 := h_step_2663) (by rw [hw]; exact dvd_mul_right _ _) hinv' r
    rwa [hw] at this
  calc ∑ r, aux_sym_3844.aux_sym_6360 (M := M) (A r) = aux_sym_3844.aux_sym_6360 (AuxStruct26.Sub.aux_decl_151 A : M.Sub (Fin (2 * R) × Fin e)) := (aux_sym_3844.sum_eq_lem_443 A).symm
    _ = aux_sym_3844.aux_sym_6360 (M := M) (((AuxStruct26.Sub.aux_decl_151 A).map Φ).map Ψ) := by rw [AuxStruct26.Sub.aux_eq_lem_195, hΨ, AuxStruct26.Sub.aux_lem_78]
    _ ≤ aux_sym_3844.aux_sym_6360 (M := M) ((AuxStruct26.Sub.aux_decl_151 A).map Φ) := aux_sym_3844.le_of_matrix_lem_64 _ _
    _ ≤ _ := aux_sym_3844.aux_sym_4351.monotone (le_inf h_step_31635 h_step_6662)

end aux_sym_10207.AuxNs1905.PolyMatrixNs22
