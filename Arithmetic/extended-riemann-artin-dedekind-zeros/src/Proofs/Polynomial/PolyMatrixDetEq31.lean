module
public import Proofs.Polynomial.PolyMatrixZmodEq3
public import Proofs.Polynomial.PolyMatrixFinsetEq
public import Proofs.Polynomial.PolyMatrixFinset13
public import Proofs.Measure.MeasurePolyMatrixEq22
public import Proofs.Measure.MeasurePolyMatrixEq15
public import Proofs.Polynomial.PolyMatrixFinset9
public import Proofs.MvPolynomial.MvpolyPolyMatrix161

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs2875

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

namespace PolyMatrixNs10

theorem coeff_sum_eq_of_poly_lem_4 {K : Type} [CommRing K] (Q G : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * Polynomial.X ^ (j : ℕ)).coeff r * G.coeff j = (Q * G).coeff r := by
  rw [mul_comm Q G, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => G.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * Polynomial.X ^ j).coeff r * G.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem eq_of_poly_lem_241 {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    polyMatrixCoeffDef_3 Q n n * polyMatrixCoeffDef_3 R n n = polyMatrixCoeffDef_3 (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, polyMatrixCoeffDef_3]
  rw [coeff_sum_eq_of_poly_lem_4 Q (R * Polynomial.X ^ (i : ℕ)) r.2, mul_assoc]

theorem eq_of_poly_lem_11 (q : ℤ[X]) (e e' : ℕ) :
    aux_sym_9362 ℚ (polyMatrixCoeffDef_3 q e e') = polyMatrixCoeffDef_3 (q.map (Int.castRingHom ℚ)) e e' := by
  rw [← aux_sym_10033.eq_of_poly_ring_hom_lem_10]
  rfl

theorem aux_le_lem_3167 {R : Type} [CommRing R] {N : AuxStruct26 R} {ι J : Type} [Fintype ι] [Fintype J]
    [DecidableEq ι] [DecidableEq J] (v : J) (T : J → N.Sub ι) :
    (T v).map (aux_sym_10991 R (fun i : ι => (i, v)))ᵀ ≤ AuxStruct26.Sub.aux_decl_151 T := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
  refine AuxStruct26.Sub.aux_sym_46.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    convert hx using 1
    funext i
    rw [aux_sym_9294, Finset.sum_eq_single i]
    · simp [aux_sym_10991, Matrix.transpose_apply]
    · intro c _ hc
      simp [aux_sym_10991, Matrix.transpose_apply, Ne.symm hc]
    · simp
  · have h0 : (fun i => aux_sym_47 N.W (aux_sym_10991 R (fun i : ι => (i, v)))ᵀ x (i, j)) = 0 := by
      funext i
      rw [aux_sym_9294]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [aux_sym_10991, Matrix.transpose_apply, hj]
    rw [h0]
    exact (T j).1.zero_mem

theorem aux_eq_lem_12701 {b k : ℕ} (m : Fin k) :
    matrixDef_59 (Fin b) m * (aux_sym_10991 ℤ (fun i : Fin b => (i, m)))ᵀ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, m)]
  · by_cases h : i = i' <;> simp [matrixDef_59, aux_sym_10991, Matrix.transpose_apply, h]
  · intro c _ hc
    simp [matrixDef_59, aux_sym_10991, Matrix.transpose_apply, hc]
  · simp

theorem aux_eq_zero_lem_1609 {b k : ℕ} (m : Fin k) :
    low (Fin b) m * (aux_sym_10991 ℤ (fun i : Fin b => (i, m)))ᵀ = 0 := by
  ext p i
  rw [low, Matrix.diagonal_mul]
  by_cases h : p = (i, m)
  · subst h
    simp
  · simp [aux_sym_10991, Matrix.transpose_apply, h]

theorem aux_eq_lem_4382 {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k) (b e : ℕ) (v : Fin k) :
    aux_sym_10991 ℤ (fun i : Fin b => (i, v)) * F.matrixDef_120 b e = matrixDef_289 (F.node v) b e := by
  ext j n
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, v)]
  · simp [aux_sym_10991, AuxNs5834.matrixDef_120, matrixDef_289]
  · intro c _ hc
    simp [aux_sym_10991, hc]
  · simp

end PolyMatrixNs10

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

namespace PolyMatrixNs10

theorem aux_sym_3134 (m : Fin k) : F.E.g m = !![1, -(F.node m : ℚ); 0, 1] := by
  rw [F.E.cast m, F.fld_1395 m]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aux_sym_10207.aux_sym_4778.aux_sym_3825, aux_sym_9362]

theorem aux_le_lem_1721 (𝔟 : AuxNs4727 A.M) (b e : ℕ) (m : Fin k) :
    (𝔟.b e).map (aux_sym_9362 ℚ (matrixDef_289 (F.node m) b e)) ≤ 𝔟.aux_sym_3864 (F.E.g m) b := by
  rw [aux_eq_lem_889, ← aux_sym_3134 F m, matrixDef_76, ← AuxStruct26.Sub.aux_eq_lem_195]
  have hu : IsUnit (matrixDef_277 (F.E.g m) e).det :=
    isUnit_iff_ne_zero.mpr (aux_sym_10033.AuxNs1672.det_ne_zero_of_matrix_lem_22 (F.E.det m) e)
  rw [AuxStruct26.Sub.eq_of_matrix_lem_882 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]
  unfold AuxNs4727.aux_sym_3864
  exact le_iSup (fun e => ((𝔟.b e).aux_sym_254 (matrixDef_277 (F.E.g m) e)).map (trunc ℚ b e)) e

end PolyMatrixNs10

open PolyMatrixNs10 in
theorem aux_le_lem_6544 (ℓ : Nat.Primes) (𝔟 : AuxNs4727 A.M) (b e : ℕ) (m : Fin k) :
    auxDef_11742 F ℓ 𝔟 b e m ≤ auxDef_12528 F ℓ 𝔟 b m :=
  (A.aux_sym_6195 ℓ _ _).trans ((A.aux_sym_2528 ℓ).monotone (aux_le_lem_1721 F 𝔟 b e m))

open PolyMatrixNs10 in
theorem aux_le_lem_8636 (ℓ : Nat.Primes) (𝔟 : AuxNs4727 A.M) (b e : ℕ) :
    auxDef_1100 F ℓ 𝔟 b e ≤ AuxStruct26.Sub.aux_decl_151 (auxDef_12528 F ℓ 𝔟 b) := by
  rw [AuxStruct26.Sub.aux_eq_lem_78]
  refine Finset.le_inf fun v _ => ?_
  rw [← AuxStruct26.Sub.iff_of_matrix_lem_7]
  unfold auxDef_1100
  rw [AuxStruct26.Sub.aux_eq_lem_195, aux_eq_lem_4382]
  exact aux_le_lem_6544 F ℓ 𝔟 b e v

open PolyMatrixNs10 in
theorem aux_le_lem_10247 (ℓ : Nat.Primes) (𝔟 : AuxNs4727 A.M) (b i : ℕ) :
    auxDef_14229 F ℓ 𝔟 b i ≤ AuxStruct26.Sub.aux_decl_151 (auxDef_12528 F ℓ 𝔟 b) := by
  unfold auxDef_14229
  refine AuxStruct26.Sub.aux_le_lem_84 fun v => ?_
  unfold auxDef_12528
  refine (A.aux_sym_6195 ℓ _ _).trans ((A.aux_sym_2528 ℓ).monotone ?_)
  rw [eq_of_poly_lem_11]
  exact 𝔟.aux_lem_29262 (F.E.det v) _ b

open PolyMatrixNs10 PolyMatrixNs21 in
theorem aux_le_lem_8820 (ℓ : Nat.Primes) (𝔟 : AuxNs4727 A.M) {b i : ℕ} (aux_sym_6026 : b ≤ i) {e' e : ℕ}
    (he : e' + k * b ≤ e) (m : Fin k) :
    (auxDef_11742 F ℓ 𝔟 b e' m ⊔ (auxDef_12528 F ℓ 𝔟 b m).map (polyMatrixCoeffDef_3 (polyFinsetProdDef_12 F b i m) b b)).map
        (polyMatrixCoeffDef_3 (polyFinsetProdDef_13 F b m) b b) ≤
      ((auxDef_1100 F ℓ 𝔟 b e ⊔ auxDef_14229 F ℓ 𝔟 b i) ⊓ AuxStruct26.Sub.aux_sym_254 (low (Fin b) m) ⊥).map
        (matrixDef_59 (Fin b) m) := by
  have hB : (A.aux_sym_2528 ℓ (𝔟.b e')).map (polyMatrixCoeffDef_3 (polyFinsetProdDef_17 F b m) e' e) ≤ A.aux_sym_2528 ℓ (𝔟.b e) := by
    refine (A.aux_sym_6195 ℓ _ _).trans ((A.aux_sym_2528 ℓ).monotone ?_)
    rw [eq_of_poly_lem_11]
    refine aux_sym_10033.AuxNs777.le_of_poly_lem_65 𝔟.sat.mul fun j hj => ?_
    exact lt_of_le_of_lt (by simpa using Polynomial.natDegree_map_le)
      (poly_lt_lem_9 F b he m j hj)
  rw [AuxStruct26.Sub.of_matrix_lem_4]
  refine sup_le ?_ ?_
  · have h1 : (A.aux_sym_2528 ℓ (𝔟.b e')).map (F.matrixDef_120 b e * polyMatrixCoeffDef_3 (polyFinsetProdDef_17 F b m) e' e) ≤ auxDef_1100 F ℓ 𝔟 b e := by
      unfold auxDef_1100
      rw [← AuxStruct26.Sub.aux_eq_lem_195]
      exact AuxStruct26.Sub.aux_lem_91 _ hB
    have h2 : (A.aux_sym_2528 ℓ (𝔟.b e')).map (F.matrixDef_120 b e * polyMatrixCoeffDef_3 (polyFinsetProdDef_17 F b m) e' e) ≤
        AuxStruct26.Sub.aux_sym_254 (low (Fin b) m) ⊥ := by
      rw [← AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_eq_lem_195, ← Matrix.mul_assoc,
        aux_eq_zero_lem_1705 F b he m, AuxStruct26.Sub.matrix_eq_lem_244]
    calc (auxDef_11742 F ℓ 𝔟 b e' m).map (polyMatrixCoeffDef_3 (polyFinsetProdDef_13 F b m) b b) =
          ((A.aux_sym_2528 ℓ (𝔟.b e')).map (F.matrixDef_120 b e * polyMatrixCoeffDef_3 (polyFinsetProdDef_17 F b m) e' e)).map (matrixDef_59 (Fin b) m) := by
          unfold auxDef_11742
          rw [AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.aux_eq_lem_195, ← Matrix.mul_assoc, aux_lem_27052 F b he m]
      _ ≤ _ := AuxStruct26.Sub.aux_lem_91 _ (le_inf (h1.trans le_sup_left) h2)
  · have h1 : ((auxDef_12528 F ℓ 𝔟 b m).map (polyMatrixCoeffDef_3 (aux_sym_4709 F i m) b b)).map (aux_sym_10991 ℤ (fun j : Fin b => (j, m)))ᵀ ≤
        auxDef_14229 F ℓ 𝔟 b i :=
      aux_le_lem_3167 m (fun v => (auxDef_12528 F ℓ 𝔟 b v).map (polyMatrixCoeffDef_3 (aux_sym_4709 F i v) b b))
    have h2 : ((auxDef_12528 F ℓ 𝔟 b m).map (polyMatrixCoeffDef_3 (aux_sym_4709 F i m) b b)).map (aux_sym_10991 ℤ (fun j : Fin b => (j, m)))ᵀ ≤
        AuxStruct26.Sub.aux_sym_254 (low (Fin b) m) ⊥ := by
      rw [← AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_eq_lem_195, aux_eq_zero_lem_1609, AuxStruct26.Sub.matrix_eq_lem_244]
    calc ((auxDef_12528 F ℓ 𝔟 b m).map (polyMatrixCoeffDef_3 (polyFinsetProdDef_12 F b i m) b b)).map (polyMatrixCoeffDef_3 (polyFinsetProdDef_13 F b m) b b) =
          (((auxDef_12528 F ℓ 𝔟 b m).map (polyMatrixCoeffDef_3 (aux_sym_4709 F i m) b b)).map
            (aux_sym_10991 ℤ (fun j : Fin b => (j, m)))ᵀ).map (matrixDef_59 (Fin b) m) := by
          have hM : matrixDef_59 (Fin b) m * ((aux_sym_10991 ℤ (fun j : Fin b => (j, m)))ᵀ * polyMatrixCoeffDef_3 (aux_sym_4709 F i m) b b) =
              polyMatrixCoeffDef_3 (polyFinsetProdDef_13 F b m) b b * polyMatrixCoeffDef_3 (polyFinsetProdDef_12 F b i m) b b := by
            rw [← Matrix.mul_assoc, aux_eq_lem_12701, Matrix.one_mul, eq_of_poly_lem_241, aux_eq_lem_1339 F aux_sym_6026 m]
          simp only [AuxStruct26.Sub.aux_eq_lem_195]
          rw [hM]
      _ ≤ _ := AuxStruct26.Sub.aux_lem_91 _ (le_inf (h1.trans le_sup_right) h2)

end aux_sym_10207.aux_sym_4778.AuxNs2875
