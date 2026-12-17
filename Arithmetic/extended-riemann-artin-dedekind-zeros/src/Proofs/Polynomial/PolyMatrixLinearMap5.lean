module
public import Proofs.Polynomial.PolyMatrixEnnreal2
public import Proofs.Measure.MeasurePolyMatrixEq22
public import Proofs.Polynomial.PolyMatrixDetEq23

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs869
open aux_sym_4249 aux_sym_4249.aux_sym_10033 aux_sym_10207.AuxNs1905

variable {K : Type} [Field K]

def linearMapDef_42 (D : ℕ) (a b : K[X]) : K[X] →ₗ[K] K[X] where
  toFun p := ∑ i ∈ Finset.range (D + 1), C (p.coeff i) * a ^ i * b ^ (D - i)
  map_add' p q := by simp only [coeff_add, C_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [smul_eq_C_mul, coeff_C_mul, C_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem finset_coeff_eq_of_poly_lem (D : ℕ) (a b p : K[X]) :
    linearMapDef_42 D a b p = ∑ i ∈ Finset.range (D + 1), C (p.coeff i) * a ^ i * b ^ (D - i) := rfl

theorem poly_finset_eq_lem_2 {p : K[X]} {N : ℕ} (h : p.natDegree < N) :
    p = ∑ i ∈ Finset.range N, p.coeff i • (X : K[X]) ^ i := by
  conv_lhs => rw [p.as_sum_range' N h]
  simp only [← smul_X_eq_monomial]

theorem eq_of_poly_lem_96 {D k : ℕ} (a b : K[X]) (hk : k ≤ D) :
    linearMapDef_42 D a b (X ^ k) = a ^ k * b ^ (D - k) := by
  rw [finset_coeff_eq_of_poly_lem, Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [coeff_X_pow, hi]
  · intro hk'
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) hk'

theorem eq_of_poly_lem_82 {D D' : ℕ} (a b : K[X]) {p q : K[X]} (hp : p.natDegree ≤ D)
    (hq : q.natDegree ≤ D') : linearMapDef_42 (D + D') a b (p * q) = linearMapDef_42 D a b p * linearMapDef_42 D' a b q := by
  have hL : ∀ i ∈ Finset.range (D + 1), ∀ j ∈ Finset.range (D' + 1),
      linearMapDef_42 (D + D') a b ((p.coeff i • X ^ i) * (q.coeff j • X ^ j)) =
        linearMapDef_42 D a b (p.coeff i • X ^ i) * linearMapDef_42 D' a b (q.coeff j • X ^ j) := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    rw [smul_mul_smul_comm, ← pow_add, map_smul, map_smul, map_smul, eq_of_poly_lem_96 _ _ (by omega),
      eq_of_poly_lem_96 _ _ (by omega), eq_of_poly_lem_96 _ _ (by omega), smul_mul_smul_comm]
    congr 1
    rw [show D + D' - (i + j) = (D - i) + (D' - j) by omega, pow_add, pow_add]
    ring
  rw [poly_finset_eq_lem_2 (N := D + 1) (p := p) (by omega), poly_finset_eq_lem_2 (N := D' + 1) (p := q) (by omega),
    Finset.sum_mul_sum]
  simp only [map_sum]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hL i hi j hj

theorem poly_le_lem_142 {D k : ℕ} {a b : K[X]} (ha : a.natDegree ≤ k) (hb : b.natDegree ≤ k)
    (p : K[X]) : (linearMapDef_42 D a b p).natDegree ≤ k * D := by
  rw [finset_coeff_eq_of_poly_lem]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  calc (C (p.coeff i) * a ^ i * b ^ (D - i)).natDegree
      ≤ (C (p.coeff i) * a ^ i).natDegree + (b ^ (D - i)).natDegree := natDegree_mul_le
    _ ≤ (a ^ i).natDegree + (b ^ (D - i)).natDegree := by
        gcongr
        exact natDegree_C_mul_le _ _
    _ ≤ i * a.natDegree + (D - i) * b.natDegree := by
        gcongr <;> exact natDegree_pow_le
    _ ≤ i * k + (D - i) * k := by gcongr
    _ = k * D := by rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]

theorem eq_of_poly_lem_289 {k : ℕ} (a b : K[X]) {P : K[X]} (hP : P.natDegree ≤ k) (i : ℕ) :
    linearMapDef_42 (k * i) a b (P ^ i) = linearMapDef_42 k a b P ^ i := by
  induction i with
  | zero => simp [finset_coeff_eq_of_poly_lem]
  | succ i ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ, eq_of_poly_lem_82 a b (natDegree_pow_le.trans (by rw [mul_comm]; gcongr)) hP, ih]

theorem eq_of_poly_lem_136 {D k : ℕ} (a b : K[X]) {P Q p : K[X]} (hP : P.natDegree ≤ k) (hQ : Q.natDegree ≤ k) :
    linearMapDef_42 (k * D) a b (linearMapDef_42 D P Q p) = linearMapDef_42 D (linearMapDef_42 k a b P) (linearMapDef_42 k a b Q) p := by
  rw [finset_coeff_eq_of_poly_lem D P Q, finset_coeff_eq_of_poly_lem D (linearMapDef_42 k a b P), map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [mul_assoc, C_mul', map_smul, show k * D = k * i + k * (D - i) by rw [← mul_add]; congr 1; omega,
    eq_of_poly_lem_82 a b (natDegree_pow_le.trans (by rw [mul_comm]; gcongr))
      (natDegree_pow_le.trans (by rw [mul_comm]; gcongr)), eq_of_poly_lem_289 a b hP, eq_of_poly_lem_289 a b hQ, mul_assoc, C_mul']


theorem poly_le_of_matrix_lem_4 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (polyMatrixDef_9 g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem eq_of_poly_matrix_lem_2 (a b : K[X]) (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    linearMapDef_42 1 a b (polyMatrixDef_9 g i) = C (g i 0) * a + C (g i 1) * b := by
  simp [finset_coeff_eq_of_poly_lem, Finset.sum_range_succ, polyMatrixDef_9]
  ring

theorem eq_of_matrix_lem_269 (g' g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    polyMatrixDef_9 (g' * g) i = C (g' i 0) * polyMatrixDef_9 g 0 + C (g' i 1) * polyMatrixDef_9 g 1 := by
  simp only [polyMatrixDef_9, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul]
  ring

theorem eq_of_poly_lem_242 {D : ℕ} {u : K[X]} (hu : u.natDegree ≤ D) : linearMapDef_42 D X 1 u = u := by
  rw [finset_coeff_eq_of_poly_lem]
  conv_rhs => rw [u.as_sum_range' (D + 1) (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, C_mul_X_pow_eq_monomial]

theorem matrix_eq_of_poly_lem_3 (g : GL (Fin 2) K) {D : ℕ} {u : K[X]} (hu : u.natDegree ≤ D) :
    linearMapDef_42 D (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 0) (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 1)
      (linearMapDef_42 D (polyMatrixDef_9 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
        (polyMatrixDef_9 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u) = u := by
  have h := eq_of_poly_lem_136 (k := 1) (D := D) (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 0)
    (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 1) (p := u)
    (poly_le_of_matrix_lem_4 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
    (poly_le_of_matrix_lem_4 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1)
  rw [one_mul] at h
  rw [h, eq_of_poly_matrix_lem_2, eq_of_poly_matrix_lem_2, ← eq_of_matrix_lem_269, ← eq_of_matrix_lem_269, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h0 : polyMatrixDef_9 (1 : Matrix (Fin 2) (Fin 2) K) 0 = X := by simp [polyMatrixDef_9]
  have h1 : polyMatrixDef_9 (1 : Matrix (Fin 2) (Fin 2) K) 1 = 1 := by simp [polyMatrixDef_9]
  rw [h0, h1, eq_of_poly_lem_242 hu]

theorem matrix_of_poly_lem_5 (g : GL (Fin 2) K) {q : K[X]} {m : ℕ} (h : AuxNs1519.AuxNs2146 q m) :
    AuxNs1519.AuxNs2146
      (linearMapDef_42 m (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 0) (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 1) q) m := by
  induction h with
  | one =>
    have : linearMapDef_42 0 (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 0) (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 1) 1 = 1 := by
      simp [finset_coeff_eq_of_poly_lem]
    rw [this]
    exact AuxNs1519.AuxNs2146.one
  | @cons α β hαβ q m hq ih =>
    have e1 : linearMapDef_42 (m + 1) (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 0) (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 1)
        ((C α * X + C β) * q) =
        linearMapDef_42 1 (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 0) (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) *
          linearMapDef_42 m (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 0) (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 1) q := by
      rw [show m + 1 = 1 + m by omega]
      exact eq_of_poly_lem_82 _ _ natDegree_linear_le hq.poly_le_lem_3
    have e2 : linearMapDef_42 1 (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 0) (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) =
        C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) := by
      simp [finset_coeff_eq_of_poly_lem, Finset.sum_range_succ, polyMatrixDef_9]
      ring
    rw [e1, e2]
    refine AuxNs1519.AuxNs2146.cons ?_ ih
    intro h0
    apply hαβ
    have h3 : linearMapDef_42 1 (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 0) (polyMatrixDef_9 (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) = 0 := by
      rw [e2]
      simp only [Prod.mk_eq_zero] at h0
      rw [h0.1, h0.2]
      simp
    have h4 := matrix_eq_of_poly_lem_3 g⁻¹ (D := 1) (u := C α * X + C β) natDegree_linear_le
    rw [inv_inv, h3, map_zero] at h4
    have ha := congrArg (fun p => Polynomial.coeff p 1) h4
    have hb := congrArg (fun p => Polynomial.coeff p 0) h4
    simp at ha hb
    simp [ha.symm, hb.symm]

def polyMatrixCoeffDef_11 {ι : Type} (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem eq_of_poly_linear_map_lem_5 {n n' : ℕ} {ι : Type} (f : Fin n → K[X]) (T : K[X] →ₗ[K] K[X])
    (hf : ∀ k : Fin n, f k = T (X ^ (k : ℕ))) (h : ι → K[X]) (hh : ∀ j, (h j).natDegree < n) :
    polyMatrixCoeffDef_11 f n' * polyMatrixCoeffDef_11 h n = polyMatrixCoeffDef_11 (fun j => T (h j)) n' := by
  ext r j
  simp only [polyMatrixCoeffDef_11, Matrix.mul_apply]
  conv_rhs => rw [poly_finset_eq_lem_2 (hh j), map_sum, finsetSum_coeff]
  rw [← Fin.sum_univ_eq_sum_range (fun k => (T ((h j).coeff k • X ^ k)).coeff r) n]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, coeff_smul, smul_eq_mul, hf, mul_comm]

theorem eq_of_matrix_lem_37 (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) :
    matrixDef_277 g e = polyMatrixCoeffDef_11 (fun j : Fin e => linearMapDef_42 (e - 1) (polyMatrixDef_9 g 0) (polyMatrixDef_9 g 1) (X ^ (j : ℕ))) e := by
  ext i j
  simp only [matrixDef_277, polyMatrixCoeffDef_11]
  rw [eq_of_poly_lem_96 _ _ (by have := j.isLt; omega)]

theorem linear_map_eq_of_poly_lem_2 (q : K[X]) (e e' : ℕ) :
    polyMatrixCoeffDef_3 q e e' = polyMatrixCoeffDef_11 (fun j : Fin e => LinearMap.mulLeft K q (X ^ (j : ℕ))) e' := rfl

theorem eq_of_poly_lem_129 (F G : K[X]) (δ n : ℕ) :
    polyMatrixCoeffDef_5 F G δ n = polyMatrixCoeffDef_11 (fun i : Fin n => linearMapDef_42 (n - 1) G F (X ^ (i : ℕ))) (δ * (n - 1) + 1) := by
  ext k i
  simp only [polyMatrixCoeffDef_5, polyMatrixCoeffDef_11]
  rw [eq_of_poly_lem_96 _ _ (by have := i.isLt; omega)]

theorem of_poly_matrix_lem_3 (g : Matrix (Fin 2) (Fin 2) K) {u : K[X]} {m e : ℕ}
    (hu : u.natDegree + m ≤ e) :
    matrixDef_277 g e * polyMatrixCoeffDef_3 u m e = polyMatrixCoeffDef_3 (linearMapDef_42 (e - m) (polyMatrixDef_9 g 0) (polyMatrixDef_9 g 1) u) m e * matrixDef_277 g m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext _ j
    exact j.elim0
  rw [eq_of_matrix_lem_37, eq_of_matrix_lem_37, linear_map_eq_of_poly_lem_2, linear_map_eq_of_poly_lem_2,
    eq_of_poly_linear_map_lem_5 _ (linearMapDef_42 (e - 1) (polyMatrixDef_9 g 0) (polyMatrixDef_9 g 1)) (fun _ => rfl),
    eq_of_poly_linear_map_lem_5 _ (LinearMap.mulLeft K _) (fun _ => rfl)]
  · congr 1
    funext j
    have hj := j.isLt
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, show e - 1 = (e - m) + (m - 1) by omega,
      eq_of_poly_lem_82 _ _ (by omega) (by rw [natDegree_X_pow]; omega)]
  · intro j
    have hj := j.isLt
    have := poly_le_lem_142 (D := m - 1) (poly_le_of_matrix_lem_4 g 0) (poly_le_of_matrix_lem_4 g 1) (X ^ (j : ℕ))
    omega
  · intro j
    have hj := j.isLt
    rw [LinearMap.mulLeft_apply]
    have := natDegree_mul_le (p := u) (q := (X : K[X]) ^ (j : ℕ))
    rw [natDegree_X_pow] at this
    omega

theorem of_poly_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) {F G : K[X]} {δ : ℕ}
    (hF : F.natDegree ≤ δ) (hG : G.natDegree ≤ δ) (n : ℕ) :
    matrixDef_277 g (δ * (n - 1) + 1) * polyMatrixCoeffDef_5 F G δ n =
      polyMatrixCoeffDef_5 (linearMapDef_42 δ (polyMatrixDef_9 g 0) (polyMatrixDef_9 g 1) F) (linearMapDef_42 δ (polyMatrixDef_9 g 0) (polyMatrixDef_9 g 1) G) δ n := by
  rw [eq_of_matrix_lem_37, eq_of_poly_lem_129, eq_of_poly_lem_129, eq_of_poly_linear_map_lem_5 _ _ (fun _ => rfl)]
  · congr 1
    funext i
    rw [Nat.add_sub_cancel, eq_of_poly_lem_136 _ _ hG hF]
  · intro i
    have := poly_le_lem_142 (D := n - 1) hG hF (X ^ (i : ℕ))
    omega

theorem of_poly_matrix_lem_5 (γ : Matrix (Fin 2) (Fin 2) K) (F G : K[X]) (δ n : ℕ) :
    polyMatrixCoeffDef_5 F G δ n * matrixDef_277 γ n =
      polyMatrixCoeffDef_5 (C (γ 1 0) * G + C (γ 1 1) * F) (C (γ 0 0) * G + C (γ 0 1) * F) δ n := by
  rw [eq_of_poly_lem_129, eq_of_poly_lem_129, eq_of_matrix_lem_37, eq_of_poly_linear_map_lem_5 _ _ (fun _ => rfl)]
  · congr 1
    funext j
    have h := eq_of_poly_lem_136 (k := 1) (D := n - 1) G F (p := X ^ (j : ℕ)) (poly_le_of_matrix_lem_4 γ 0)
      (poly_le_of_matrix_lem_4 γ 1)
    rw [one_mul] at h
    rw [h, eq_of_poly_matrix_lem_2, eq_of_poly_matrix_lem_2]
  · intro j
    have hj := j.isLt
    have := poly_le_lem_142 (D := n - 1) (poly_le_of_matrix_lem_4 γ 0) (poly_le_of_matrix_lem_4 γ 1) (X ^ (j : ℕ))
    omega

theorem matrix_of_poly_lem (α β : GL (Fin 2) K) {F G : K[X]} {δ : ℕ} (hF : F.natDegree ≤ δ)
    (hG : G.natDegree ≤ δ) {n e : ℕ} {u : K[X]} (hu : u.natDegree + (δ * (n - 1) + 1) ≤ e) :
    matrixDef_277 (β : Matrix (Fin 2) (Fin 2) K) e * (polyMatrixCoeffDef_3 u (δ * (n - 1) + 1) e * polyMatrixCoeffDef_5 F G δ n) =
      polyMatrixCoeffDef_3 (linearMapDef_42 (e - (δ * (n - 1) + 1)) (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 0)
          (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 1) u) (δ * (n - 1) + 1) e *
        (polyMatrixCoeffDef_5
            (C ((α⁻¹ : GL (Fin 2) K) 1 0) * linearMapDef_42 δ (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 0)
                (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 1) G +
              C ((α⁻¹ : GL (Fin 2) K) 1 1) * linearMapDef_42 δ (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 0)
                (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 1) F)
            (C ((α⁻¹ : GL (Fin 2) K) 0 0) * linearMapDef_42 δ (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 0)
                (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 1) G +
              C ((α⁻¹ : GL (Fin 2) K) 0 1) * linearMapDef_42 δ (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 0)
                (polyMatrixDef_9 (β : Matrix (Fin 2) (Fin 2) K) 1) F) δ n *
          matrixDef_277 (α : Matrix (Fin 2) (Fin 2) K) n) := by
  rw [← Matrix.mul_assoc, of_poly_matrix_lem_3 _ hu, Matrix.mul_assoc, of_poly_matrix_lem _ hF hG,
    ← of_poly_matrix_lem_5, Matrix.mul_assoc, ← eq_of_matrix_lem_552, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    matrix_eq_lem_212, Matrix.mul_one]

end aux_sym_10207.AuxNs869
