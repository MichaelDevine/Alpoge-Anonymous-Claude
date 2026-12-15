module
public import Proofs.CoreArithmetic.MatrixLinearNs760MatrixCoeff10
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleDirectedCoreArithmeticEq

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.CoreArithmeticNs460
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 ArtinDedekindLSeries.MatrixLinearNs760

variable {K : Type} [Field K]

def coreArithmeticDef_1000 (D : ℕ) (a b : K[X]) : K[X] →ₗ[K] K[X] where
  toFun p := ∑ i ∈ Finset.range (D + 1), C (p.coeff i) * a ^ i * b ^ (D - i)
  map_add' p q := by simp only [coeff_add, C_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [smul_eq_C_mul, coeff_C_mul, C_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem coeff_sum_mem_lem_6 (D : ℕ) (a b p : K[X]) :
    coreArithmeticDef_1000 D a b p = ∑ i ∈ Finset.range (D + 1), C (p.coeff i) * a ^ i * b ^ (D - i) := rfl

theorem coeff_nat_deg_sum_mem_lem_4 {p : K[X]} {N : ℕ} (h : p.natDegree < N) :
    p = ∑ i ∈ Finset.range N, p.coeff i • (X : K[X]) ^ i := by
  conv_lhs => rw [p.as_sum_range' N h]
  simp only [← smul_X_eq_monomial]

theorem core_arithmetic_eq_lem_8992 {D k : ℕ} (a b : K[X]) (hk : k ≤ D) :
    coreArithmeticDef_1000 D a b (X ^ k) = a ^ k * b ^ (D - k) := by
  rw [coeff_sum_mem_lem_6, Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [coeff_X_pow, hi]
  · intro hk'
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) hk'

theorem core_arithmetic_eq_of_nat_deg_lem_8 {D D' : ℕ} (a b : K[X]) {p q : K[X]} (hp : p.natDegree ≤ D)
    (hq : q.natDegree ≤ D') : coreArithmeticDef_1000 (D + D') a b (p * q) = coreArithmeticDef_1000 D a b p * coreArithmeticDef_1000 D' a b q := by
  have hL : ∀ i ∈ Finset.range (D + 1), ∀ j ∈ Finset.range (D' + 1),
      coreArithmeticDef_1000 (D + D') a b ((p.coeff i • X ^ i) * (q.coeff j • X ^ j)) =
        coreArithmeticDef_1000 D a b (p.coeff i • X ^ i) * coreArithmeticDef_1000 D' a b (q.coeff j • X ^ j) := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    rw [smul_mul_smul_comm, ← pow_add, map_smul, map_smul, map_smul, core_arithmetic_eq_lem_8992 _ _ (by omega),
      core_arithmetic_eq_lem_8992 _ _ (by omega), core_arithmetic_eq_lem_8992 _ _ (by omega), smul_mul_smul_comm]
    congr 1
    rw [show D + D' - (i + j) = (D - i) + (D' - j) by omega, pow_add, pow_add]
    ring
  rw [coeff_nat_deg_sum_mem_lem_4 (N := D + 1) (p := p) (by omega), coeff_nat_deg_sum_mem_lem_4 (N := D' + 1) (p := q) (by omega),
    Finset.sum_mul_sum]
  simp only [map_sum]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hL i hi j hj

theorem nat_deg_le_lem_218 {D k : ℕ} {a b : K[X]} (ha : a.natDegree ≤ k) (hb : b.natDegree ≤ k)
    (p : K[X]) : (coreArithmeticDef_1000 D a b p).natDegree ≤ k * D := by
  rw [coeff_sum_mem_lem_6]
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

theorem core_arithmetic_eq_of_nat_deg_lem_26 {k : ℕ} (a b : K[X]) {P : K[X]} (hP : P.natDegree ≤ k) (i : ℕ) :
    coreArithmeticDef_1000 (k * i) a b (P ^ i) = coreArithmeticDef_1000 k a b P ^ i := by
  induction i with
  | zero => simp [coeff_sum_mem_lem_6]
  | succ i ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ, core_arithmetic_eq_of_nat_deg_lem_8 a b (natDegree_pow_le.trans (by rw [mul_comm]; gcongr)) hP, ih]

theorem core_arithmetic_eq_of_nat_deg_lem_16 {D k : ℕ} (a b : K[X]) {P Q p : K[X]} (hP : P.natDegree ≤ k) (hQ : Q.natDegree ≤ k) :
    coreArithmeticDef_1000 (k * D) a b (coreArithmeticDef_1000 D P Q p) = coreArithmeticDef_1000 D (coreArithmeticDef_1000 k a b P) (coreArithmeticDef_1000 k a b Q) p := by
  rw [coeff_sum_mem_lem_6 D P Q, coeff_sum_mem_lem_6 D (coreArithmeticDef_1000 k a b P), map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [mul_assoc, C_mul', map_smul, show k * D = k * i + k * (D - i) by rw [← mul_add]; congr 1; omega,
    core_arithmetic_eq_of_nat_deg_lem_8 a b (natDegree_pow_le.trans (by rw [mul_comm]; gcongr))
      (natDegree_pow_le.trans (by rw [mul_comm]; gcongr)), core_arithmetic_eq_of_nat_deg_lem_26 a b hP, core_arithmetic_eq_of_nat_deg_lem_26 a b hQ, mul_assoc, C_mul']


theorem matrix_nat_deg_le_lem_10 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (matrixMatrixDef_274 g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem core_arithmetic_eq_of_matrix_lem_98 (a b : K[X]) (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    coreArithmeticDef_1000 1 a b (matrixMatrixDef_274 g i) = C (g i 0) * a + C (g i 1) * b := by
  simp [coeff_sum_mem_lem_6, Finset.sum_range_succ, matrixMatrixDef_274]
  ring

theorem polynomial_rings_eq_of_matrix_lem_54 (g' g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    matrixMatrixDef_274 (g' * g) i = C (g' i 0) * matrixMatrixDef_274 g 0 + C (g' i 1) * matrixMatrixDef_274 g 1 := by
  simp only [matrixMatrixDef_274, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul]
  ring

theorem matrix_nat_deg_le_lem_6 {D : ℕ} {u : K[X]} (hu : u.natDegree ≤ D) : coreArithmeticDef_1000 D X 1 u = u := by
  rw [coeff_sum_mem_lem_6]
  conv_rhs => rw [u.as_sum_range' (D + 1) (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, C_mul_X_pow_eq_monomial]

theorem matrix_eq_of_nat_deg_lem_4 (g : GL (Fin 2) K) {D : ℕ} {u : K[X]} (hu : u.natDegree ≤ D) :
    coreArithmeticDef_1000 D (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 0) (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 1)
      (coreArithmeticDef_1000 D (matrixMatrixDef_274 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
        (matrixMatrixDef_274 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u) = u := by
  have h := core_arithmetic_eq_of_nat_deg_lem_16 (k := 1) (D := D) (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 0)
    (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 1) (p := u)
    (matrix_nat_deg_le_lem_10 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
    (matrix_nat_deg_le_lem_10 ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1)
  rw [one_mul] at h
  rw [h, core_arithmetic_eq_of_matrix_lem_98, core_arithmetic_eq_of_matrix_lem_98, ← polynomial_rings_eq_of_matrix_lem_54, ← polynomial_rings_eq_of_matrix_lem_54, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h0 : matrixMatrixDef_274 (1 : Matrix (Fin 2) (Fin 2) K) 0 = X := by simp [matrixMatrixDef_274]
  have h1 : matrixMatrixDef_274 (1 : Matrix (Fin 2) (Fin 2) K) 1 = 1 := by simp [matrixMatrixDef_274]
  rw [h0, h1, matrix_nat_deg_le_lem_6 hu]

theorem matrix_prop_lem_40 (g : GL (Fin 2) K) {q : K[X]} {m : ℕ} (h : CoreArithmeticDirectedNs.CoreArithmeticDirectedNs2 q m) :
    CoreArithmeticDirectedNs.CoreArithmeticDirectedNs2
      (coreArithmeticDef_1000 m (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 0) (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 1) q) m := by
  induction h with
  | one =>
    have : coreArithmeticDef_1000 0 (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 0) (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 1) 1 = 1 := by
      simp [coeff_sum_mem_lem_6]
    rw [this]
    exact CoreArithmeticDirectedNs.CoreArithmeticDirectedNs2.one
  | @cons α β hαβ q m hq ih =>
    have e1 : coreArithmeticDef_1000 (m + 1) (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 0) (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 1)
        ((C α * X + C β) * q) =
        coreArithmeticDef_1000 1 (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 0) (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) *
          coreArithmeticDef_1000 m (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 0) (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 1) q := by
      rw [show m + 1 = 1 + m by omega]
      exact core_arithmetic_eq_of_nat_deg_lem_8 _ _ natDegree_linear_le hq.nat_deg_abs_le_lem_2
    have e2 : coreArithmeticDef_1000 1 (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 0) (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) =
        C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) := by
      simp [coeff_sum_mem_lem_6, Finset.sum_range_succ, matrixMatrixDef_274]
      ring
    rw [e1, e2]
    refine CoreArithmeticDirectedNs.CoreArithmeticDirectedNs2.cons ?_ ih
    intro h0
    apply hαβ
    have h3 : coreArithmeticDef_1000 1 (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 0) (matrixMatrixDef_274 (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) = 0 := by
      rw [e2]
      simp only [Prod.mk_eq_zero] at h0
      rw [h0.1, h0.2]
      simp
    have h4 := matrix_eq_of_nat_deg_lem_4 g⁻¹ (D := 1) (u := C α * X + C β) natDegree_linear_le
    rw [inv_inv, h3, map_zero] at h4
    have ha := congrArg (fun p => Polynomial.coeff p 1) h4
    have hb := congrArg (fun p => Polynomial.coeff p 0) h4
    simp at ha hb
    simp [ha.symm, hb.symm]

def IsMatrixCoeffNatDegLtPred2 {ι : Type} (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem core_arithmetic_eq_of_nat_deg_lem_14 {n n' : ℕ} {ι : Type} (f : Fin n → K[X]) (T : K[X] →ₗ[K] K[X])
    (hf : ∀ k : Fin n, f k = T (X ^ (k : ℕ))) (h : ι → K[X]) (hh : ∀ j, (h j).natDegree < n) :
    IsMatrixCoeffNatDegLtPred2 f n' * IsMatrixCoeffNatDegLtPred2 h n = IsMatrixCoeffNatDegLtPred2 (fun j => T (h j)) n' := by
  ext r j
  simp only [IsMatrixCoeffNatDegLtPred2, Matrix.mul_apply]
  conv_rhs => rw [coeff_nat_deg_sum_mem_lem_4 (hh j), map_sum, finsetSum_coeff]
  rw [← Fin.sum_univ_eq_sum_range (fun k => (T ((h j).coeff k • X ^ k)).coeff r) n]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, coeff_smul, smul_eq_mul, hf, mul_comm]

theorem core_arithmetic_eq_of_matrix_lem_26 (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) :
    matrixDef_736 g e = IsMatrixCoeffNatDegLtPred2 (fun j : Fin e => coreArithmeticDef_1000 (e - 1) (matrixMatrixDef_274 g 0) (matrixMatrixDef_274 g 1) (X ^ (j : ℕ))) e := by
  ext i j
  simp only [matrixDef_736, IsMatrixCoeffNatDegLtPred2]
  rw [core_arithmetic_eq_lem_8992 _ _ (by have := j.isLt; omega)]

theorem core_arithmetic_eq_lem_23476 (q : K[X]) (e e' : ℕ) :
    matrixCoeffDef_6 q e e' = IsMatrixCoeffNatDegLtPred2 (fun j : Fin e => LinearMap.mulLeft K q (X ^ (j : ℕ))) e' := rfl

theorem core_arithmetic_eq_lem_11484 (F G : K[X]) (δ n : ℕ) :
    matrixCoeffDef_10 F G δ n = IsMatrixCoeffNatDegLtPred2 (fun i : Fin n => coreArithmeticDef_1000 (n - 1) G F (X ^ (i : ℕ))) (δ * (n - 1) + 1) := by
  ext k i
  simp only [matrixCoeffDef_10, IsMatrixCoeffNatDegLtPred2]
  rw [core_arithmetic_eq_lem_8992 _ _ (by have := i.isLt; omega)]

theorem core_arithmetic_eq_of_matrix_nat_deg_lem_2 (g : Matrix (Fin 2) (Fin 2) K) {u : K[X]} {m e : ℕ}
    (hu : u.natDegree + m ≤ e) :
    matrixDef_736 g e * matrixCoeffDef_6 u m e = matrixCoeffDef_6 (coreArithmeticDef_1000 (e - m) (matrixMatrixDef_274 g 0) (matrixMatrixDef_274 g 1) u) m e * matrixDef_736 g m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext _ j
    exact j.elim0
  rw [core_arithmetic_eq_of_matrix_lem_26, core_arithmetic_eq_of_matrix_lem_26, core_arithmetic_eq_lem_23476, core_arithmetic_eq_lem_23476,
    core_arithmetic_eq_of_nat_deg_lem_14 _ (coreArithmeticDef_1000 (e - 1) (matrixMatrixDef_274 g 0) (matrixMatrixDef_274 g 1)) (fun _ => rfl),
    core_arithmetic_eq_of_nat_deg_lem_14 _ (LinearMap.mulLeft K _) (fun _ => rfl)]
  · congr 1
    funext j
    have hj := j.isLt
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, show e - 1 = (e - m) + (m - 1) by omega,
      core_arithmetic_eq_of_nat_deg_lem_8 _ _ (by omega) (by rw [natDegree_X_pow]; omega)]
  · intro j
    have hj := j.isLt
    have := nat_deg_le_lem_218 (D := m - 1) (matrix_nat_deg_le_lem_10 g 0) (matrix_nat_deg_le_lem_10 g 1) (X ^ (j : ℕ))
    omega
  · intro j
    have hj := j.isLt
    rw [LinearMap.mulLeft_apply]
    have := natDegree_mul_le (p := u) (q := (X : K[X]) ^ (j : ℕ))
    rw [natDegree_X_pow] at this
    omega

theorem core_arithmetic_eq_of_matrix_nat_deg_lem (g : Matrix (Fin 2) (Fin 2) K) {F G : K[X]} {δ : ℕ}
    (hF : F.natDegree ≤ δ) (hG : G.natDegree ≤ δ) (n : ℕ) :
    matrixDef_736 g (δ * (n - 1) + 1) * matrixCoeffDef_10 F G δ n =
      matrixCoeffDef_10 (coreArithmeticDef_1000 δ (matrixMatrixDef_274 g 0) (matrixMatrixDef_274 g 1) F) (coreArithmeticDef_1000 δ (matrixMatrixDef_274 g 0) (matrixMatrixDef_274 g 1) G) δ n := by
  rw [core_arithmetic_eq_of_matrix_lem_26, core_arithmetic_eq_lem_11484, core_arithmetic_eq_lem_11484, core_arithmetic_eq_of_nat_deg_lem_14 _ _ (fun _ => rfl)]
  · congr 1
    funext i
    rw [Nat.add_sub_cancel, core_arithmetic_eq_of_nat_deg_lem_16 _ _ hG hF]
  · intro i
    have := nat_deg_le_lem_218 (D := n - 1) hG hF (X ^ (i : ℕ))
    omega

theorem core_arithmetic_eq_of_matrix_lem_472 (γ : Matrix (Fin 2) (Fin 2) K) (F G : K[X]) (δ n : ℕ) :
    matrixCoeffDef_10 F G δ n * matrixDef_736 γ n =
      matrixCoeffDef_10 (C (γ 1 0) * G + C (γ 1 1) * F) (C (γ 0 0) * G + C (γ 0 1) * F) δ n := by
  rw [core_arithmetic_eq_lem_11484, core_arithmetic_eq_lem_11484, core_arithmetic_eq_of_matrix_lem_26, core_arithmetic_eq_of_nat_deg_lem_14 _ _ (fun _ => rfl)]
  · congr 1
    funext j
    have h := core_arithmetic_eq_of_nat_deg_lem_16 (k := 1) (D := n - 1) G F (p := X ^ (j : ℕ)) (matrix_nat_deg_le_lem_10 γ 0)
      (matrix_nat_deg_le_lem_10 γ 1)
    rw [one_mul] at h
    rw [h, core_arithmetic_eq_of_matrix_lem_98, core_arithmetic_eq_of_matrix_lem_98]
  · intro j
    have hj := j.isLt
    have := nat_deg_le_lem_218 (D := n - 1) (matrix_nat_deg_le_lem_10 γ 0) (matrix_nat_deg_le_lem_10 γ 1) (X ^ (j : ℕ))
    omega

theorem matrix_eq_of_nat_deg_lem (α β : GL (Fin 2) K) {F G : K[X]} {δ : ℕ} (hF : F.natDegree ≤ δ)
    (hG : G.natDegree ≤ δ) {n e : ℕ} {u : K[X]} (hu : u.natDegree + (δ * (n - 1) + 1) ≤ e) :
    matrixDef_736 (β : Matrix (Fin 2) (Fin 2) K) e * (matrixCoeffDef_6 u (δ * (n - 1) + 1) e * matrixCoeffDef_10 F G δ n) =
      matrixCoeffDef_6 (coreArithmeticDef_1000 (e - (δ * (n - 1) + 1)) (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 0)
          (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 1) u) (δ * (n - 1) + 1) e *
        (matrixCoeffDef_10
            (C ((α⁻¹ : GL (Fin 2) K) 1 0) * coreArithmeticDef_1000 δ (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 0)
                (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 1) G +
              C ((α⁻¹ : GL (Fin 2) K) 1 1) * coreArithmeticDef_1000 δ (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 0)
                (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 1) F)
            (C ((α⁻¹ : GL (Fin 2) K) 0 0) * coreArithmeticDef_1000 δ (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 0)
                (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 1) G +
              C ((α⁻¹ : GL (Fin 2) K) 0 1) * coreArithmeticDef_1000 δ (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 0)
                (matrixMatrixDef_274 (β : Matrix (Fin 2) (Fin 2) K) 1) F) δ n *
          matrixDef_736 (α : Matrix (Fin 2) (Fin 2) K) n) := by
  rw [← Matrix.mul_assoc, core_arithmetic_eq_of_matrix_nat_deg_lem_2 _ hu, Matrix.mul_assoc, core_arithmetic_eq_of_matrix_nat_deg_lem _ hF hG,
    ← core_arithmetic_eq_of_matrix_lem_472, Matrix.mul_assoc, ← polynomial_rings_eq_of_matrix_lem_104, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    matrix_det_coeff_ne_zero_lem, Matrix.mul_one]

end ArtinDedekindLSeries.CoreArithmeticNs460
