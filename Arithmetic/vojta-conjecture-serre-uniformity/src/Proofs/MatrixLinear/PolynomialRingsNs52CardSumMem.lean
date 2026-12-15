module
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs178CombinatoricsGraphEq
public import Proofs.LinearRecurrence.PolynomialRingsNs10PolyMatrixCoeff
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open Arithmetic2.V.CombinatoricsGraphNs30

namespace MatrixLinearNs156
open scoped Matrix
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.LinearRecurrenceNs88 (polynomial_rings_prop_of_mvpoly_poly_lem_1126 polynomial_rings_prop_of_mvpoly_poly_lem_300 witt_subspace_prop_of_mvpoly_poly_lem_190 mvpoly_poly_le_lem_90 mvpoly_poly_eq_lem_34)

theorem card_sum_mem_of_mvpoly_poly_lem_10 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetSum s f).trans (Finset.sup_le fun i hi => (hf i hi).1.trans
    (Nat.le_add_right _ _)), ?_⟩
  have h := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.sum_le_of_mvpoly_poly_lem_54 s f
  have h' : ∑ i ∈ s, Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (f i) ≤ s.card * 2 ^ g := by
    have h₂ := Finset.sum_le_card_nsmul s (fun i => Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 (f i)) (2 ^ g) fun i hi => (hf i hi).2
    rwa [smul_eq_mul] at h₂
  have hc : s.card ≤ 2 ^ s.card := (Nat.lt_two_pow_self).le
  calc _ ≤ s.card * 2 ^ g := h.trans h'
    _ ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (g + s.card) := by rw [pow_add, mul_comm]

theorem mvpoly_poly_sum_mem_lem_32 {σ : Type} (n : ℕ) : Bounded2 n (n : MvPolynomial σ ℤ) := by
  have h : (n : MvPolynomial σ ℤ) = ∑ _i ∈ Finset.range n, 1 := by simp
  rw [h]
  simpa using card_sum_mem_of_mvpoly_poly_lem_10 (Finset.range n) (fun _ => (1 : MvPolynomial σ ℤ)) fun _ _ => mvpoly_poly_eq_lem_34 0

theorem mvpoly_poly_inj_le_lem_8 {σ : Type} (i : σ) : Bounded2 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [MvPolynomial.totalDegree_X], ?_⟩
  simp [MvPolynomial.support_X]

theorem mvpoly_poly_tot_deg_eq_lem_20 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (-P) := by
  refine ⟨by rw [MvPolynomial.totalDegree_neg]; exact hP.1, ?_⟩
  have h := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpoly_poly_supp_le_lem_90 P
  unfold Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.mvpolyPolySuppDef_48 at h
  rw [h]
  exact hP.2

theorem linear_recurrence_prop_of_mvpoly_poly_lem_10 {σ : Type} {N a b : ℕ} {A B : Matrix (Fin N) (Fin N) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, Bounded2 a (A i j)) (hB : ∀ i j, Bounded2 b (B i j)) (i k : Fin N) : Bounded2 (a + b + N) ((A * B) i k) := by
  rw [Matrix.mul_apply]
  simpa using card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ (fun j => A i j * B j k) fun j _ => polynomial_rings_prop_of_mvpoly_poly_lem_300 (hA i j) (hB j k)

def mvpolyPolyDef_1068 (N k : ℕ) : MvPolynomial (Fin N) ℤ := if h : k < N then MvPolynomial.X ⟨k, h⟩ else 1

def mvpolyPolyMatrixDef_132 (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℤ) :=
  fun i k => if (i : ℕ) + 1 = k then 1 else if (i : ℕ) + 1 = N then -MvPolynomial.X k else 0

def matrixCoeffDef_16 (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℤ) :=
  fun i j => ∑ k ∈ Finset.range (N + 1), (k * mvpolyPolyDef_1068 N k) * (mvpolyPolyMatrixDef_132 N ^ k) i j

def mvpolyPolyDef_1244 (N E : ℕ) : MvPolynomial (Fin N) ℤ := (matrixCoeffDef_16 N ^ E).trace

theorem matrix_linear_eq_lem_5324 (N k : ℕ) : Bounded2 1 (mvpolyPolyDef_1068 N k) := by
  unfold mvpolyPolyDef_1068
  split_ifs
  · exact mvpoly_poly_inj_le_lem_8 _
  · exact mvpoly_poly_eq_lem_34 1

theorem matrix_linear_eq_lem_8640 (N : ℕ) (i k : Fin N) : Bounded2 1 (mvpolyPolyMatrixDef_132 N i k) := by
  unfold mvpolyPolyMatrixDef_132
  split_ifs
  · exact mvpoly_poly_eq_lem_34 1
  · exact mvpoly_poly_tot_deg_eq_lem_20 (mvpoly_poly_inj_le_lem_8 k)
  · exact mvpoly_poly_le_lem_90 1

theorem matrix_linear_prop_lem_1566 (N k : ℕ) (i j : Fin N) :
    Bounded2 (k * (N + 1)) ((mvpolyPolyMatrixDef_132 N ^ k) i j) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact mvpoly_poly_eq_lem_34 _
    · exact mvpoly_poly_le_lem_90 _
  | succ k ih =>
    rw [pow_succ]
    have h := linear_recurrence_prop_of_mvpoly_poly_lem_10 (fun i j => ih i j) (matrix_linear_eq_lem_8640 N) i j
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by ring_nf; omega) h

theorem matrix_linear_prop_lem_2186 (N : ℕ) (i j : Fin N) :
    Bounded2 ((N + 1) * (N + 1) + (N + 1)) (matrixCoeffDef_16 N i j) := by
  unfold matrixCoeffDef_16
  have h := card_sum_mem_of_mvpoly_poly_lem_10 (g := (N + 1) * (N + 1)) (Finset.range (N + 1))
    (fun k => ((k : MvPolynomial (Fin N) ℤ) * mvpolyPolyDef_1068 N k) * (mvpolyPolyMatrixDef_132 N ^ k) i j) fun k hk => by
      have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_sum_mem_lem_32 k) (matrix_linear_eq_lem_5324 N k))
        (matrix_linear_prop_lem_1566 N k i j))
      nlinarith
  simpa using h

theorem matrix_linear_prop_lem_894 (N E : ℕ) (i j : Fin N) :
    Bounded2 (E * ((N + 1) * (N + 1) + (N + 1) + N)) ((matrixCoeffDef_16 N ^ E) i j) := by
  induction E generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact mvpoly_poly_eq_lem_34 _
    · exact mvpoly_poly_le_lem_90 _
  | succ E ih =>
    rw [pow_succ]
    have h := linear_recurrence_prop_of_mvpoly_poly_lem_10 (fun i j => ih i j) (matrix_linear_prop_lem_2186 N) i j
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by ring_nf; omega) h

theorem mvpoly_poly_matrix_eq_zero_lem_4 (N E : ℕ) : Bounded2 (E * ((N + 1) * (N + 1) + (N + 1) + N) + N) (mvpolyPolyDef_1244 N E) := by
  unfold mvpolyPolyDef_1244 Matrix.trace
  simpa using card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ (fun i => (matrixCoeffDef_16 N ^ E).diag i) fun i _ =>
    matrix_linear_prop_lem_894 N E i i


theorem nat_deg_eq_of_poly_lem {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (mvpolyPolyDef_1068 N k) * t ^ k = 0) :
    (mvpolyPolyMatrixDef_132 N).map φ *ᵥ (fun k : Fin N => t ^ (k : ℕ)) = t • fun k : Fin N => t ^ (k : ℕ) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hd : (i : ℕ) + 1 = N
  · have hk : ∀ k : Fin N, φ (mvpolyPolyMatrixDef_132 N i k) * t ^ (k : ℕ) = -(φ (MvPolynomial.X k) * t ^ (k : ℕ)) := by
      intro k
      have coeff_ne_zero_of_val_lem : (i : ℕ) + 1 ≠ k := by omega
      simp only [mvpolyPolyMatrixDef_132, coeff_ne_zero_of_val_lem, eq_true hd, ↓reduceIte, map_neg, neg_mul]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib]
    have hsum : ∑ k : Fin N, φ (MvPolynomial.X k) * t ^ (k : ℕ) =
        ∑ k ∈ Finset.range N, φ (mvpolyPolyDef_1068 N k) * t ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => φ (mvpolyPolyDef_1068 N k) * t ^ k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [mvpolyPolyDef_1068, k.isLt]
    have hN : mvpolyPolyDef_1068 N N = 1 := by simp [mvpolyPolyDef_1068]
    rw [Finset.sum_range_succ, hN, map_one, one_mul] at ht
    rw [hsum, ← pow_succ', hd]
    linear_combination -ht
  · have hlt : (i : ℕ) + 1 < N := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
    · simp [mvpolyPolyMatrixDef_132, pow_succ,        mul_comm]
    · intro k _ hk
      have coeff_ne_zero_of_val_lem : (i : ℕ) + 1 ≠ k := fun h => hk (Fin.ext h.symm)
      simp [mvpolyPolyMatrixDef_132, coeff_ne_zero_of_val_lem, hd]
    · simp

theorem matrix_linear_eq_of_mvpoly_poly_lem_138 {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (mvpolyPolyDef_1068 N k) * t ^ k = 0) (k : ℕ) :
    ((mvpolyPolyMatrixDef_132 N).map φ) ^ k *ᵥ (fun j : Fin N => t ^ (j : ℕ)) = t ^ k • fun j : Fin N => t ^ (j : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, nat_deg_eq_of_poly_lem φ t ht, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

theorem matrix_linear_eq_of_mvpoly_poly_lem_584 {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (mvpolyPolyDef_1068 N k) * t ^ k = 0) :
    (matrixCoeffDef_16 N).map φ *ᵥ (fun j : Fin N => t ^ (j : ℕ)) =
      (∑ k ∈ Finset.range (N + 1), (k : S) * φ (mvpolyPolyDef_1068 N k) * t ^ k) • fun j : Fin N => t ^ (j : ℕ) := by
  funext i
  have h := fun k => congrFun (matrix_linear_eq_of_mvpoly_poly_lem_138 φ t ht k) i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  simp only [matrixCoeffDef_16, map_sum, map_mul, map_natCast, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := h k
  rw [← Matrix.map_pow] at hk
  simp only [Matrix.map_apply] at hk
  simp only [mul_assoc, ← Finset.mul_sum, hk]

theorem matrix_linear_eq_of_mvpoly_poly_lem_266 {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (mvpolyPolyDef_1068 N k) * t ^ k = 0) (E : ℕ) :
    ((matrixCoeffDef_16 N).map φ) ^ E *ᵥ (fun j : Fin N => t ^ (j : ℕ)) =
      (∑ k ∈ Finset.range (N + 1), (k : S) * φ (mvpolyPolyDef_1068 N k) * t ^ k) ^ E • fun j : Fin N => t ^ (j : ℕ) := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, matrix_linear_eq_of_mvpoly_poly_lem_584 φ t ht, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

theorem sum_eq_of_matrix_inj_lem_2 {R : Type} [CommRing R] [IsDomain R] {N : ℕ} (x : Fin N → R)
    (hx : Function.Injective x) (M : Matrix (Fin N) (Fin N) R) (w : Fin N → R)
    (hM : ∀ i, M *ᵥ (fun k : Fin N => x i ^ (k : ℕ)) = w i • fun k : Fin N => x i ^ (k : ℕ)) :
    M.trace = ∑ i, w i := by
  set V : Matrix (Fin N) (Fin N) R := (Matrix.vandermonde x).transpose
  have hV : M * V = V * Matrix.diagonal w := by
    ext k i
    have h := congrFun (hM i) k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [V, Matrix.transpose_apply, Matrix.vandermonde_apply, h]
    ring
  have diff_det_eq_of_matrix_lem_6 : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  refine mul_left_cancel₀ diff_det_eq_of_matrix_lem_6 ?_
  calc V.det * M.trace = (M * (V * V.adjugate)).trace := by
        rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    _ = (V * (Matrix.diagonal w * V.adjugate)).trace := by rw [← Matrix.mul_assoc, hV, Matrix.mul_assoc]
    _ = (Matrix.diagonal w * (V.adjugate * V)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = V.det * ∑ i, w i := by
        rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_diagonal,
          smul_eq_mul]

theorem poly_deriv_mem_of_nat_deg_lem_2 {R : Type} [CommRing R] (p : Polynomial R) {n : ℕ} (hp : p.natDegree ≤ n) (t : R) :
    (Polynomial.derivative p).eval t * t = ∑ k ∈ Finset.range (n + 1), (k : R) * p.coeff k * t ^ k := by
  rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun k => by simp) (n + 1) (by omega),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    ring

theorem mvpoly_poly_coeff_eq_lem_58 (N E : ℕ) :
    MvPolynomial.aeval (fun j : Fin N => (∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i :
      MvPolynomial (Fin N) ℤ))).coeff j) (mvpolyPolyDef_1244 N E) = ∑ i, mvpolyPolyIdealDef (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ) i ^ E := by
  set g : Polynomial (MvPolynomial (Fin N) ℤ) := ∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i))
  set ψ : MvPolynomial (Fin N) ℤ →+* MvPolynomial (Fin N) ℤ :=
    (MvPolynomial.aeval fun j : Fin N => g.coeff j).toRingHom
  have IsPolyCoeffNatDegLePred6 : g.natDegree = N := by
    have h := Polynomial.natDegree_finsetProd_X_sub_C_eq_card Finset.univ
      (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ)
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hmonic : g.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hcoeff : ∀ k ∈ Finset.range (N + 1), ψ (mvpolyPolyDef_1068 N k) = g.coeff k := by
    intro k hk
    unfold mvpolyPolyDef_1068
    split_ifs with h
    · simp [ψ]
    · have h_le_hyp_13218 : k = N := by simp at hk; omega
      have h1 := hmonic.coeff_natDegree
      rw [IsPolyCoeffNatDegLePred6] at h1
      rw [h_le_hyp_13218, map_one, h1]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, ∑ k ∈ Finset.range (N + 1), ψ (mvpolyPolyDef_1068 N k) * MvPolynomial.X i ^ k = 0 := by
    intro i
    rw [Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk], ← Polynomial.eval_eq_sum_range' (by omega)]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_step_hyp_44462 : ∀ i, ∑ k ∈ Finset.range (N + 1), (k : MvPolynomial (Fin N) ℤ) * ψ (mvpolyPolyDef_1068 N k) *
      MvPolynomial.X i ^ k = mvpolyPolyIdealDef MvPolynomial.X i := by
    intro i
    rw [mvpolyPolyIdealDef, poly_deriv_mem_of_nat_deg_lem_2 g IsPolyCoeffNatDegLePred6.le]
    exact Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk]
  have matrix_linear_mem_lem_1702 : ψ (mvpolyPolyDef_1244 N E) = (((matrixCoeffDef_16 N).map ψ) ^ E).trace := by
    rw [mvpolyPolyDef_1244, ← Matrix.map_pow]
    simp [Matrix.trace, map_sum]
  change ψ (mvpolyPolyDef_1244 N E) = _
  rw [matrix_linear_mem_lem_1702]
  refine sum_eq_of_matrix_inj_lem_2 _ MvPolynomial.X_injective _ _ fun i => ?_
  rw [matrix_linear_eq_of_mvpoly_poly_lem_266 ψ _ (witt_subspace_prop_of_mvpoly_poly_lem_138 i), h_step_hyp_44462 i]

theorem mvpoly_poly_eq_lem_1642 (N E : ℕ) : WittMvpolyPolyStruct34 E (mvpolyPolyDef_1244 N E) := by
  intro S _ ε
  set c : Fin N → MvPolynomial (Fin N) ℤ := fun j =>
    (∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j
  have h_mvpoly_poly_eq_hyp_36 : (fun j : Fin N => (∏ i, (Polynomial.X - Polynomial.C (ε i))).coeff j) =
      fun j => MvPolynomial.aeval ε (c j) := by
    funext j
    have h := CombinatoricsGraphNs178.coeff_prod_eq_lem_4 (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
      MvPolynomial.X j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.symm
  rw [h_mvpoly_poly_eq_hyp_36, ← MvPolynomial.comp_aeval, AlgHom.comp_apply, mvpoly_poly_coeff_eq_lem_58]
  simp only [map_sum, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := CombinatoricsGraphNs178.combinatorics_graph_eq_lem_4346 (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
    MvPolynomial.X i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
  rw [h]

theorem matrix_linear_le_lem_2 (N E : ℕ) :
    E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ (N + E + 2) := by
  rcases Nat.eq_zero_or_pos (N + E) with h | h
  · have hN : N = 0 := by omega
    have hE : E = 0 := by omega
    simp [hN, hE]
  · have h1 : (N + 1) * (N + 1) + (N + 1) + N ≤ (N + E + 2) * (N + E + 2) := by nlinarith
    have h2 : E * ((N + 1) * (N + 1) + (N + 1) + N) ≤ (N + E) * ((N + E + 2) * (N + E + 2)) :=
      Nat.mul_le_mul (by omega) h1
    have h3 : E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ 3 := by
      have h4 : (N + E + 2) ^ 3 = (N + E) * ((N + E + 2) * (N + E + 2)) + 2 * ((N + E + 2) * (N + E + 2)) := by ring
      rw [h4]
      nlinarith
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by omega))

end MatrixLinearNs156

open MatrixLinearNs156 in
theorem polynomial_rings_eq_lem_2742 : MatrixLinearNs156 := by
  intro G G' hG N E
  refine ⟨mvpolyPolyDef_1244 N E, Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.LinearRecurrenceNs88.witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (mvpoly_poly_matrix_eq_zero_lem_4 N E), mvpoly_poly_eq_lem_1642 N E⟩
  calc E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ (N + E + 2) := matrix_linear_le_lem_2 N E
    _ ≤ G (N + E) := hG.1.2 (N + E)
    _ ≤ jump G (N + E) := CoreArithmeticNs3170.core_arithmetic_le_lem_3312 hG.1 (N + E)
    _ ≤ G' (N + E) := by simpa using hG.2 (N + E)

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
