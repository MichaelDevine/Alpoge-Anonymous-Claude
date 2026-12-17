module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq
public import Proofs.MvPolynomial.MvpolyPolyMatrix37
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_5167.V.aux_sym_280

namespace AuxNs516
open scoped Matrix
open aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs3550 (aux_lem_33424 aux_lem_8754 aux_sym_6714 mvpoly_lem_83 aux_sym_413)

theorem sum_of_mvpoly_lem_2 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetSum s f).trans (Finset.sup_le fun i hi => (hf i hi).1.trans
    (Nat.le_add_right _ _)), ?_⟩
  have h := aux_sym_5167.aux_sym_10678.AuxNs6472.sum_le_of_mvpoly_finset_lem_16 s f
  have h' : ∑ i ∈ s, aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (f i) ≤ s.card * 2 ^ g := by
    have h₂ := Finset.sum_le_card_nsmul s (fun i => aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 (f i)) (2 ^ g) fun i hi => (hf i hi).2
    rwa [smul_eq_mul] at h₂
  have hc : s.card ≤ 2 ^ s.card := (Nat.lt_two_pow_self).le
  calc _ ≤ s.card * 2 ^ g := h.trans h'
    _ ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (g + s.card) := by rw [pow_add, mul_comm]

theorem mvpoly_lem_233 {σ : Type} (n : ℕ) : aux_sym_388 n (n : MvPolynomial σ ℤ) := by
  have h : (n : MvPolynomial σ ℤ) = ∑ _i ∈ Finset.range n, 1 := by simp
  rw [h]
  simpa using sum_of_mvpoly_lem_2 (Finset.range n) (fun _ => (1 : MvPolynomial σ ℤ)) fun _ _ => aux_sym_413 0

theorem mvpoly_lem_226 {σ : Type} (i : σ) : aux_sym_388 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [MvPolynomial.totalDegree_X], ?_⟩
  simp [MvPolynomial.support_X]

theorem aux_lem_16499 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) : aux_sym_388 g (-P) := by
  refine ⟨by rw [MvPolynomial.totalDegree_neg]; exact hP.1, ?_⟩
  have h := aux_sym_5167.aux_sym_10678.AuxNs6472.eq_of_mvpoly_lem_133 P
  unfold aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 at h
  rw [h]
  exact hP.2

theorem of_mvpoly_matrix_lem_23 {σ : Type} {N a b : ℕ} {A B : Matrix (Fin N) (Fin N) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, aux_sym_388 a (A i j)) (hB : ∀ i j, aux_sym_388 b (B i j)) (i k : Fin N) : aux_sym_388 (a + b + N) ((A * B) i k) := by
  rw [Matrix.mul_apply]
  simpa using sum_of_mvpoly_lem_2 Finset.univ (fun j => A i j * B j k) fun j _ => aux_lem_8754 (hA i j) (hB j k)

def mvpolyDef_249 (N k : ℕ) : MvPolynomial (Fin N) ℤ := if h : k < N then MvPolynomial.X ⟨k, h⟩ else 1

def mvpolyMatrixDef_24 (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℤ) :=
  fun i k => if (i : ℕ) + 1 = k then 1 else if (i : ℕ) + 1 = N then -MvPolynomial.X k else 0

def matrixDef_265 (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℤ) :=
  fun i j => ∑ k ∈ Finset.range (N + 1), (k * mvpolyDef_249 N k) * (mvpolyMatrixDef_24 N ^ k) i j

def mvpolyTraceDef (N E : ℕ) : MvPolynomial (Fin N) ℤ := (matrixDef_265 N ^ E).trace

theorem aux_lem_12724 (N k : ℕ) : aux_sym_388 1 (mvpolyDef_249 N k) := by
  unfold mvpolyDef_249
  split_ifs
  · exact mvpoly_lem_226 _
  · exact aux_sym_413 1

theorem aux_lem_20325 (N : ℕ) (i k : Fin N) : aux_sym_388 1 (mvpolyMatrixDef_24 N i k) := by
  unfold mvpolyMatrixDef_24
  split_ifs
  · exact aux_sym_413 1
  · exact aux_lem_16499 (mvpoly_lem_226 k)
  · exact mvpoly_lem_83 1

theorem aux_lem_21188 (N k : ℕ) (i j : Fin N) :
    aux_sym_388 (k * (N + 1)) ((mvpolyMatrixDef_24 N ^ k) i j) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact aux_sym_413 _
    · exact mvpoly_lem_83 _
  | succ k ih =>
    rw [pow_succ]
    have h := of_mvpoly_matrix_lem_23 (fun i j => ih i j) (aux_lem_20325 N) i j
    exact aux_sym_6714 (by ring_nf; omega) h

theorem aux_lem_28475 (N : ℕ) (i j : Fin N) :
    aux_sym_388 ((N + 1) * (N + 1) + (N + 1)) (matrixDef_265 N i j) := by
  unfold matrixDef_265
  have h := sum_of_mvpoly_lem_2 (g := (N + 1) * (N + 1)) (Finset.range (N + 1))
    (fun k => ((k : MvPolynomial (Fin N) ℤ) * mvpolyDef_249 N k) * (mvpolyMatrixDef_24 N ^ k) i j) fun k hk => by
      have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine aux_sym_6714 ?_ (aux_lem_8754 (aux_lem_8754 (mvpoly_lem_233 k) (aux_lem_12724 N k))
        (aux_lem_21188 N k i j))
      nlinarith
  simpa using h

theorem aux_lem_12524 (N E : ℕ) (i j : Fin N) :
    aux_sym_388 (E * ((N + 1) * (N + 1) + (N + 1) + N)) ((matrixDef_265 N ^ E) i j) := by
  induction E generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact aux_sym_413 _
    · exact mvpoly_lem_83 _
  | succ E ih =>
    rw [pow_succ]
    have h := of_mvpoly_matrix_lem_23 (fun i j => ih i j) (aux_lem_28475 N) i j
    exact aux_sym_6714 (by ring_nf; omega) h

theorem aux_lem_18438 (N E : ℕ) : aux_sym_388 (E * ((N + 1) * (N + 1) + (N + 1) + N) + N) (mvpolyTraceDef N E) := by
  unfold mvpolyTraceDef Matrix.trace
  simpa using sum_of_mvpoly_lem_2 Finset.univ (fun i => (matrixDef_265 N ^ E).diag i) fun i _ =>
    aux_lem_12524 N E i i


theorem aux_lem_1462 {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (mvpolyDef_249 N k) * t ^ k = 0) :
    (mvpolyMatrixDef_24 N).map φ *ᵥ (fun k : Fin N => t ^ (k : ℕ)) = t • fun k : Fin N => t ^ (k : ℕ) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hd : (i : ℕ) + 1 = N
  · have hk : ∀ k : Fin N, φ (mvpolyMatrixDef_24 N i k) * t ^ (k : ℕ) = -(φ (MvPolynomial.X k) * t ^ (k : ℕ)) := by
      intro k
      have aux_sym_8036 : (i : ℕ) + 1 ≠ k := by omega
      simp only [mvpolyMatrixDef_24, aux_sym_8036, eq_true hd, ↓reduceIte, map_neg, neg_mul]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib]
    have hsum : ∑ k : Fin N, φ (MvPolynomial.X k) * t ^ (k : ℕ) =
        ∑ k ∈ Finset.range N, φ (mvpolyDef_249 N k) * t ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => φ (mvpolyDef_249 N k) * t ^ k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [mvpolyDef_249, k.isLt]
    have hN : mvpolyDef_249 N N = 1 := by simp [mvpolyDef_249]
    rw [Finset.sum_range_succ, hN, map_one, one_mul] at ht
    rw [hsum, ← pow_succ', hd]
    linear_combination -ht
  · have hlt : (i : ℕ) + 1 < N := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
    · simp [mvpolyMatrixDef_24, pow_succ,        mul_comm]
    · intro k _ hk
      have aux_sym_8036 : (i : ℕ) + 1 ≠ k := fun h => hk (Fin.ext h.symm)
      simp [mvpolyMatrixDef_24, aux_sym_8036, hd]
    · simp

theorem eq_of_mvpoly_ring_hom_lem_18 {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (mvpolyDef_249 N k) * t ^ k = 0) (k : ℕ) :
    ((mvpolyMatrixDef_24 N).map φ) ^ k *ᵥ (fun j : Fin N => t ^ (j : ℕ)) = t ^ k • fun j : Fin N => t ^ (j : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, aux_lem_1462 φ t ht, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

theorem finset_sum_mem_of_mvpoly_lem_8 {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (mvpolyDef_249 N k) * t ^ k = 0) :
    (matrixDef_265 N).map φ *ᵥ (fun j : Fin N => t ^ (j : ℕ)) =
      (∑ k ∈ Finset.range (N + 1), (k : S) * φ (mvpolyDef_249 N k) * t ^ k) • fun j : Fin N => t ^ (j : ℕ) := by
  funext i
  have h := fun k => congrFun (eq_of_mvpoly_ring_hom_lem_18 φ t ht k) i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  simp only [matrixDef_265, map_sum, map_mul, map_natCast, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := h k
  rw [← Matrix.map_pow] at hk
  simp only [Matrix.map_apply] at hk
  simp only [mul_assoc, ← Finset.mul_sum, hk]

theorem finset_sum_mem_of_mvpoly_lem {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (mvpolyDef_249 N k) * t ^ k = 0) (E : ℕ) :
    ((matrixDef_265 N).map φ) ^ E *ᵥ (fun j : Fin N => t ^ (j : ℕ)) =
      (∑ k ∈ Finset.range (N + 1), (k : S) * φ (mvpolyDef_249 N k) * t ^ k) ^ E • fun j : Fin N => t ^ (j : ℕ) := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, finset_sum_mem_of_mvpoly_lem_8 φ t ht, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

theorem trace_sum_eq_of_matrix_lem_5 {R : Type} [CommRing R] [IsDomain R] {N : ℕ} (x : Fin N → R)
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
  have aux_sym_6395 : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  refine mul_left_cancel₀ aux_sym_6395 ?_
  calc V.det * M.trace = (M * (V * V.adjugate)).trace := by
        rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    _ = (V * (Matrix.diagonal w * V.adjugate)).trace := by rw [← Matrix.mul_assoc, hV, Matrix.mul_assoc]
    _ = (Matrix.diagonal w * (V.adjugate * V)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = V.det * ∑ i, w i := by
        rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_diagonal,
          smul_eq_mul]

theorem poly_finset_eq_lem_9 {R : Type} [CommRing R] (p : Polynomial R) {n : ℕ} (hp : p.natDegree ≤ n) (t : R) :
    (Polynomial.derivative p).eval t * t = ∑ k ∈ Finset.range (n + 1), (k : R) * p.coeff k * t ^ k := by
  rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun k => by simp) (n + 1) (by omega),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    ring

theorem mvpoly_poly_eq_lem_25 (N E : ℕ) :
    MvPolynomial.aeval (fun j : Fin N => (∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i :
      MvPolynomial (Fin N) ℤ))).coeff j) (mvpolyTraceDef N E) = ∑ i, aux_sym_257 (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ) i ^ E := by
  set g : Polynomial (MvPolynomial (Fin N) ℤ) := ∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i))
  set ψ : MvPolynomial (Fin N) ℤ →+* MvPolynomial (Fin N) ℤ :=
    (MvPolynomial.aeval fun j : Fin N => g.coeff j).toRingHom
  have aux_sym_8921 : g.natDegree = N := by
    have h := Polynomial.natDegree_finsetProd_X_sub_C_eq_card Finset.univ
      (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ)
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hmonic : g.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hcoeff : ∀ k ∈ Finset.range (N + 1), ψ (mvpolyDef_249 N k) = g.coeff k := by
    intro k hk
    unfold mvpolyDef_249
    split_ifs with h
    · simp [ψ]
    · have h_step_47642 : k = N := by simp at hk; omega
      have h1 := hmonic.coeff_natDegree
      rw [aux_sym_8921] at h1
      rw [h_step_47642, map_one, h1]
  have aux_sym_5102 : ∀ i, ∑ k ∈ Finset.range (N + 1), ψ (mvpolyDef_249 N k) * MvPolynomial.X i ^ k = 0 := by
    intro i
    rw [Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk], ← Polynomial.eval_eq_sum_range' (by omega)]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_step_39268 : ∀ i, ∑ k ∈ Finset.range (N + 1), (k : MvPolynomial (Fin N) ℤ) * ψ (mvpolyDef_249 N k) *
      MvPolynomial.X i ^ k = aux_sym_257 MvPolynomial.X i := by
    intro i
    rw [aux_sym_257, poly_finset_eq_lem_9 g aux_sym_8921.le]
    exact Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk]
  have aux_sym_6778 : ψ (mvpolyTraceDef N E) = (((matrixDef_265 N).map ψ) ^ E).trace := by
    rw [mvpolyTraceDef, ← Matrix.map_pow]
    simp [Matrix.trace, map_sum]
  change ψ (mvpolyTraceDef N E) = _
  rw [aux_sym_6778]
  refine trace_sum_eq_of_matrix_lem_5 _ MvPolynomial.X_injective _ _ fun i => ?_
  rw [finset_sum_mem_of_mvpoly_lem ψ _ (aux_sym_5102 i), h_step_39268 i]

theorem aux_lem_20403 (N E : ℕ) : mvpolyCoeffAevalDef_4 E (mvpolyTraceDef N E) := by
  intro S _ ε
  set c : Fin N → MvPolynomial (Fin N) ℤ := fun j =>
    (∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j
  have h_step_37971 : (fun j : Fin N => (∏ i, (Polynomial.X - Polynomial.C (ε i))).coeff j) =
      fun j => MvPolynomial.aeval ε (c j) := by
    funext j
    have h := AuxNs1301.coeff_prod_eq_lem_3 (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
      MvPolynomial.X j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.symm
  rw [h_step_37971, ← MvPolynomial.comp_aeval, AlgHom.comp_apply, mvpoly_poly_eq_lem_25]
  simp only [map_sum, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := AuxNs1301.aux_eq_lem_11519 (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
    MvPolynomial.X i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
  rw [h]

theorem aux_lem_23 (N E : ℕ) :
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

end AuxNs516

open AuxNs516 in
theorem aux_lem_12387 : AuxNs516 := by
  intro G G' hG N E
  refine ⟨mvpolyTraceDef N E, aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs3550.aux_sym_6714 ?_ (aux_lem_18438 N E), aux_lem_20403 N E⟩
  calc E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ (N + E + 2) := aux_lem_23 N E
    _ ≤ G (N + E) := hG.1.2 (N + E)
    _ ≤ aux_sym_1727 G (N + E) := aux_sym_8606.aux_sym_5424 hG.1 (N + E)
    _ ≤ G' (N + E) := by simpa using hG.2 (N + E)

end aux_sym_5167.V.aux_sym_7037.AuxNs207
