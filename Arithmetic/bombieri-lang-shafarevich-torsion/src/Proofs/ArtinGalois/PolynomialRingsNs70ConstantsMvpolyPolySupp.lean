module
public import Proofs.ArtinGalois.ArtinGaloisNs2960ArtinGaloisNs2150
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLe

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs70
open MvPolynomial IntermediateField

section Constants

theorem mvpoly_poly_supp_le_lem_40 {σ : Type} (c : ℤ) : mvpolyPolySuppDef_48 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  unfold mvpolyPolySuppDef_48
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [C_apply, support_monomial, ite_eq_right hc, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem mvpoly_poly_tot_deg_le_lem_198 {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) : ConvexMeasurePermNs X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, by rw [mvpoly_poly_supp_le_lem_40]; exact h⟩

theorem artin_galois_le_of_mvpoly_poly_lem_6 {X a : ℕ} {σ : Type} {c : ℤ} (h : ConvexMeasurePermNs X a (C c : MvPolynomial σ ℤ)) :
    c.natAbs ≤ X ^ a := by
  rw [← mvpoly_poly_supp_le_lem_40 (σ := σ)]; exact h.2

end Constants

section h_step_hyp_30276
variable (h_step_hyp_59074 : IsMvpolyPolyLePred26) {X s : ℕ} (hX : 2 ≤ X)
include h_step_hyp_59074 hX

theorem combinatorics_graph_eq_lem_3968 {a b : ℕ} {y : artinGaloisDef_1112 s} (hy : PolynomialRingsNs56 X a y) (hab : a ≤ b) : PolynomialRingsNs56 X b y :=
  (h_step_hyp_59074 s X a b y y hX).1 hy hab

theorem combinatorics_graph_le_lem_846 {a b : ℕ} {y y' : artinGaloisDef_1112 s} (hy : PolynomialRingsNs56 X a y) (hy' : PolynomialRingsNs56 X b y') : PolynomialRingsNs56 X (a + b) (y * y') :=
  (h_step_hyp_59074 s X a b y y' hX).2.2.2.1 hy hy'

theorem combinatorics_graph_prop_lem_1214 {a b : ℕ} {y y' : artinGaloisDef_1112 s} (hy : PolynomialRingsNs56 X a y) (hy' : PolynomialRingsNs56 X b y') :
    PolynomialRingsNs56 X (max a b + 1) (y + y') :=
  (h_step_hyp_59074 s X a b y y' hX).2.2.1 hy hy'

theorem artin_galois_eq_lem_6304 {b : ℕ} {P : mvpolyPolyDef_380 s} (h : ConvexMeasurePermNs X b P) : PolynomialRingsNs56 X b (artinGaloisDef_46 P) :=
  (h_step_hyp_59074 s X b b 0 0 hX).2.2.2.2.1 P h

theorem artin_galois_eq_lem_4278 (a : ℕ) : PolynomialRingsNs56 X a (0 : artinGaloisDef_1112 s) := by
  have h := artin_galois_eq_lem_6304 h_step_hyp_59074 hX (mvpoly_poly_tot_deg_le_lem_198 (σ := Fin s) (X := X) (a := a) (c := 0) (by simp))
  rwa [map_zero, map_zero] at h

theorem artin_galois_eq_lem_1448 : PolynomialRingsNs56 X 0 (1 : artinGaloisDef_1112 s) := by
  have h := artin_galois_eq_lem_6304 h_step_hyp_59074 hX (mvpoly_poly_tot_deg_le_lem_198 (σ := Fin s) (X := X) (a := 0) (c := 1) (by simp))
  rwa [map_one, map_one] at h

theorem abs_sum_lt_lem {a : ℕ} {y : artinGaloisDef_1112 s} (hy : PolynomialRingsNs56 X a y) : ∀ n : ℕ, PolynomialRingsNs56 X (n * a) (y ^ n)
  | 0 => by simpa using artin_galois_eq_lem_1448 h_step_hyp_59074 hX
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact combinatorics_graph_le_lem_846 h_step_hyp_59074 hX (abs_sum_lt_lem hy n) hy

theorem abs_sum_lt_lem_14 {a : ℕ} (f : ℕ → artinGaloisDef_1112 s) :
    ∀ n : ℕ, (∀ k < n, PolynomialRingsNs56 X a (f k)) → PolynomialRingsNs56 X (a + n) (∑ k ∈ Finset.range n, f k)
  | 0, _ => by simpa using artin_galois_eq_lem_4278 h_step_hyp_59074 hX a
  | n + 1, h => by
    rw [Finset.sum_range_succ, ← add_assoc]
    have h1 := abs_sum_lt_lem_14 f n fun k hk => h k (Nat.lt_succ_of_lt hk)
    have := combinatorics_graph_prop_lem_1214 h_step_hyp_59074 hX h1 (h n (Nat.lt_succ_self n))
    rwa [max_eq_left (Nat.le_add_right a n)] at this

end h_step_hyp_30276

theorem artin_galois_eq_lem_1376 {s : ℕ} (P : mvpolyPolyDef_380 s) :
    ((artinGaloisDef_46 P : artinGaloisDef_1112 s) : artinGaloisDef_666 s) = algebraMap (artinGaloisDef_1536 s) (artinGaloisDef_666 s) (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) P) := by
  rw [← IsScalarTower.algebraMap_apply]; rfl

theorem artin_galois_mem_of_poly_nat_deg_lem (h_step_hyp_59074 : IsMvpolyPolyLePred26) {X β n s : ℕ} (hX : 2 ≤ X) (q : Polynomial (mvpolyPolyDef_380 s))
    (hq : MatrixLinearNs2674 X β q) (hn : q.natDegree ≤ n) (h₀ : ℤ) (hh : h₀.natAbs ≤ X ^ β) (τ : artinGaloisDef_1112 s)
    (hτ : PolynomialRingsNs56 X β τ) :
    ∃ z : artinGaloisDef_1112 s, PolynomialRingsNs56 X ((n + 1) * β + (n + 1)) z ∧ (z : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮(τ : artinGaloisDef_666 s)⟯ ∧
      ∀ (χ : artinGaloisDef_1112 s →+* ℂ) (c : ℂ), χ τ = h₀ * c → χ z = h₀ ^ n * q.eval₂ (χ.comp artinGaloisDef_46) c := by
  refine ⟨∑ k ∈ Finset.range (n + 1), artinGaloisDef_46 (q.coeff k) * artinGaloisDef_46 (C h₀) ^ (n - k) * τ ^ k, ?_, ?_, ?_⟩
  · refine abs_sum_lt_lem_14 h_step_hyp_59074 hX _ (n + 1) fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
    have h1 := artin_galois_eq_lem_6304 h_step_hyp_59074 hX (hq.2 k)
    have h2 := abs_sum_lt_lem h_step_hyp_59074 hX (artin_galois_eq_lem_6304 h_step_hyp_59074 hX (mvpoly_poly_tot_deg_le_lem_198 (σ := Fin s) hh)) (n - k)
    have h3 := abs_sum_lt_lem h_step_hyp_59074 hX hτ k
    refine combinatorics_graph_eq_lem_3968 h_step_hyp_59074 hX (combinatorics_graph_le_lem_846 h_step_hyp_59074 hX (combinatorics_graph_le_lem_846 h_step_hyp_59074 hX h1 h2) h3) (le_of_eq ?_)
    rw [add_assoc, ← add_mul, Nat.sub_add_cancel hk']; ring
  · have h_mem_hyp_3770 : (τ : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮(τ : artinGaloisDef_666 s)⟯ := mem_adjoin_simple_self _ _
    have hP : ∀ P : mvpolyPolyDef_380 s, ((artinGaloisDef_46 P : artinGaloisDef_1112 s) : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮(τ : artinGaloisDef_666 s)⟯ := fun P => by
      rw [artin_galois_eq_lem_1376]; exact IntermediateField.algebraMap_mem _ _
    push_cast
    exact sum_mem fun k _ => mul_mem (mul_mem (hP _) (pow_mem (hP _) _)) (pow_mem h_mem_hyp_3770 _)
  · intro χ c hc
    have hC : χ (artinGaloisDef_46 (C h₀)) = h₀ := by simp
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, map_mul, map_pow, map_pow, hC, hc, RingHom.comp_apply, mul_pow, ← pow_sub_mul_pow (h₀ : ℂ) hk']
    ring

theorem finrank_le_of_poly_coeff_lem {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (K : IntermediateField F Ω)
    [FiniteDimensional F K] (n : ℕ) (y : Ω) (q : Polynomial Ω) (hq : q.Monic) (hn : q.natDegree ≤ n)
    (hK : ∀ j, q.coeff j ∈ K) (hy : q.IsRoot y) :
    ∃ E : IntermediateField F Ω, K ≤ E ∧ y ∈ E ∧ FiniteDimensional F E ∧
      Module.finrank F E ≤ Module.finrank F K * n := by
  have hl : q ∈ Polynomial.lifts (algebraMap K Ω) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun j => ⟨⟨q.coeff j, hK j⟩, rfl⟩
  obtain ⟨p, hpq, hpdeg, matrix_linear_eq_lem_7668⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hp0 : Polynomial.aeval y p = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpq]; exact hy
  have hint : IsIntegral K y := ⟨p, matrix_linear_eq_lem_7668, by rw [← Polynomial.aeval_def]; exact hp0⟩
  have IsPolyCoeffNatDegLePred6 : (minpoly K y).natDegree ≤ n := by
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K y matrix_linear_eq_lem_7668.ne_zero hp0)
    omega
  have : FiniteDimensional K (adjoin K {y}) := adjoin.finiteDimensional hint
  have : Module.Free K (adjoin K {y}) := Module.Free.of_divisionRing _ _
  have : Module.Free F K := Module.Free.of_divisionRing _ _
  have : FiniteDimensional F (adjoin K {y}) := Module.Finite.trans K _
  refine ⟨(adjoin K {y}).restrictScalars F, fun x hx => ?_, mem_adjoin_simple_self K y,
    (inferInstance : FiniteDimensional F (adjoin K {y})), ?_⟩
  · exact (adjoin K {y}).algebraMap_mem ⟨x, hx⟩
  · have h1 : Module.finrank F ((adjoin K {y}).restrictScalars F) =
        Module.finrank F K * Module.finrank K (adjoin K {y}) := by
      rw [Module.finrank_mul_finrank F K (adjoin K {y})]; rfl
    rw [h1, adjoin.finrank hint]
    exact Nat.mul_le_mul_left _ IsPolyCoeffNatDegLePred6

section CoreArithmeticNs502
variable {s r : ℕ} (e : Fin s → ℕ)

def matrixMatrixDef_234 : Matrix (Fin s ⊕ Fin (r + 1)) (Fin (s + 1) ⊕ Fin r) ℤ :=
  Matrix.of <| Sum.elim (fun i => Pi.single (Sum.inl i.succ) 1 - (e i : ℤ) • Pi.single (Sum.inl 0) 1)
    (fun j => Pi.single ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) 1)

def IsMatrixAbsLtPred : Matrix (Fin (s + 1) ⊕ Fin r) (Fin s ⊕ Fin (r + 1)) ℤ :=
  Matrix.of <| Sum.elim
    (Fin.cons (Pi.single (Sum.inr 0) 1) fun i => Pi.single (Sum.inl i) 1 + (e i : ℤ) • Pi.single (Sum.inr 0) 1)
    (fun j => Pi.single (Sum.inr j.succ) 1)

theorem artin_galois_prop_of_matrix_lem_22 {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ) (i : Fin s) (l : n) :
    (matrixMatrixDef_234 (r := r) e * M) (Sum.inl i) l = M (Sum.inl i.succ) l - e i * M (Sum.inl 0) l := by
  simp [matrixMatrixDef_234, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem artin_galois_prop_of_matrix_lem_10 {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ) (j : Fin (r + 1))
    (l : n) : (matrixMatrixDef_234 (r := r) e * M) (Sum.inr j) l =
      M ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) l := by
  simp [matrixMatrixDef_234, Matrix.mul_apply, Pi.single_apply]

theorem matrix_abs_eq_lem_6 : matrixMatrixDef_234 (r := r) e * IsMatrixAbsLtPred (r := r) e = 1 := by
  ext x y
  rcases x with i | j
  · rw [artin_galois_prop_of_matrix_lem_22]
    simp [IsMatrixAbsLtPred, Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [artin_galois_prop_of_matrix_lem_10]
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [IsMatrixAbsLtPred, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [IsMatrixAbsLtPred, Matrix.one_apply, Pi.single_apply, eq_comm]

def artinGaloisDef_530 (s r : ℕ) : Fin (s + 1) ⊕ Fin r ≃ Fin s ⊕ Fin (r + 1) :=
  (finSumFinEquiv.trans (finCongr (by omega))).trans finSumFinEquiv.symm

theorem matrix_eq_lem_458 : IsMatrixAbsLtPred (r := r) e * matrixMatrixDef_234 (r := r) e = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (artinGaloisDef_530 s r).symm).mp (matrix_abs_eq_lem_6 e)

theorem artin_galois_prop_of_matrix_lem_16 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n) (i : Fin s) :
    (M * IsMatrixAbsLtPred (r := r) e) l (Sum.inl i) = M l (Sum.inl i.succ) := by
  simp [IsMatrixAbsLtPred, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

theorem artin_galois_prop_of_matrix_lem_18 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n) :
    (M * IsMatrixAbsLtPred (r := r) e) l (Sum.inr 0) = M l (Sum.inl 0) + ∑ i, (e i : ℤ) * M l (Sum.inl i.succ) := by
  simp [IsMatrixAbsLtPred, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, mul_comm]

theorem artin_galois_prop_of_matrix_lem_28 {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n)
    (j : Fin r) : (M * IsMatrixAbsLtPred (r := r) e) l (Sum.inr j.succ) = M l (Sum.inr j) := by
  simp [IsMatrixAbsLtPred, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

end CoreArithmeticNs502

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs70
