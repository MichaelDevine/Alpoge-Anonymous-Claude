import Proofs.PolynomialRings.Count2PolynomialRingsIff
import Proofs.MatrixLinear.MatrixLinearNs1428ArtinGaloisLt

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.C
open MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428 MatrixLinearNs2372.Count2 MatrixLinearNs2372.Count2.PolynomialRingsNs410 Matrix MvPolynomial Filter Topology
variable {g : ℕ}

def PolynomialRingsNs64 (n : ℕ) (A : complexAnalyticDef_90 g → Matrix (polynomialRingsDef_1182 g) (polynomialRingsDef_1182 g) ℂ) : Prop :=
  ∀ i j, ∃ P : MvPolynomial (complexAnalyticDef_106 g) ℂ, P.totalDegree ≤ n ∧ ∀ z, A z i j = eval z P

theorem PolynomialRingsNs64.IsAbelianHeightsLePred24 (n : ℕ) (A : Matrix (polynomialRingsDef_1182 g) (polynomialRingsDef_1182 g) ℂ) : PolynomialRingsNs64 n fun _ : complexAnalyticDef_90 g => A := fun i j => ⟨C (A i j), by simp, by simp⟩

theorem PolynomialRingsNs64.core_arithmetic_prop_lem_12 {n : ℕ} {A B : complexAnalyticDef_90 g → Matrix (polynomialRingsDef_1182 g) (polynomialRingsDef_1182 g) ℂ} (h : PolynomialRingsNs64 n A) (h' : PolynomialRingsNs64 n B) : PolynomialRingsNs64 n fun z => A z - B z :=
  fun i j => by
    obtain ⟨P, a, b⟩ := h i j
    obtain ⟨Q, c, d⟩ := h' i j
    exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le a c), fun z => by simp [b, d]⟩

theorem PolynomialRingsNs64.mul {n m : ℕ} {A B : complexAnalyticDef_90 g → Matrix (polynomialRingsDef_1182 g) (polynomialRingsDef_1182 g) ℂ} (h : PolynomialRingsNs64 n A) (h' : PolynomialRingsNs64 m B) :
    PolynomialRingsNs64 (n + m) fun z => A z * B z := fun i j => by
  choose P a b using h i
  choose Q c d using fun k => h' k j
  exact ⟨∑ k, P k * Q k, totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (add_le_add (a k) (c k)),
    fun z => by simp [Matrix.mul_apply, b, d]⟩

theorem mvpoly_poly_matrix_exists_lem_4 : PolynomialRingsNs64 1 fun z : complexAnalyticDef_90 g => MatrixLinearNs192 (sym z) := by
  rintro (i | i) (j | j)
  exacts [⟨C ((1 : ArtinGaloisNs1088 g) i j), by simp, by simp [MatrixLinearNs192]⟩, ⟨-X (IsArtinGaloisLtPred2 i j), by simp, by simp [MatrixLinearNs192, matrix_linear_lt_lem_346]⟩,
    ⟨0, by simp, by simp [MatrixLinearNs192]⟩, ⟨0, by simp, by simp [MatrixLinearNs192]⟩]

theorem PolynomialRingsNs64.primeCardDef {A Y B : complexAnalyticDef_90 g → Matrix (polynomialRingsDef_1182 g) (polynomialRingsDef_1182 g) ℂ} (h1 : PolynomialRingsNs64 1 A) (h2 : PolynomialRingsNs64 2 Y) (h3 : PolynomialRingsNs64 1 B) (k : polynomialRingsDef_1182 g × polynomialRingsDef_1182 g) :
    ∃ c : matrixDef_236 g → MvPolynomial (complexAnalyticDef_106 g) ℂ, (∀ e, (c e).totalDegree ≤ 4) ∧
      ∀ d z, (A z * core_arithmetic_eq_lem_8784 d (Y z) * B z) k.1 k.2 = ∑ e, d e * eval z (c e) := by
  choose P a b using h1
  choose Q c d using h2
  choose R e f using h3
  refine ⟨fun u => P k.1 u.1.1 * Q u.2.1 u.2.2 * R u.1.2 k.2, fun u => (totalDegree_mul _ _).trans (add_le_add
    ((totalDegree_mul _ _).trans (add_le_add (a _ _) (c _ _))) (e _ _)), fun w z => ?_⟩
  have : ∀ i j, core_arithmetic_eq_lem_8784 w (Y z) i j = ∑ q : polynomialRingsDef_1182 g × polynomialRingsDef_1182 g, w ((i, j), q) * Y z q.1 q.2 := fun _ _ => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [Matrix.mul_apply, this, Finset.mul_sum, Finset.sum_mul, map_mul, ← b, ← d, ← f]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem core_arithmetic_prop_of_tendsto_lem_2 : ∃ c : matrixDef_236 g ⊕ matrixDef_236 g ⊕ matrixDef_236 g → matrixDef_236 g → MvPolynomial (complexAnalyticDef_106 g) ℂ, (∀ l e, (c l e).totalDegree ≤ 4) ∧
    ∀ d z, (∀ l, ∑ e, d e * eval z (c l e) = 0) ↔ CoreArithmeticNs2718 (core_arithmetic_eq_lem_8784 d) (MatrixLinearNs192 (sym z)) := by
  have a1 := mvpoly_poly_matrix_exists_lem_4 (g := g)
  have a2 := (PolynomialRingsNs64.IsAbelianHeightsLePred24 1 1).core_arithmetic_prop_lem_12 a1
  choose MatrixLinearNs1918 d0 h0 using fun k : matrixDef_236 g => a1.primeCardDef ((PolynomialRingsNs64.IsAbelianHeightsLePred24 2 (single k.1.1 k.1.2 1)).core_arithmetic_prop_lem_12
    ((a1.mul (PolynomialRingsNs64.IsAbelianHeightsLePred24 0 (single k.1.1 k.1.2 1))).mul a2)) a2 k.2
  choose ArtinGaloisNs1956 d1 h1 using fun k : matrixDef_236 g => a1.primeCardDef ((a2.mul (PolynomialRingsNs64.IsAbelianHeightsLePred24 0 (single k.1.1 k.1.2 1))).mul a1) (PolynomialRingsNs64.IsAbelianHeightsLePred24 1 1) k.2
  choose ArtinGaloisNs2232 d2 h2 using fun k : matrixDef_236 g => (PolynomialRingsNs64.IsAbelianHeightsLePred24 1 1).primeCardDef ((a2.mul (PolynomialRingsNs64.IsAbelianHeightsLePred24 0 (single k.1.1 k.1.2 1))).mul a1) a2 k.2
  refine ⟨Sum.elim MatrixLinearNs1918 (Sum.elim ArtinGaloisNs1956 ArtinGaloisNs2232), by rintro (l | l | l); exacts [d0 l, d1 l, d2 l], fun d z => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, ← h0, ← h1, ← h2, Matrix.mul_one, Matrix.one_mul]
  rw [polynomial_rings_iff_lem_564 _ _ (matrix_eq_lem_256 _ _)]
  generalize MatrixLinearNs192 (sym z) = U
  refine ⟨fun h => polynomial_rings_prop_of_matrix_lem _ (fun Y Y' a b => ?_) (fun a Y b => ?_) (by simp) fun q =>
    ⟨Matrix.ext fun i j => h.1 (q, i, j), Matrix.ext fun i j => h.2.1 (q, i, j), Matrix.ext fun i j => h.2.2 (q, i, j)⟩,
    fun h => ⟨fun k => congrFun₂ (h _).1 _ _, fun k => congrFun₂ (h _).2.1 _ _, fun k => congrFun₂ (h _).2.2 _ _⟩⟩
  · rw [show Y + Y' - U * (Y + Y') * (1 - U) = (Y - U * Y * (1 - U)) + (Y' - U * Y' * (1 - U)) by noncomm_ring]
    simp only [map_add, mul_add, add_mul, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, add_zero, and_self]
  · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, b.1, b.2.1, b.2.2, smul_zero, and_self]

end CoreArithmeticNs1418.C
