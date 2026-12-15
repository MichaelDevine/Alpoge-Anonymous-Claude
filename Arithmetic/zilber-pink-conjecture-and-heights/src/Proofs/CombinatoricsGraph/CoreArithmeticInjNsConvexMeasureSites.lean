import Proofs.ArtinGalois.MatrixLinearNs1698CoreArithmeticInj
import Proofs.WittSubspace.IArtinGaloisLe
import Proofs.ArtinGalois.CoreArithmeticInjNsArtinGaloisEq

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372 OptimalSubvarieties.MatrixLinearNs748 OptimalSubvarieties.MatrixLinearNs748.I
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred CardStruct)
open MatrixLinearNs790 (matrix_linear_exists_lem artinGaloisDef_98 SchemesCurvesNs116)
variable {g r : ℕ}

def ConvexMeasureSitesNs2 {κ : Type} [Fintype κ] (k : AlgClosureLoc10) (Z : κ → ℂ) (a b : ℕ) (x : ℂ) : Prop := x ∈ k ∧
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, ArtinGaloisNs2550 ν t → ν x ≤ t ^ a * val_iff_lem_8 ν Z ^ b
section
variable {κ : Type} [Fintype κ] {k : AlgClosureLoc10} {Z : κ → ℂ} {a a' b b' : ℕ} {x y : ℂ}
lemma ConvexMeasureSitesNs2.mul (h : ConvexMeasureSitesNs2 k Z a b x) (h' : ConvexMeasureSitesNs2 k Z a' b' y) : ConvexMeasureSitesNs2 k Z (a + a') (b + b') (x * y) :=
  ⟨mul_mem h.1 h'.1, fun Γ _ ν t p => by
    rw [map_mul, pow_add, pow_add, mul_mul_mul_comm]; exact mul_le_mul' (h.2 Γ ν t p) (h'.2 Γ ν t p)⟩
lemma ConvexMeasureSitesNs2.matrix_linear_exists_of_poly_lem {n : ℕ} (n0 : n ≠ 0) (hk : ex (1 / n) ∈ k) (e : x ^ n = 1) (h : ConvexMeasureSitesNs2 k Z a b y) : ConvexMeasureSitesNs2 k Z a b (x * y) := by
  have : NeZero n := ⟨n0⟩
  obtain ⟨i, -, rfl⟩ := (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_9808 n0).eq_pow_of_pow_eq_one e
  exact ⟨mul_mem (pow_mem hk i) h.1, fun Γ _ ν t p => by rw [map_mul, artin_galois_eq_lem_6886 ν n0 e, one_mul]; exact h.2 Γ ν t p⟩
lemma ConvexMeasureSitesNs2.up (h : ConvexMeasureSitesNs2 k Z a b x) (le : a ≤ a') : ConvexMeasureSitesNs2 k Z a' b x :=
  ⟨h.1, fun Γ _ ν t p => (h.2 Γ ν t p).trans (mul_le_mul' (pow_le_pow_right₀ p.1 le) le_rfl)⟩
lemma ConvexMeasureSitesNs2.core_arithmetic_prop_lem_8 {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, ConvexMeasureSitesNs2 k Z a b (f i)) :
    ConvexMeasureSitesNs2 k Z (a + s.card) b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun Γ _ ν t p => by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine ⟨add_mem (h i).1 ih.1, fun Γ _ ν t p => (p.2 _ _).trans ?_⟩
    rw [← add_assoc, pow_succ', mul_assoc]
    exact mul_le_mul' le_rfl (max_le (((h i).up (Nat.le_add_right _ _)).2 Γ ν t p) (ih.2 Γ ν t p))
lemma ConvexMeasureSitesNs2.sum_prod_mem_of_mvpoly_poly_lem {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, ConvexMeasureSitesNs2 k Z a b (f i)) :
    ConvexMeasureSitesNs2 k Z (s.card * a) (s.card * b) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun Γ _ ν t p => by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_one_mul, add_one_mul, mul_comm (f i)]
    exact ih.mul (h i)
lemma combinatorics_graph_le_lem_2992 (h1 : AbelianHeightsNs24) (IsConvexMeasureExistsPred82 : WittSubspaceNs1056 Z) {κ' : Type} [Fintype κ'] {x : κ' → ℂ} {s : ℂ} (s0 : s ≠ 0) (x0 : x ≠ 0)
    (h : ∀ i, ConvexMeasureSitesNs2 k Z a b (s * x i)) : ArtinGaloisNs2632 k x ∧ absDef_560 x ≤ b * absDef_560 Z + a := by
  refine ⟨fun i j => by rw [← mul_div_mul_left _ _ s0]; exact div_mem (h i).1 (h j).1, ?_⟩
  obtain ⟨i, -⟩ := Function.ne_iff.1 (artin_galois_ne_zero_lem_50 IsConvexMeasureExistsPred82).1
  have : Nonempty κ := ⟨i⟩
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (h1.2.1 κ Z IsConvexMeasureExistsPred82).2 b
  obtain ⟨a1, a2⟩ := (h1.1 κ' κ (s • x) (Z ^ b) a fun Γ _ ν t p => witt_subspace_le_of_fin_place_lem_78 fun i => by
    rw [tot_deg_le_lem_116]; exact (h i).2 Γ ν t p).2 matrix_linear_mem_lem_1776 (smul_ne_zero s0 x0)
  have := ((h1.2.1 κ' _ a1).1 s⁻¹ (inv_ne_zero s0)).2
  rw [inv_smul_smul₀ s0] at this
  rw [this, ← matrix_linear_ne_zero_lem_38]; exact a2
lemma artin_galois_prop_lem_1316 (h0 : CardStruct) [FiniteDimensional ℚ k] {v : κ → ℂ} (v0 : v ≠ 0) (h : ArtinGaloisNs2632 k v) : WittSubspaceNs1056 v ∧ WittSubspaceNs1056 (IsMvpolyPolyCoeffNeZeroPred v) := by
  refine ⟨(h0.1 κ v).2.1.2 ⟨v0, fun i j => MatrixLinearNs1698.mvpoly_poly_exists_of_ideal_prime_lem k (h i j)⟩, (h0.1 _ _).2.1.2 ⟨?_, fun i j =>
    MatrixLinearNs1698.mvpoly_poly_exists_of_ideal_prime_lem k (div_mem (h i.1 i.2) (h j.1 j.2))⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
  exact Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩
lemma combinatorics_graph_le_lem_410 (h0 : CardStruct) {v : κ → ℂ} (h : WittSubspaceNs1056 v) : 0 ≤ absDef_560 v := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨a, b⟩ := (h0.1 κ v).1 t ht
  exact a ▸ b
lemma card_le_lem_510 (h0 : CardStruct) (h1 : AbelianHeightsNs24) {v : κ → ℂ} (h : WittSubspaceNs1056 v) (h' : WittSubspaceNs1056 (IsMvpolyPolyCoeffNeZeroPred v)) : absDef_560 (IsMvpolyPolyCoeffNeZeroPred v) ≤ Fintype.card κ * absDef_560 v := by
  classical
  let s := Finset.univ.filter fun i => v i ≠ 0
  have := (combinatorics_graph_le_lem_2992 (k := ⊤) (a := 0) (b := s.card) h1 h (s := ∏ i ∈ s, v i)
    (Finset.prod_ne_zero_iff.2 fun i hi => (Finset.mem_filter.1 hi).2) (artin_galois_ne_zero_lem_50 h').1 fun p => ⟨trivial, fun Γ _ ν t _ => by
      by_cases c : v p.2 = 0
      · simp [IsMvpolyPolyCoeffNeZeroPred, c]
      have m : p.2 ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩
      rw [IsMvpolyPolyCoeffNeZeroPred, ← Finset.prod_erase_mul s v m, mul_assoc, mul_div_cancel₀ _ c, pow_zero, one_mul,
        ← Finset.card_erase_add_one m, pow_succ, map_mul, map_prod]
      exact mul_le_mul' (Finset.prod_le_pow_card _ _ _ fun i _ => artin_galois_le_lem_1446 ν v i) (artin_galois_le_lem_1446 ν v _)⟩).2
  rw [Nat.cast_zero, add_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) (combinatorics_graph_le_lem_410 h0 h))
end

def matrixMatrixDef_114 (x y : artinGaloisDef_1040 g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
lemma combinatorics_graph_eq_lem_3522 (x y z : artinGaloisDef_1040 g → ℝ) : matrixMatrixDef_114 (x + y) z = matrixMatrixDef_114 x z + matrixMatrixDef_114 y z := by simp [matrixMatrixDef_114, add_dotProduct]
lemma combinatorics_graph_eq_lem_1520 (x y z : artinGaloisDef_1040 g → ℝ) : matrixMatrixDef_114 x (y + z) = matrixMatrixDef_114 x y + matrixMatrixDef_114 x z := by simp [matrixMatrixDef_114, mulVec_add, dotProduct_add]
lemma combinatorics_graph_eq_lem_5926 (x y : artinGaloisDef_1040 g → ℝ) : matrixMatrixDef_114 y x = -matrixMatrixDef_114 x y := by
  rw [matrixMatrixDef_114, matrixMatrixDef_114, dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
lemma abs_lt_lem_172 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
lemma matrix_sum_eq_lem_172 (x y : artinGaloisDef_1040 g → ℝ) : MatrixLinearNs790.artinGaloisDef_26 (-J (Fin g) ℤ) x y = -matrixMatrixDef_114 x y := by
  rw [MatrixLinearNs790.artinGaloisDef_26, matrixMatrixDef_114, Matrix.map_neg _ Int.cast_neg, abs_lt_lem_172, neg_mulVec, dotProduct_neg]
lemma convex_measure_eq_lem_46 (τ : ArtinGaloisNs1088 g) (x y : artinGaloisDef_1040 g → ℝ) : core_arithmetic_le_lem_36 τ x y = ex ((-matrixMatrixDef_114 x y / 2 : ℝ) : ℂ) * MatrixLinearNs1854.IsArtinGaloisLePred46 τ (x + y) := by
  rw [core_arithmetic_le_lem_36]; push_cast; rfl
lemma card_le_of_mvpoly_poly_lem_46 (τ : ArtinGaloisNs1088 g) (x y : artinGaloisDef_1040 g → ℝ) : SchemesCurvesNs116 (-J (Fin g) ℤ) x (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) y = core_arithmetic_le_lem_36 τ x y := by
  rw [convex_measure_eq_lem_46, SchemesCurvesNs116, matrix_sum_eq_lem_172, add_comm]; rfl
lemma deriv_coeff_abs_mem_lem {x : ℂ} {N : ℕ} (a : ℤ) (e : x ^ N = 1) : (x ^ a) ^ N = 1 := by
  rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, e, _root_.one_zpow]
lemma combinatorics_graph_eq_lem_3666 {N : ℕ} (MatrixLinearNs996 : N ≠ 0) (a b : artinGaloisDef_1040 g → ℤ) : ex ((-matrixMatrixDef_114 (matrix_linear_exists_lem N a) (matrix_linear_exists_lem N b) / 2 : ℝ) : ℂ) ^ (2 * N ^ 2) = 1 := by
  have := matrix_linear_eq_lem_3244 (-J (Fin g) ℤ) N a b
  rw [matrix_sum_eq_lem_172] at this
  change MatrixLinearNs790.complexAnalyticDef_42 _ ^ _ = 1
  rw [this]
  exact deriv_coeff_abs_mem_lem _ (Complex.isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)).pow_eq_one
def matrixLinearDef_906 (S : ArtinGaloisNs1088 r) (m : Fin r → ℤ) : ℂ := (fun j => (m j : ℂ)) ⬝ᵥ S *ᵥ fun j => (m j : ℂ)
lemma combinatorics_graph_eq_lem_580 (S S' : ArtinGaloisNs1088 r) (m : Fin r → ℤ) : matrixLinearDef_906 (S + S') m = matrixLinearDef_906 S m + matrixLinearDef_906 S' m := by
  rw [matrixLinearDef_906, add_mulVec, dotProduct_add]; rfl
lemma combinatorics_graph_eq_lem_4700 (S : MatrixLinearNs1734 r ℝ) (m : Fin r → ℤ) : matrixLinearDef_906 (matrixMatrixDef_14 S) m = ((artinGaloisDef_98 m ⬝ᵥ S *ᵥ artinGaloisDef_98 m : ℝ) : ℂ) := by
  simp [matrixLinearDef_906, matrixMatrixDef_14, artinGaloisDef_98, dotProduct, mulVec]
lemma combinatorics_graph_eq_lem_242 (b v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ) (m : Fin r → ℝ) : m ⬝ᵥ (bᵀ * J (Fin g) ℝ * v) *ᵥ m = matrixMatrixDef_114 (b *ᵥ m) (v *ᵥ m) := by
  rw [matrixMatrixDef_114, ← vecMul_transpose b m, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
lemma combinatorics_graph_eq_lem_2050 (b v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ) (m : Fin r → ℝ) : m ⬝ᵥ ((2 : ℝ)⁻¹ • matrixLinearDef_962 b v) *ᵥ m = -matrixMatrixDef_114 (b *ᵥ m) (v *ᵥ m) := by
  rw [smul_mulVec, dotProduct_smul, matrixLinearDef_962, sub_mulVec, dotProduct_sub, combinatorics_graph_eq_lem_242, combinatorics_graph_eq_lem_242, combinatorics_graph_eq_lem_5926, smul_eq_mul]; ring
lemma combinatorics_graph_eq_lem_4416 (τ : ArtinGaloisNs1088 g) (x : artinGaloisDef_1040 g → ℝ) (b v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ) (s : ArtinGaloisNs1088 r) (m : Fin r → ℤ) :
    core_arithmetic_le_lem_36 τ x ((v + b) *ᵥ artinGaloisDef_98 m) * ex (matrixLinearDef_906 (s + matrixMatrixDef_14 ((2 : ℝ)⁻¹ • matrixLinearDef_962 b v)) m / 2) =
      ex ((-matrixMatrixDef_114 x (b *ᵥ artinGaloisDef_98 m) / 2 : ℝ) : ℂ) * (core_arithmetic_le_lem_36 τ (x + b *ᵥ artinGaloisDef_98 m) (v *ᵥ artinGaloisDef_98 m) * ex (matrixLinearDef_906 s m / 2)) := by
  rw [convex_measure_eq_lem_46, convex_measure_eq_lem_46, add_mulVec, combinatorics_graph_eq_lem_580, combinatorics_graph_eq_lem_4700, combinatorics_graph_eq_lem_2050, combinatorics_graph_eq_lem_1520, combinatorics_graph_eq_lem_3522, add_comm (v *ᵥ artinGaloisDef_98 m), ← add_assoc,
    mul_right_comm, ← MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_10166, mul_right_comm (ex _) (MatrixLinearNs1854.IsArtinGaloisLePred46 _ _), ← mul_assoc, ← MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_10166, ← MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_10166]
  congr 2; push_cast; ring
lemma matrix_linear_eq_lem_5244 {κ : Type} [Fintype κ] {D : ℕ} (A : Matrix (artinGaloisDef_1040 g) κ ℤ) {B : Matrix (artinGaloisDef_1040 g) κ ℝ}
    (h : ∀ i j, B i j = A i j / D) (N : ℕ) (a : κ → ℤ) : B *ᵥ matrix_linear_exists_lem N a = matrix_linear_exists_lem (D * N) (A *ᵥ a) := by
  ext i
  simp only [mulVec, dotProduct, matrix_linear_exists_lem, h, Int.cast_sum, Int.cast_mul, Nat.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => div_mul_div_comm _ _ _ _
lemma combinatorics_graph_exists_lem_152 {N N' : ℕ} (h : N ∣ N') (h0 : N' ≠ 0) (a : artinGaloisDef_1040 g → ℤ) : ∃ a', matrix_linear_exists_lem N a = matrix_linear_exists_lem N' a' := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q • a, by rw [mul_comm, matrix_linear_ne_lem_118 (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0))]⟩

def CoreArithmeticLawsNs8 (g M : ℕ) : Prop := 0 < M ∧ ∀ r, (∀ T ∈ absDef_574 g r, co M T ≠ 0) ∧ ∃ c C : ℕ, ∀ (T : ArtinGaloisNs1088 (g + r)) k, MatrixLinearNs1698.CoreArithmeticNs1482 M T k →
  ∀ (N n : ℕ) (𝓜 : Finset (Fin r → ℤ)), 0 < N → (∀ m ∈ 𝓜, ∑ j, |m j| ≤ n) →
    ∃ (k' : AlgClosureLoc10) (κ : Type) (_ : Fintype κ) (Z : κ → ℂ) (ϑ : ℂ), ϑ ≠ 0 ∧ FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧ WittSubspaceNs1056 Z ∧
      absDef_560 Z ≤ C + absDef_560 (IsMvpolyPolyCoeffNeZeroPred (co M T)) ∧ ∀ x, ∀ m ∈ 𝓜, ConvexMeasureSitesNs2 k' Z (c * (n ^ 2 + 1)) (c * (n ^ 2 + 1)) (polynomial_rings_eq_lem_1228 T (matrix_linear_exists_lem N x) m / ϑ)
lemma val_prod_le_lem (E : Ext) (h0 : CardStruct) (h1 : AbelianHeightsNs24) (polynomial_rings_le_lem_1756 : MatrixLinearNs1506) (matrix_linear_le_lem_2338 : MatrixLinearNs1698.IsPolynomialRingsExistsPred54) (dg : IsFinrankExistsPred62) (g : ℕ) : ConvexMeasureNs412 (CoreArithmeticLawsNs8 g) := by
  refine MatrixLinearNs1698.supp_le_lem_24 (MatrixLinearNs1698.matrix_linear_eq_lem_3854 (E.b.2.2.2.1 g) (matrix_linear_le_lem_2338 g)) fun M M0 ⟨⟨c₁, 𝒯, G⟩, matrix_linear_le_lem_2338⟩ => ⟨M0, fun r => ?_⟩
  have off := (E.b.2.2.2.2.1 g r M c₁ 𝒯 G).off
  have ne : ∀ T ∈ absDef_574 g r, co M T ≠ 0 := fun T hT => ((off T hT).2 none).elim fun c hc => Function.ne_iff.2 ⟨_, hc⟩
  obtain ⟨e, he⟩ := polynomial_rings_le_lem_1756 g
  obtain ⟨c, hc⟩ := dg g r M M0
  obtain ⟨C, hC⟩ := exists_nat_ge (absDef_560 ![(1 : ℂ), 1 / 2])
  refine ⟨ne, e + c, C, fun T k core_arithmetic_ne_zero_lem_632 N n 𝓜 MatrixLinearNs996 hm => ?_⟩
  have := core_arithmetic_ne_zero_lem_632.2.1
  have := MatrixLinearNs1698.sum_exists_of_lin_indep_lem k
  obtain ⟨c₀, n0⟩ := (off T core_arithmetic_ne_zero_lem_632.1).2 none
  have one : IsMvpolyPolyCoeffNeZeroPred (co M T) ((none, c₀), (none, c₀)) = 1 := div_self n0
  rw [(((E.b.2.1 g r).1 T core_arithmetic_ne_zero_lem_632.1).2.2.2 M (none, c₀)).2] at n0
  obtain ⟨k', fd, le, IsHasSumEqPred, z, core_arithmetic_eq_lem_15176⟩ := hc T k N 𝓜 MatrixLinearNs996 fun σ f => matrix_linear_le_lem_2338 r T k σ core_arithmetic_ne_zero_lem_632 f
  have a2 : WittSubspaceNs1056 ![(1 : ℂ), 1 / 2] := (artin_galois_prop_lem_1316 (k := k) h0 (Function.ne_iff.2 ⟨0, by simp⟩) fun i j =>
    div_mem (by fin_cases i <;> simp) (by fin_cases j <;> simp)).1
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := h1.2.2 _ _ _ _ a2 (artin_galois_prop_lem_1316 h0 (ne T core_arithmetic_ne_zero_lem_632.1) core_arithmetic_ne_zero_lem_632.2.2.2).2
  refine ⟨k', _, inferInstance, _, _, n0, fd, le,
    IsHasSumEqPred.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))), z, matrix_linear_mem_lem_1776, by rw [matrix_linear_ne_zero_lem_38]; linarith,
    fun x m h => ⟨core_arithmetic_eq_lem_15176 c₀ x m h, fun Γ _ ν t p => ?_⟩⟩
  have : Nonempty (Fin 2 × tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) := ⟨0, (none, c₀), (none, c₀)⟩
  have b := (artin_galois_le_lem_1446 ν _ 0).trans (he r M G.polynomial_rings_prop_lem_952.2.1 M0 T core_arithmetic_ne_zero_lem_632.1 c₀ n0 N n x m MatrixLinearNs996 (hm m h) Γ ν t p)
  rw [tot_deg_le_lem_116] at b
  have l := Nat.mul_le_mul_right (n ^ 2 + 1) (Nat.le_add_right e c)
  exact b.trans (mul_le_mul' (pow_le_pow_right₀ p.1 l) (pow_le_pow_right₀
    (le_trans (by simp [one]) (artin_galois_le_lem_1446 ν _ (0, (none, c₀), (none, c₀)))) l))

end OptimalSubvarieties.CoreArithmeticInjNs
