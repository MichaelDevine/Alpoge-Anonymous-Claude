import Proofs.CoreArithmetic.GCoeffDegSum
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.G
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.CoreArithmeticNs4000 (artinGaloisDef_1422 L CoreArithmeticNs3092 CoreArithmeticNs3660 MatrixLinearNs1366 CoreArithmeticNs626 ArtinGaloisNs2546 CoreArithmeticNs1448 LinearRecurrenceNs110 submoduleDef_248 sumDef polynomial_rings_eq_of_matrix_lem_166 witt_subspace_eq_lem_2366 complexAnalyticDef_22 matrix_zmod_iff_lem_18 ideal_matrix_prime_iff_lem_2 schemesCurvesDef_320 core_arithmetic_iff_lem_432 CoreArithmeticNs3798 AbelianHeightsNs314 matrixDef_610 IsMatrixIffPred2 matrix_linear_eq_lem_12874)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : ArtinGaloisNs1088 (g + r)} {u : ℕ → AbelianHeightsNs14 (g + r) ℤ}
variable {g₁ r₁ : ℕ}

def matrix_exists_lem_184 (r : ℕ) (n : Fin g → ℤ) : Fin (g + r) → ℤ := Fin.addCases n fun _ => 0
theorem sum_eq_lem_520 (T : ArtinGaloisNs1088 (g + r)) (y : artinGaloisDef_1040 (g + r) → ℚ) : matrix_linear_ne_zero_lem_22 T y = ∑' n, CoreArithmeticNs4000.term T (fun i => (y i : ℂ)) (matrix_exists_lem_184 r n) := by
  refine tsum_congr fun n => ?_
  have : (fun j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + -(y (.inr j) : ℂ)) =
      submoduleDef_248 (matrix_exists_lem_184 r n) - (fun i => (y i : ℂ)) ∘ .inr := by
    ext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [matrix_exists_lem_184, CoreArithmeticNs4000.complex_analytic_eq_lem_268, sub_eq_add_neg]
  simp only [this, CoreArithmeticNs4000.term]
  congr 1
  generalize submoduleDef_248 (matrix_exists_lem_184 r n) - _ = w
  simp [dotProduct, sub_eq_add_neg, neg_div]
theorem norm_eq_lem_336 (hT : T ∈ absDef_574 g r) (y : artinGaloisDef_1040 (g + r) → ℂ) : Summable fun n => ‖CoreArithmeticNs4000.term T y (matrix_exists_lem_184 r n)‖ := by
  have : ∀ z n, CoreArithmeticNs4000.matrixLinearDef_1484 T z (matrix_exists_lem_184 r n) = CoreArithmeticNs4000.matrixLinearDef_1484 (tau_2 T) (z ∘ Fin.castAdd r) n := fun z n => by
    simp [CoreArithmeticNs4000.matrixLinearDef_1484, dotProduct, mulVec, Fin.sum_univ_add, matrix_exists_lem_184, tau_2, CoreArithmeticNs4000.complex_analytic_eq_lem_268]
  simp only [CoreArithmeticNs4000.matrix_linear_eq_lem_7446 hT.1, norm_mul, this]; exact (CoreArithmeticNs4000.norm_eq_lem_230 hT.2 _).mul_left _
def matrixDef_724 (g₁ r₁ g r : ℕ) : artinGaloisDef_1040 (g₁ + r₁) ⊕ artinGaloisDef_1040 (g + r) ≃ artinGaloisDef_1040 ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((convex_measure_eq_lem_4402 g₁ r₁ g r).sumCongr (convex_measure_eq_lem_4402 g₁ r₁ g r))
theorem core_arithmetic_eq_lem_7274 {R : Type} [Zero R] (A : AbelianHeightsNs14 (g₁ + r₁) R) (B : AbelianHeightsNs14 (g + r) R) (p q) :
    matrixLinearDef_806 A B (matrixDef_724 g₁ r₁ g r p) (matrixDef_724 g₁ r₁ g r q) = fromBlocks A 0 0 B p q := by
  change fromBlocks A 0 0 B ((matrixDef_724 g₁ r₁ g r).symm _) ((matrixDef_724 g₁ r₁ g r).symm _) = _
  simp
theorem core_arithmetic_eq_lem_2392 (i) : matrixDef_724 g₁ r₁ g r (.inl (.inl i)) = .inl (convex_measure_eq_lem_4402 g₁ r₁ g r (.inl i)) := rfl
theorem core_arithmetic_eq_lem_20512 (i) : matrixDef_724 g₁ r₁ g r (.inl (.inr i)) = .inr (convex_measure_eq_lem_4402 g₁ r₁ g r (.inl i)) := rfl
theorem core_arithmetic_eq_lem_17784 (i) : matrixDef_724 g₁ r₁ g r (.inr (.inl i)) = .inl (convex_measure_eq_lem_4402 g₁ r₁ g r (.inr i)) := rfl
theorem core_arithmetic_mem_lem_494 (i) : matrixDef_724 g₁ r₁ g r (.inr (.inr i)) = .inr (convex_measure_eq_lem_4402 g₁ r₁ g r (.inr i)) := rfl
theorem core_arithmetic_eq_lem_16738 {s : ArtinGaloisNs1088 (g₁ + r₁)} (hs : s ∈ absDef_574 g₁ r₁) (hT : T ∈ absDef_574 g r) (y : artinGaloisDef_1040 ((g₁ + g) + (r₁ + r)) → ℚ) :
    matrix_linear_ne_zero_lem_22 (zmodDef_96 s T) y = matrix_linear_ne_zero_lem_22 s (fun i => y (matrixDef_724 g₁ r₁ g r (.inl i))) * matrix_linear_ne_zero_lem_22 T fun i => y (matrixDef_724 g₁ r₁ g r (.inr i)) := by
  rw [sum_eq_lem_520, sum_eq_lem_520, sum_eq_lem_520, tsum_mul_tsum_of_summable_norm (norm_eq_lem_336 hs _) (norm_eq_lem_336 hT _),
    ← (Fin.appendEquiv g₁ g).tsum_eq]
  refine tsum_congr fun n => ?_
  have e1 : ∀ i, matrix_exists_lem_184 (r₁ + r) (Fin.appendEquiv g₁ g n) (convex_measure_eq_lem_4402 g₁ r₁ g r (.inl i)) = matrix_exists_lem_184 r₁ n.1 i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [matrix_exists_lem_184, convex_measure_eq_lem_4402]
  have e2 : ∀ i, matrix_exists_lem_184 (r₁ + r) (Fin.appendEquiv g₁ g n) (convex_measure_eq_lem_4402 g₁ r₁ g r (.inr i)) = matrix_exists_lem_184 r n.2 i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [matrix_exists_lem_184, convex_measure_eq_lem_4402]
  simp only [CoreArithmeticNs4000.term, ← CoreArithmeticNs4000.artin_galois_eq_lem_10166, dotProduct, mulVec, ← (convex_measure_eq_lem_4402 g₁ r₁ g r).sum_comp, Fintype.sum_sum_type, zmodDef_96,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Pi.sub_apply, CoreArithmeticNs4000.complex_analytic_eq_lem_268,
    Function.comp, e1, e2, core_arithmetic_eq_lem_2392, core_arithmetic_eq_lem_20512, core_arithmetic_eq_lem_17784, core_arithmetic_mem_lem_494]
  congr 1; ring
theorem core_arithmetic_prop_lem_3100 {N : ℕ} {A A' : AbelianHeightsNs14 (g₁ + r₁) ℤ} {B B' : AbelianHeightsNs14 (g + r) ℤ} (h : TensorLiouvilleNs68 N A A') (h' : TensorLiouvilleNs68 N B B') :
    TensorLiouvilleNs68 N (matrixLinearDef_806 A B) (matrixLinearDef_806 A' B') := fun p q => by
  obtain ⟨p | p, rfl⟩ := (matrixDef_724 g₁ r₁ g r).surjective p <;> obtain ⟨q | q, rfl⟩ := (matrixDef_724 g₁ r₁ g r).surjective q <;>
    rw [Matrix.sub_apply, core_arithmetic_eq_lem_7274, core_arithmetic_eq_lem_7274]
  exacts [h p q, by simp, by simp, h' p q]
theorem core_arithmetic_eq_lem_13680 (A : AbelianHeightsNs14 (g₁ + r₁) ℤ) (B : AbelianHeightsNs14 (g + r) ℤ) :
    matrixLinearDef_806 A B = (fromBlocks A 0 0 B).submatrix (matrixDef_724 g₁ r₁ g r).symm (matrixDef_724 g₁ r₁ g r).symm := rfl
theorem matrix_eq_lem_304 (A A' : AbelianHeightsNs14 (g₁ + r₁) ℤ) (B B' : AbelianHeightsNs14 (g + r) ℤ) : matrixLinearDef_806 A B * matrixLinearDef_806 A' B' = matrixLinearDef_806 (A * A') (B * B') := by
  rw [core_arithmetic_eq_lem_13680, core_arithmetic_eq_lem_13680, core_arithmetic_eq_lem_13680, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem core_arithmetic_eq_lem_9168 (A : AbelianHeightsNs14 (g₁ + r₁) ℤ) (B : AbelianHeightsNs14 (g + r) ℤ) : (matrixLinearDef_806 A B)ᵀ = matrixLinearDef_806 Aᵀ Bᵀ := by simp [matrixLinearDef_806, fromBlocks_transpose]
theorem core_arithmetic_eq_lem_3196 (k : ℤ) : k • J (Fin ((g₁ + g) + (r₁ + r))) ℤ = matrixLinearDef_806 (k • J (Fin (g₁ + r₁)) ℤ) (k • J (Fin (g + r)) ℤ) := by
  ext p q
  obtain ⟨p, rfl⟩ := (matrixDef_724 g₁ r₁ g r).surjective p
  obtain ⟨q, rfl⟩ := (matrixDef_724 g₁ r₁ g r).surjective q
  rw [core_arithmetic_eq_lem_7274]
  rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
    simp [J, core_arithmetic_eq_lem_2392, core_arithmetic_eq_lem_20512, core_arithmetic_eq_lem_17784, core_arithmetic_mem_lem_494, one_apply, -zsmul_eq_mul]
theorem core_arithmetic_eq_lem_16256 (l1 : coefficientNorm) (val_fld_146 : IsMatrixLinearIffPred48) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (m : TensorLiouvilleStruct16 σ T T' u) {s s' : ArtinGaloisNs1088 (g₁ + r₁)} {u₁ : ℕ → AbelianHeightsNs14 (g₁ + r₁) ℤ}
    (m₁ : TensorLiouvilleStruct16 σ s s' u₁) : TensorLiouvilleStruct16 σ (zmodDef_96 s T) (zmodDef_96 s' T') fun N => matrixLinearDef_806 (u₁ N) (u N) := by
  have a := ((val_fld_146 g₁ r₁ g r).1 s T).1.2 ⟨m₁.src, m.src⟩
  have b := ((val_fld_146 g₁ r₁ g r).1 s' T').1.2 ⟨m₁.tgt, m.tgt⟩
  obtain ⟨κ, hκ, V⟩ := m.val
  obtain ⟨κ₁, hκ₁, V₁⟩ := m₁.val
  refine core_arithmetic_prop_lem_2658 l1 mvpoly_poly_eq_lem_1986 a b (zmod_eq_lem_808 mvpoly_poly_eq_lem_1986 a b (fun N N' p q => core_arithmetic_prop_lem_3100 (m₁.core_arithmetic_ne_zero_lem_468 N N' p q) (m.core_arithmetic_ne_zero_lem_468 N N' p q)) (fun N j => ?_)
    (fun N hN => ?_) ⟨κ₁ * κ, mul_ne_zero hκ₁ hκ, fun N N' p q y => ?_⟩)
  · have e1 : ∀ j, Sum.inr (Fin.natAdd (g₁ + g) (Fin.castAdd r j)) = matrixDef_724 g₁ r₁ g r (.inl (.inr (Fin.natAdd g₁ j))) :=
      fun j => by simp [core_arithmetic_eq_lem_20512, convex_measure_eq_lem_4402]
    have e2 : ∀ j, Sum.inr (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j)) = matrixDef_724 g₁ r₁ g r (.inr (.inr (Fin.natAdd g j))) :=
      fun j => by simp [core_arithmetic_mem_lem_494, convex_measure_eq_lem_4402]
    ext x
    obtain ⟨x, rfl⟩ := (matrixDef_724 g₁ r₁ g r).surjective x
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [e1, core_arithmetic_eq_lem_7274]; rcases x with x | x <;> simp [m₁.row, Pi.single_apply]
    · rw [e2, core_arithmetic_eq_lem_7274]; rcases x with x | x <;> simp [m.row, Pi.single_apply]
  · obtain ⟨k, h1, h2⟩ := m.mul N hN
    obtain ⟨k₁, h3, h4⟩ := m₁.mul N hN
    refine ⟨k, h1, ?_⟩
    rw [core_arithmetic_eq_lem_3196 k, ← one_smul ℤ (J (Fin ((g₁ + g) + (r₁ + r))) ℤ), core_arithmetic_eq_lem_3196, one_smul, one_smul, core_arithmetic_eq_lem_9168, matrix_eq_lem_304, matrix_eq_lem_304]
    exact core_arithmetic_prop_lem_3100 (matrix_zmod_iff_lem_18.2 ((matrix_zmod_iff_lem_18.1 h4).trans (by
      rw [CoreArithmeticNs4000.matrix_zmod_iff_lem, CoreArithmeticNs4000.matrix_zmod_iff_lem, CoreArithmeticNs4000.zmod_eq_lem_1032 hN (h3.symm.trans h1)]))) h2
  · rw [core_arithmetic_eq_lem_16738 m₁.src m.src, core_arithmetic_eq_lem_16738 m₁.tgt m.tgt, map_mul, V₁ N N' p q fun i => y (matrixDef_724 g₁ r₁ g r (.inl i)),
      V N N' p q fun i => y (matrixDef_724 g₁ r₁ g r (.inr i)), mul_mul_mul_comm]
    congr 3 <;> ext i <;>
      simp only [mulVec, dotProduct, ← (matrixDef_724 g₁ r₁ g r).sum_comp, core_arithmetic_eq_lem_7274, Fintype.sum_sum_type (α₁ := artinGaloisDef_1040 (g₁ + r₁)),
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add]
theorem core_arithmetic_eq_lem_22682 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_146 : IsMatrixLinearIffPred48) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) : IsMatrixExistsPred112 := by
  refine fun g r => ⟨fun σ T T' u m => ⟨?_, fun σ' T'' u' m' => core_arithmetic_prop_lem_2658 l1 mvpoly_poly_eq_lem_1986 m.src m'.tgt ?_,
    fun _ _ _ _ _ m₁ => core_arithmetic_eq_lem_16256 l1 val_fld_146 mvpoly_poly_eq_lem_1986 m m₁, fun _ D => core_arithmetic_exists_of_matrix_lem_8 l1 abelian_heights_eq_lem_2914 mvpoly_poly_eq_lem_1986 m D⟩,
    fun γ a b _ hT => core_arithmetic_eq_lem_3294 l1 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 mvpoly_poly_eq_lem_1986 γ a b hT⟩
  · obtain ⟨W, a, b⟩ := (IsMatrixLinearLePred76 mvpoly_poly_eq_lem_1986 m).core_arithmetic_eq_lem_90 (schemesCurvesDef_320 l1 m.pure.tgt)
    refine ⟨_, core_arithmetic_eq_lem_7720 l1 mvpoly_poly_eq_lem_1986 m.tgt m.src a, fun N hN => core_arithmetic_iff_lem_886.1 (matrix_zmod_iff_lem_18.2 ?_)⟩
    rw [core_arithmetic_eq_lem_21892, core_arithmetic_eq_lem_20586, map_mul, (b N hN).1, witt_subspace_eq_lem_2272, submatrix_one_equiv, map_one]
  · simp only [core_arithmetic_eq_lem_21892]
    exact ⟨(IsMatrixLinearLePred76 mvpoly_poly_eq_lem_1986 m).am.trans (IsMatrixLinearLePred76 mvpoly_poly_eq_lem_1986 m').am, fun N j => (((IsMatrixLinearLePred76 mvpoly_poly_eq_lem_1986 m').row N).mul _ j).trans ((IsMatrixLinearLePred76 mvpoly_poly_eq_lem_1986 m).row N j)⟩

end OptimalSubvarieties.G
