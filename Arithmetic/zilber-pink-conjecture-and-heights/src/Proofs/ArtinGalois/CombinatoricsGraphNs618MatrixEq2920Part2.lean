module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs50
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.CoreArithmetic.CoreArithmeticNs786PPConvexMeasureEqPart2
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace ArtinGaloisNs2246

theorem matrix_eq_lem_2920 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : M.Sub ι) : (A.convex_measure_eq_lem_4092 B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) = A ⊔ B := by
  rw [CoreArithmeticNs786.matrix_eq_lem_1318, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_eq_lem_46, Matrix.fromCols_mul_fromRows,
    Matrix.fromCols_mul_fromRows]
  simp

theorem artin_galois_prop_lem_118 {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {κ : Type} [DecidableEq κ] :
    (toF (toCoreArithmeticNs16 (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) : Matrix κ (κ ⊕ κ) 𝔽) =
      Matrix.fromCols (1 : Matrix κ κ 𝔽) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem matrix_eq_of_ideal_prime_lem_2 {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : ConvexMeasureNs826.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S S' : M.Sub κ) :
    B.matrixPrimeDef_8 S S' = B.tau_2 (toCoreArithmeticNs16 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.convex_measure_eq_lem_4092 S') := by
  unfold TensorLiouvilleNs6.matrixPrimeDef_8 TensorLiouvilleNs6.tau_2 TensorLiouvilleNs6.polynomial_rings_le_of_nat_deg_lem
  rw [artin_galois_prop_lem_118, matrix_eq_lem_2920, B.prop_fld_1888, B.iso_map, OrderIso.apply_symm_apply,
    matrix_eq_lem_2920]

theorem core_arithmetic_eq_lem_12282 {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    matrixDef_274 ℚ f * matrixDef_274 ℚ f.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, matrixDef_274, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (f.symm k')]
  · simp [eq_comm]
  · intro i _ hi
    have : f.symm k' ≠ i := fun e => hi e.symm
    simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
  · simp

section MatrixLinearNs2330
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem artin_galois_eq_lem_4906 : matrixDef_8 b (IsCoreArithmeticExistsPred526 L (Sum.inl : κ → κ ⊕ κ')) =
    IsCoreArithmeticExistsPred526 ℚ (Sum.inl : κ × D → κ × D ⊕ κ' × D) * matrixDef_274 ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (k, a))]
  · rcases j with j | j
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274, Finsupp.single_apply]
    · simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274]
  · intro x _ hx
    simp [IsCoreArithmeticExistsPred526, hx]
  · simp

theorem artin_galois_eq_lem_1240 : matrixDef_8 b (IsCoreArithmeticExistsPred526 L (Sum.inr : κ' → κ ⊕ κ')) =
    IsCoreArithmeticExistsPred526 ℚ (Sum.inr : κ' × D → κ × D ⊕ κ' × D) * matrixDef_274 ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, a))]
  · rcases j with j | j
    · simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274]
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [matrixDef_8, IsCoreArithmeticExistsPred526, matrixDef_274, Finsupp.single_apply]
  · intro x _ hx
    simp [IsCoreArithmeticExistsPred526, hx]
  · simp

end MatrixLinearNs2330

theorem matrix_eq_lem_1948 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {κ : Type} [Fintype κ] [DecidableEq κ] :
    matrixDef_8 ω (toCoreArithmeticNs16 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1) : Matrix κ (κ ⊕ κ) (𝓞 L)) =
      (Matrix.fromCols (1 : Matrix (κ × D) (κ × D) ℤ) 1).submatrix id (Equiv.sumProdDistrib κ κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j <;> rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
    first
          | simp [matrixDef_8, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [matrixDef_8, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [matrixDef_8, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [matrixDef_8, Matrix.one_apply, Finsupp.single_apply]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrix_linear_eq_lem_3066 (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.convex_measure_eq_lem_4092 S') =
      MatrixLinearNs110.combinatoricsGraphDef_24 (Equiv.sumProdDistrib κ κ' h.D).symm (MatrixLinearNs110.matrix_linear_prop_lem_1388 (h.e κ S) (h.e κ' S')) := by
  dsimp only [MatrixLinearNs110.combinatoricsGraphDef_24, MatrixLinearNs110.matrix_linear_prop_lem_1388]
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (s := matrixDef_274 ℚ (Equiv.sumProdDistrib κ κ' h.D))
      (by simpa using core_arithmetic_eq_lem_12282 (Equiv.sumProdDistrib κ κ' h.D).symm)
      (core_arithmetic_eq_lem_12282 (Equiv.sumProdDistrib κ κ' h.D)),
    CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, map_inf, h.matrix_fld_14, h.matrix_fld_14, CoreArithmeticNs170.Sub.matrix_eq_lem_32, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
    CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, artin_galois_eq_lem_4906, artin_galois_eq_lem_1240]

theorem artin_galois_prop_lem_868 {O K : Type} [CommRing O] [CommRing K] (ι : O →+* K) {κ : Type} [DecidableEq κ] :
    ((toCoreArithmeticNs16 (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)).map ι : Matrix κ (κ ⊕ κ) K) =
      Matrix.fromCols (1 : Matrix κ κ K) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem artin_galois_ne_lem_110 (h : ConvexMeasureReductionNs L) {κ : Type} [Fintype κ] [DecidableEq κ] (S S' : h.W.M.Sub κ)
    (hS : h.W.ConvexMeasureNs104 S) (hS' : h.W.ConvexMeasureNs104 S') (p : CoreArithmeticNs226 L) : (h.core_arithmetic_eq_lem_17920 p).matrixPrimeDef_8 S S' ≠ ∞ := by
  classical
  have hX : h.A.ConvexMeasureNs104 (MatrixLinearNs110.matrix_linear_prop_lem_1388 (h.e κ S) (h.e κ S')) := MatrixLinearNs110.convex_measure_eq_lem_7706 (h.finrank_prop_lem_20 S hS) (h.finrank_prop_lem_20 S' hS')
  have hfin : h.A.logPrimeSumDef_10 (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
      (MatrixLinearNs110.matrix_linear_prop_lem_1388 (h.e κ S) (h.e κ S')) ≠ ∞ := h.deg.summable _ _ hX
  have hA : h.A.matrixMatrixPrimeDef p.1.P (matrixDef_8 h.ω (toCoreArithmeticNs16 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)))
      (h.e (κ ⊕ κ) (S.convex_measure_eq_lem_4092 S')) =
        h.A.matrixMatrixPrimeDef p.1.P (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
          (MatrixLinearNs110.matrix_linear_prop_lem_1388 (h.e κ S) (h.e κ S')) := by
    rw [matrix_linear_eq_lem_3066, matrix_eq_lem_1948]
    exact MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_4 p.1.P (Equiv.sumProdDistrib κ κ h.D).symm (Equiv.refl _) _ _
  have hle := h.matrix_sum_eq_lem_206 p.1.P {p} (fun q hq => by rw [Finset.mem_singleton.1 hq])
    (toCoreArithmeticNs16 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.convex_measure_eq_lem_4092 S')
  rw [Finset.sum_singleton, hA] at hle
  rw [matrix_eq_of_ideal_prime_lem_2]
  exact ne_top_of_le_ne_top (MatrixLinearNs110.log_ne_zero_of_matrix_lem p.1.P hfin) hle

end ArtinGaloisNs2246
end AnalyticZeroFree.Field
