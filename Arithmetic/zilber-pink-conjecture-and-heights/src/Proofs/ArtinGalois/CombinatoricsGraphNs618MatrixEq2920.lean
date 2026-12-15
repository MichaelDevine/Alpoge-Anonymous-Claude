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

namespace ArtinGaloisNs2054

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

variable (h : ConvexMeasureReductionNs L) {κ : Type} [Fintype κ] [DecidableEq κ]

theorem log_prime_card_le_lem_14 (S S' : h.W.M.Sub κ) (hS : h.W.ConvexMeasureNs104 S) (hS' : h.W.ConvexMeasureNs104 S') (s : Finset (CoreArithmeticNs226 L)) :
    ∑ p ∈ s, h.galoisLogCardDef p * ((h.core_arithmetic_eq_lem_17920 p).matrixPrimeDef_8 S S').toReal ≤
      (∑' ℓ : Nat.Primes, Real.log ℓ * h.A.matrixPrimeDef_8 ℓ (h.e κ S) (h.e κ S')) / Fintype.card h.D := by
  classical
  have hd : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have hX : h.A.ConvexMeasureNs104 (MatrixLinearNs110.matrix_linear_prop_lem_1388 (h.e κ S) (h.e κ S')) := MatrixLinearNs110.convex_measure_eq_lem_7706 (h.finrank_prop_lem_20 S hS) (h.finrank_prop_lem_20 S' hS')
  have hfin : h.A.logPrimeSumDef_10 (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
      (MatrixLinearNs110.matrix_linear_prop_lem_1388 (h.e κ S) (h.e κ S')) ≠ ∞ := h.deg.summable _ _ hX
  have hA : ∀ ℓ : Nat.Primes, h.A.matrixMatrixPrimeDef ℓ (matrixDef_8 h.ω (toCoreArithmeticNs16 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)))
      (h.e (κ ⊕ κ) (S.convex_measure_eq_lem_4092 S')) =
        h.A.matrixMatrixPrimeDef ℓ (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1) (MatrixLinearNs110.matrix_linear_prop_lem_1388 (h.e κ S) (h.e κ S')) := by
    intro ℓ
    rw [matrix_linear_eq_lem_3066, matrix_eq_lem_1948]
    exact MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_4 ℓ (Equiv.sumProdDistrib κ κ h.D).symm (Equiv.refl _) _ _
  have hsup : ∀ ℓ : Nat.Primes, h.A.matrixPrimeDef_8 ℓ (h.e κ S) (h.e κ S') =
      (h.A.matrixMatrixPrimeDef ℓ (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
        (MatrixLinearNs110.matrix_linear_prop_lem_1388 (h.e κ S) (h.e κ S'))).toReal := by
    intro ℓ
    rw [MatrixLinearNs110.matrix_eq_lem_808, MatrixLinearNs110.matrix_ne_lem_22]
  have h_step_hyp_26934 : ∀ P : Nat.Primes, ∑ p ∈ s with p.1.P = P, ((h.core_arithmetic_eq_lem_17920 p).matrixPrimeDef_8 S S').toReal ≤
      h.A.matrixPrimeDef_8 P (h.e κ S) (h.e κ S') := by
    intro P
    have hle := h.matrix_sum_eq_lem_206 P (s.filter fun p => p.1.P = P) (fun p hp => (Finset.mem_filter.1 hp).2)
      (toCoreArithmeticNs16 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.convex_measure_eq_lem_4092 S')
    rw [hA] at hle
    have coeff_ne_zero_of_val_lem := MatrixLinearNs110.log_ne_zero_of_matrix_lem P hfin
    simp only [matrix_eq_of_ideal_prime_lem_2]
    rw [hsup, ← ENNReal.toReal_sum]
    · exact ENNReal.toReal_mono coeff_ne_zero_of_val_lem hle
    · intro p hp
      exact ne_top_of_le_ne_top (ne_top_of_le_ne_top coeff_ne_zero_of_val_lem hle)
        (Finset.single_le_sum (f := fun p => (h.core_arithmetic_eq_lem_17920 p).tau_2 (toCoreArithmeticNs16 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1))
          (S.convex_measure_eq_lem_4092 S')) (fun _ _ => zero_le) hp)
  have hnn : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * h.A.matrixPrimeDef_8 ℓ (h.e κ S) (h.e κ S') := fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have hsum : Summable fun ℓ : Nat.Primes => Real.log ℓ * h.A.matrixPrimeDef_8 ℓ (h.e κ S) (h.e κ S') := by
    simpa only [MatrixLinearNs110.matrix_eq_lem_808] using MatrixLinearNs110.log_prime_eq_of_matrix_lem hfin
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : CoreArithmeticNs226 L => p.1.P) (t := s.image fun p => p.1.P)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  calc _ = ∑ P ∈ s.image (fun p : CoreArithmeticNs226 L => p.1.P),
        Real.log P / Fintype.card h.D * ∑ p ∈ s with p.1.P = P, ((h.core_arithmetic_eq_lem_17920 p).matrixPrimeDef_8 S S').toReal := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Ext.galoisLogCardDef, show Real.log ((p.1.P : ℕ) : ℝ) = Real.log ((P : ℕ) : ℝ) by rw [(Finset.mem_filter.1 hp).2]]
    _ ≤ ∑ P ∈ s.image (fun p : CoreArithmeticNs226 L => p.1.P),
        Real.log P / Fintype.card h.D * h.A.matrixPrimeDef_8 P (h.e κ S) (h.e κ S') :=
        Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (h_step_hyp_26934 P)
          (div_nonneg (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)) hd)
    _ = (∑ P ∈ s.image (fun p : CoreArithmeticNs226 L => p.1.P), Real.log P * h.A.matrixPrimeDef_8 P (h.e κ S) (h.e κ S')) /
        Fintype.card h.D := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ _ := div_le_div_of_nonneg_right (hsum.sum_le_tsum _ fun ℓ _ => hnn ℓ) hd

end ArtinGaloisNs2054
end AnalyticZeroFree.Field
