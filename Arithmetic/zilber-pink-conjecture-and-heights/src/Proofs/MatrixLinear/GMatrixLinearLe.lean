import Proofs.MatrixLinear.GMatrixLinear444
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem matrix_linear_le_lem_2216 (C k : ℕ) : ∃ c : ℕ, ∀ N : ℕ, C * (N + 2) ^ k ≤ (N + 2) ^ c := ⟨C + k, fun N => by
  rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le⟩
theorem val_abs_le_lem_4 {m n : Type} {x : Matrix m n ℤ} {N : ℕ} : AbelianHeightsNs314 (N : ℝ) x ↔ ∀ i j, |x i j| ≤ N := by
  simp only [AbelianHeightsNs314, Int.norm_eq_abs]; norm_cast
theorem row {R : Type} [CommRing R] (A : AbelianHeightsNs14 g ℤ) (x : artinGaloisDef_1040 g × artinGaloisDef_1040 g → R) (p : artinGaloisDef_1040 g × artinGaloisDef_1040 g) :
    ∑ k, ((complexAnalyticDef_68 A p k : ℤ) : R) * x k = (A.map (Int.cast : ℤ → R) * ComplexAnalyticNs108.G.subsetEqualIndicator x - ComplexAnalyticNs108.G.subsetEqualIndicator x * A.map (Int.cast : ℤ → R)) p.1 p.2 := by
  rw [← core_arithmetic_eq_lem_22550, ← show (complexAnalyticDef_68 A).map (Int.cast : ℤ → R) = complexAnalyticDef_68 (A.map (Int.cast : ℤ → R)) from core_arithmetic_eq_lem_6818 (Int.castRingHom R) A]; rfl
theorem core_arithmetic_le_lem_1342 {R : Type} [CommRing R] (A : AbelianHeightsNs14 g ℤ) (x : artinGaloisDef_1040 g × artinGaloisDef_1040 g → R) :
    ∑ k : artinGaloisDef_1040 g × artinGaloisDef_1040 g, ((A k.2 k.1 : ℤ) : R) * x k = (A.map (Int.cast : ℤ → R) * ComplexAnalyticNs108.G.subsetEqualIndicator x).trace := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
theorem card_abs_le_lem_44 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) {ε φ : AbelianHeightsNs14 g ℝ} {b : ℝ} (e1 : ε * ε = ε)
    (e2 : εᵀ * J (Fin g) ℝ = J (Fin g) ℝ * ε) (c1 : ε * artinGaloisDef_132 τ = artinGaloisDef_132 τ * ε) (c2 : φ * artinGaloisDef_132 τ = artinGaloisDef_132 τ * φ) (hb : AbelianHeightsNs314 b φ) :
    2 * |(φ * ε).trace| ≤ Fintype.card (artinGaloisDef_1040 g) + Fintype.card (artinGaloisDef_1040 g) * (Fintype.card (artinGaloisDef_1040 g) * (b * b)) := by
  have t1 : ∀ y, (εᵀ * J (Fin g) ℝ * y * J (Fin g) ℝ).trace = -(y * ε).trace := fun y => by
    rw [e2, mul_assoc (J (Fin g) ℝ) ε y, matrix_linear_exists_lem_294, trace_mul_comm]
  have t2 : ∀ y, (yᵀ * J (Fin g) ℝ * ε * J (Fin g) ℝ).trace = -(y * ε).trace := fun y => by
    rw [mul_assoc yᵀ, ← e2, ← mul_assoc, mul_assoc, J_squared, ← transpose_mul, mul_neg, mul_one, trace_neg,
      trace_transpose, trace_mul_comm]
  have a := (matrix_linear_eq_zero_lem_416 l1 hτ (z := ε + φ) (by rw [add_mul, mul_add, c1, c2])).1
  have b' := (matrix_linear_eq_zero_lem_416 l1 hτ (z := ε - φ) (by rw [sub_mul, mul_sub, c1, c2])).1
  have c := (matrix_linear_eq_zero_lem_416 l1 hτ (z := ε - 1) (by rw [sub_mul, mul_sub, c1, one_mul, mul_one])).1
  simp only [transpose_add, transpose_sub, add_mul, mul_add, sub_mul, mul_sub, trace_add, trace_sub, t1, t2, e1] at a b' c
  simp only [transpose_one, one_mul, mul_one, J_squared, trace_neg, trace_one] at c
  have d := abs_le.1 (card_abs_le_of_matrix_lem_26 (norm_le_lem_362 (matrix_abs_eq_lem_54 (matrix_eq_lem_958 hb)) (matrix_abs_eq_lem_54 hb)))
  rw [← mul_assoc _ φ] at d
  cases abs_cases (φ * ε).trace <;> linarith [d.1]

theorem submodule_exists_lem_68 (l1 : coefficientNorm) (matrix_linear_eq_lem_11546 : SubmoduleAbsSumStruct) (g : ℕ) : ∃ c : ℕ, ∀ (𝔥 : Lie g) τ (N : ℕ) (ε : AbelianHeightsNs14 g ℚ), MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 τ →
    MatrixLinearNs1724 𝔥.toSubmodule N → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → (∀ A ∈ 𝔥, A * ε = ε * A) →
    (∀ φ : AbelianHeightsNs14 g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) → ∃ (q : ℕ) (e : AbelianHeightsNs14 g ℤ), 0 < q ∧ q ≤ (N + 2) ^ c ∧
      AbelianHeightsNs314 ((N + 2) ^ c : ℕ) e ∧ combinatoricsGraphDef_32 e = (q : ℚ) • ε := by
  obtain ⟨c₁, matrix_linear_eq_lem_11546⟩ := matrix_linear_eq_lem_11546 (artinGaloisDef_1040 g × artinGaloisDef_1040 g)
  set n := Fintype.card (artinGaloisDef_1040 g)
  obtain ⟨c₂, h2⟩ := matrix_linear_le_lem_2216 (n + n * n + 4) (2 * (2 * c₁ + 2))
  refine ⟨c₂ * c₁, fun 𝔥 τ N ε ad sp e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 => ?_⟩
  let ι := {A : AbelianHeightsNs14 g ℤ // AbelianHeightsNs314 N A ∧ combinatoricsGraphDef_32 A ∈ 𝔥} × (artinGaloisDef_1040 g × artinGaloisDef_1040 g)
  have cm : ∀ X : AbelianHeightsNs14 g ℚ, (∀ i : ι, (combinatoricsGraphDef_32 i.1.1 * X - X * combinatoricsGraphDef_32 i.1.1) i.2.1 i.2.2 = 0) → ∀ A ∈ 𝔥, A * X = X * A :=
    fun X h A hA => sub_eq_zero.1 ((Submodule.span_le (p := LinearMap.ker (LinearMap.mulRight ℚ X - LinearMap.mulLeft ℚ X))).2
      (by rintro _ ⟨a, B, b, rfl⟩; exact Matrix.ext fun i j => h (⟨B, val_abs_le_lem_4.2 b, a⟩, (i, j))) (sp hA))
  have linearRecurrenceDef_38 : ∀ X : AbelianHeightsNs14 g ℚ, (∀ A ∈ 𝔥, A * X = X * A) → coreArithmeticDef_926 ℝ X * artinGaloisDef_132 τ = artinGaloisDef_132 τ * coreArithmeticDef_926 ℝ X := fun X h =>
    sub_eq_zero.1 (matrix_linear_mem_lem_1346 (U := ⊥) (fun A hA => by
      change coreArithmeticDef_926 ℝ X * coreArithmeticDef_926 ℝ A - coreArithmeticDef_926 ℝ A * coreArithmeticDef_926 ℝ X = 0
      rw [← matrix_eq_lem_2582, ← matrix_eq_lem_2582, h A hA, sub_self]) _ ad.2.2)
  have mvpoly_poly_eq_lem_1986 : ∀ (i : ι) k, |complexAnalyticDef_68 i.1.1 i.2 k| ≤ (2 * N : ℕ) := fun i k =>
    val_abs_le_lem_4.1 (by push_cast; exact core_arithmetic_prop_lem_3442 i.1.2.1) _ _
  set P := (N + 2) ^ (2 * c₁ + 2) with hP
  have p1 : 2 * N + 2 ≤ (N + 2) ^ 2 := by nlinarith
  have p2 : (2 * N + 2) ^ c₁ ≤ P := by
    rw [hP, pow_add, pow_mul]
    exact (Nat.pow_le_pow_left p1 _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have core_arithmetic_ne_zero_lem_70 : 2 * N + 2 ≤ P := p1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have matrix_linear_le_lem_512 : n + n * (n * (P * P)) + P + 2 ≤ (N + 2) ^ c₂ := by
    have := h2 N
    rw [mul_comm 2, pow_mul, ← hP] at this
    have core_arithmetic_iff_lem_736 : P ≤ P * P := Nat.le_mul_self P
    nlinarith [Nat.mul_le_mul_left n (show 1 ≤ P * P by omega)]
  let ι' := {φ : AbelianHeightsNs14 g ℤ // AbelianHeightsNs314 P φ ∧ ∀ A ∈ 𝔥, A * combinatoricsGraphDef_32 φ = combinatoricsGraphDef_32 φ * A}
  have CoreArithmeticNs3744 : coreArithmeticDef_926 ℝ ε * coreArithmeticDef_926 ℝ ε = coreArithmeticDef_926 ℝ ε := by rw [← matrix_eq_lem_2582, e1]
  have ex : ∀ φ : ι', ∃ y : ℤ, (y : ℝ) = (φ.1.map (Int.cast : ℤ → ℝ) * coreArithmeticDef_926 ℝ ε).trace := fun φ =>
    MatrixLinearNs440.linear_recurrence_eq_of_matrix_lem_36 φ.1 (coreArithmeticDef_926 ℝ ε) (combinatoricsGraphDef_32 φ.1 * ε).trace (by
      rw [← core_arithmetic_eq_lem_9436]; change _ * (coreArithmeticDef_926 ℝ _ * _) = coreArithmeticDef_926 ℝ _ * _
      rw [← matrix_eq_lem_2582, ← matrix_eq_lem_2582, ← mul_assoc, ← matrix_linear_eq_lem_662 _ φ.2.2, mul_assoc, e1]) (by rw [← submodule_matrix_mem_lem_2, matrix_eq_lem_2582, ← core_arithmetic_eq_lem_9436]; rfl)
  choose y hy using ex
  obtain ⟨q, z, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := (matrix_linear_eq_lem_11546 (ι ⊕ ι') (n + n * (n * (P * P)) + P)
    (Sum.elim (fun i => complexAnalyticDef_68 i.1.1 i.2) fun φ k => φ.1 k.2 k.1) (Sum.elim 0 y) (by
      rintro (i | φ)
      · exact ⟨by simp; positivity, fun k => (mvpoly_poly_eq_lem_1986 i k).trans (by exact_mod_cast (by omega))⟩
      · refine ⟨?_, fun k => (val_abs_le_lem_4.1 φ.2.1 _ _).trans (by exact_mod_cast (by omega))⟩
        have := card_abs_le_lem_44 l1 ad.1 CoreArithmeticNs3744 (by rw [← abs_lt_lem_436, ← matrix_eq_lem_2582, ← e2, matrix_eq_lem_2582]; rfl) (linearRecurrenceDef_38 ε matrix_linear_eq_lem_9940)
          (core_arithmetic_eq_lem_9436 φ.1 ▸ linearRecurrenceDef_38 _ φ.2.2) (matrix_iff_lem_2.2 φ.2.1)
        rw [← hy] at this
        have k : 2 * |y φ| ≤ n + n * (n * (P * P)) := by exact_mod_cast this
        have := abs_nonneg (y φ)
        change |y φ| ≤ _
        push_cast; linarith [Int.natCast_nonneg P])).2 ⟨polynomialRingsDef_562 (coreArithmeticDef_926 ℝ ε), by
      rintro (i | φ)
      · refine (row i.1.1 _ i.2).trans ?_
        rw [← core_arithmetic_eq_lem_9436]; change (coreArithmeticDef_926 ℝ (combinatoricsGraphDef_32 i.1.1) * coreArithmeticDef_926 ℝ ε - coreArithmeticDef_926 ℝ ε * coreArithmeticDef_926 ℝ (combinatoricsGraphDef_32 i.1.1)) _ _ = _
        rw [← matrix_eq_lem_2582, ← matrix_eq_lem_2582, matrix_linear_eq_lem_9940 _ i.1.2.2]; simp
      · exact (core_arithmetic_le_lem_1342 φ.1 _).trans (hy φ).symm⟩
  have submoduleDef_248 : ∀ z : artinGaloisDef_1040 g × artinGaloisDef_1040 g → ℤ, (∀ i : ι, ∑ k, complexAnalyticDef_68 i.1.1 i.2 k * z k = 0) →
      ∀ A ∈ 𝔥, A * combinatoricsGraphDef_32 (ComplexAnalyticNs108.G.subsetEqualIndicator z) = combinatoricsGraphDef_32 (ComplexAnalyticNs108.G.subsetEqualIndicator z) * A := fun z h => cm _ fun i =>
    (row i.1.1 (fun k => (z k : ℚ)) i.2).symm.trans (by exact_mod_cast h i)
  have le : (n + n * (n * (P * P)) + P + 2) ^ c₁ ≤ (N + 2) ^ (c₂ * c₁) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left matrix_linear_le_lem_512 _
  refine ⟨q, ComplexAnalyticNs108.G.subsetEqualIndicator z, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182.trans le, val_abs_le_lem_4.2 fun i j => (matrix_linear_ne_zero_lem_334 (i, j)).trans (by exact_mod_cast le), sub_eq_zero.1 ?_⟩
  have d1 : ∀ A ∈ 𝔥, A * (combinatoricsGraphDef_32 (ComplexAnalyticNs108.G.subsetEqualIndicator z) - (q : ℚ) • ε) = (combinatoricsGraphDef_32 (ComplexAnalyticNs108.G.subsetEqualIndicator z) - (q : ℚ) • ε) * A := fun A hA => by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, matrix_linear_eq_lem_9940 A hA, submoduleDef_248 z (fun i => by simpa using core_arithmetic_exists_lem_1208 (.inl i)) A hA]
  have d2 : ∀ φ : ι', (combinatoricsGraphDef_32 φ.1 * (combinatoricsGraphDef_32 (ComplexAnalyticNs108.G.subsetEqualIndicator z) - (q : ℚ) • ε)).trace = 0 := fun φ => by
    have linear_recurrence_eq_lem_486 : (combinatoricsGraphDef_32 φ.1 * combinatoricsGraphDef_32 (ComplexAnalyticNs108.G.subsetEqualIndicator z)).trace = q * y φ :=
      (core_arithmetic_le_lem_1342 φ.1 fun k => (z k : ℚ)).symm.trans (by exact_mod_cast core_arithmetic_exists_lem_1208 (.inr φ))
    have linear_recurrence_eq_lem_500 : (combinatoricsGraphDef_32 φ.1 * ε).trace = y φ := Rat.cast_injective (α := ℝ) (by
      rw [← submodule_matrix_mem_lem_2, matrix_eq_lem_2582, Rat.cast_intCast, hy, ← core_arithmetic_eq_lem_9436]; rfl)
    rw [mul_sub, mul_smul_comm, trace_sub, trace_smul, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, smul_eq_mul, sub_self]
  generalize combinatoricsGraphDef_32 (ComplexAnalyticNs108.G.subsetEqualIndicator z) - (q : ℚ) • ε = δ at *
  let f : (artinGaloisDef_1040 g × artinGaloisDef_1040 g → ℚ) →ₗ[ℚ] ℚ := traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulRight ℚ δ ∘ₗ
    ⟨⟨ComplexAnalyticNs108.G.subsetEqualIndicator, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have d3 : (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ).trace = 0 := (Submodule.span_le (p := LinearMap.ker f)).2
    (by rintro _ ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, rfl⟩
        exact d2 ⟨ComplexAnalyticNs108.G.subsetEqualIndicator w, val_abs_le_lem_4.2 fun i j => (abelianHeightsDef_260 (i, j)).trans (by exact_mod_cast p2), submoduleDef_248 w complexAnalyticDef_38⟩)
    ((matrix_linear_eq_lem_11546 ι (2 * N) (fun i => complexAnalyticDef_68 i.1.1 i.2) 0 fun i => ⟨by simp, mvpoly_poly_eq_lem_1986 i⟩).1 (polynomialRingsDef_562 (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ)) fun i => by
      refine (row i.1.1 _ i.2).trans ?_
      have s := ad.2.1 _ i.1.2.2
      have k := congrArg transpose (d1 _ i.1.2.2)
      have matrix_eq_zero_lem_168 := J_squared (Fin g) ℚ
      rw [transpose_mul, transpose_mul] at k
      unfold PolynomialRingsNs660 at s
      change (combinatoricsGraphDef_32 i.1.1 * (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ) - J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * combinatoricsGraphDef_32 i.1.1) _ _ = 0
      generalize combinatoricsGraphDef_32 i.1.1 = A at *
      generalize J (Fin g) ℚ = j at *
      rw [show A * (j * δᵀ * j) - j * δᵀ * j * A = 0 by
        linear_combination (norm := noncomm_ring) j * k * j - j * δᵀ * s - j * s * j * δᵀ * j + matrix_eq_zero_lem_168 * A * j * δᵀ * j
          + j * Aᵀ * matrix_eq_zero_lem_168 * δᵀ * j]
      rfl)
  refine matrix_linear_eq_of_matrix_lem_498 (K := ℝ) (((matrix_linear_eq_zero_lem_416 l1 ad.1 (linearRecurrenceDef_38 δ d1)).2 ?_).trans matrix_eq_zero_lem_274.symm)
  have := submodule_matrix_mem_lem_2 (K := ℝ) (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ)
  rw [d3, matrix_eq_lem_2582, matrix_eq_lem_2582, matrix_eq_lem_2582, abs_lt_lem_436, Rat.cast_zero] at this
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc]; exact this

end OptimalSubvarieties.MatrixLinearNs1842.G
