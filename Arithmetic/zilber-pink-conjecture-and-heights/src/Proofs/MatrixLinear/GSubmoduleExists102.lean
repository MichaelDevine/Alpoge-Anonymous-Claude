import Proofs.MatrixLinear.OptimalSubvarietiesSubmoduleCardAbs
import Proofs.AbelianHeights.NMatrixAbsExists
import Proofs.MatrixLinear.ComplexAnalyticNs108LinIndepSubmodule
import Proofs.MatrixLinear.GMatrixLinearLe
import Proofs.MatrixLinear.GMatrix628
import Proofs.MatrixLinear.GConvexMeasure422
import Proofs.MatrixLinear.GSubmoduleAbsSubmodule
import Proofs.MatrixLinear.GCoreArithmeticLe
set_option autoImplicit false
noncomputable section

section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem submodule_exists_lem_102 (l1 : coefficientNorm) (matrix_linear_eq_lem_11546 : SubmoduleCardAbsStruct) (g : ℕ) (R₀ : ℕ) (hB₀ : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hg₀ : g ≤ R₀) : ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 7 R₀ ∧
    ∀ (𝔥 : Lie g) τ (N : ℕ) (ε : AbelianHeightsNs14 g ℚ), MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 τ →
    MatrixLinearNs1724 𝔥.toSubmodule N → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → (∀ A ∈ 𝔥, A * ε = ε * A) →
    (∀ φ : AbelianHeightsNs14 g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) → ∃ (q : ℕ) (e : AbelianHeightsNs14 g ℤ), 0 < q ∧ q ≤ (N + 2) ^ c ∧
      AbelianHeightsNs314 ((N + 2) ^ c : ℕ) e ∧ combinatoricsGraphDef_32 e = (q : ℚ) • ε := by
  obtain ⟨c₁, h_step_hyp_43520, matrix_linear_eq_lem_11546⟩ := matrix_linear_eq_lem_11546 (artinGaloisDef_1040 g × artinGaloisDef_1040 g) _ (hB₀.E 1) (ArtinGaloisNs298.R.card_le_lem_1100 hB₀ hg₀)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_step_hyp_43520
  have h_eq_hyp_5542 := ArtinGaloisNs298.R.card_abs_eq_zero_lem_2 hB₀ hg₀
  set n := Fintype.card (artinGaloisDef_1040 g)
  obtain ⟨c₂, h_step_hyp_57744, h2⟩ := ArtinGaloisNs298.R.matrix_linear_le_lem_2216 (n + n * n + 4) (2 * (2 * c₁ + 2))
  refine ⟨c₂ * c₁, (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 6) hB₀ ?_) (by norm_num); rw [h_step_hyp_57744]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)),
    fun 𝔥 τ N ε ad sp e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 => ?_⟩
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
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem MatrixLinearNs718.matrix_linear_exists_lem_1108 (F : MatrixLinearNs718) (matrix_linear_eq_lem_3648 : IsSubmoduleAbsIffPred2) (g r : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hB₀ : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀)
    (hc₀ : c⁻¹ ≤ CoreArithmeticNs1418.E 1 R₀) : ∃ e : ℕ, e ≤ CoreArithmeticNs1418.E 11 R₀ ∧ ∀ (a : Bool → ArtinGaloisNs1088 (g + r)) (N : ℕ), (∀ j, IsSubmoduleMatrixAbsLePred c (a j)) →
    MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) N → ∃ 𝔮, MatrixLinearNs466 𝔮 ((N + 2) ^ e) ∧ OptimalSubvarieties.submoduleDef_14 (a true) ≤ 𝔮 ∧ 𝔮 ≤ combinatorics_graph_mem_lem_360 ⊥ (a true) ∧
      ∀ T : Bool → ArtinGaloisNs1088 (g + r), (∀ j, T j ∈ absDef_574 g r) → OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) (IsIdealAbsExistsPred T) → matrixLinearDef_1292 (T true) ∈ OptimalSubvarieties.core_arithmetic_le_lem (OptimalSubvarieties.submoduleDef_14 (a true)) := by
  obtain ⟨e, h_step_hyp_58560, matrix_linear_eq_lem_3648⟩ := matrix_linear_eq_lem_3648 (g + g) (r + r) c hc _ (hB₀.E 1) (ArtinGaloisNs298.R.card_abs_eq_zero_lem_10 hB₀ hg₀ hg₀) (ArtinGaloisNs298.R.card_abs_eq_zero_lem_10 hB₀ hr₀ hr₀) hc₀
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_step_hyp_58560
  refine ⟨e, h_step_hyp_58560, fun a N ha sz => ?_⟩
  obtain ⟨m, gb⟩ := F.core_arithmetic_eq_lem_19562 fun j => (ha j).1
  have ad := F.matrix_linear_mem_lem_1506 m submodule_mem_lem_300
  obtain ⟨h, _, h1, h2, -⟩ := matrix_linear_eq_lem_3648 _ _ N (((F.val_fld_146 g r g r).1 _ _).2.1 c (ha false) (ha true)) ad sz
  have mvpoly_poly_eq_lem_1986 : matrixLinearDef_1292 (IsIdealAbsExistsPred a) ∈ OptimalSubvarieties.core_arithmetic_le_lem (matrixDef_628 (OptimalSubvarieties.submoduleDef_14 (a true))) := mvpoly_poly_iff_lem_178.2 fun l => by
    rw [gb, matrix_linear_eq_lem_3138 _ (map_zero l)]
    exact ⟨matrix_linear_eq_lem_1220 _ _ _, matrix_linear_eq_lem_1220 _ _ _, by rw [matrix_linear_eq_lem_1220, if_pos rfl]; exact mvpoly_poly_iff_lem_178.1 (F.matrix_linear_eq_lem_13516 (ha true).1).2.2 l⟩
  have polynomial_rings_eq_lem_4406 : tensorLiouvilleDef_70 ⊥ (IsIdealAbsExistsPred a) ≤ matrixDef_628 (OptimalSubvarieties.submoduleDef_14 (a true)) := sup_le (F.matrix_linear_le_lem_1848 m mvpoly_poly_eq_lem_1986) (submodule_le_lem_46 _)
  let 𝔮 : Lie (g + r) := matrixLinearDef_438 (fun A => ∃ Y ∈ combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a) ⊓ matrixDef_628 ⊤, artin_galois_le_lem_2234 true true Y = A) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩; exact ⟨_, add_mem h k, rfl⟩)
    (by rintro c _ ⟨Y, h, rfl⟩; exact ⟨_, LieSubalgebra.smul_mem _ c h, rfl⟩) (by
      rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩
      exact ⟨_, matrix_linear_mem_of_submodule_lem_232 h k, by rw [matrix_linear_eq_lem_5876, matrix_linear_eq_lem_10842, matrix_linear_eq_lem_10842, h.2.1, k.2.1]; simp⟩)
  have witt_subspace_eq_lem_336 : ∀ Y ∈ combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a), artin_galois_le_lem_2234 true true Y ∈ 𝔮 := fun Y hY => by
    obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_iff_lem_1000.1 hY
    obtain ⟨d, y2⟩ := polynomial_rings_ne_zero_lem_164.1 y2
    refine ⟨mvpoly_poly_eq_lem_12 fun j => artin_galois_le_lem_2234 j j Y, ⟨matrix_linear_iff_lem_1000.2 ⟨fun b hb => ?_, polynomial_rings_ne_zero_lem_164.2 ⟨d, matrix_linear_eq_lem_6046 y2.artin_galois_le_lem_2234⟩⟩, matrix_linear_eq_lem_1220 _ _ _, matrix_linear_eq_lem_1220 _ _ _,
      trivial⟩, matrix_linear_eq_lem_1220 _ _ _⟩
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := polynomial_rings_eq_lem_4406 hb
    obtain ⟨linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, -⟩ := polynomial_rings_eq_lem_4406 (core_arithmetic_le_lem_1694 b hb)
    refine (congrArg (· ∈ tensorLiouvilleDef_70 ⊥ (IsIdealAbsExistsPred a)) (matrix_linear_eq_lem_8482 fun s t => ?_)).mpr (core_arithmetic_le_lem_1694 b hb)
    rw [matrix_linear_eq_lem_5876, matrix_linear_lt_lem_386, matrix_linear_lt_lem_326]
    cases s <;> cases t
    · rw [matrix_linear_eq_lem_5876, matrix_linear_eq_lem_10842, matrix_linear_eq_lem_10842, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]; simp
    · rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_320]; simp
    · rw [linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_844]; simp
    · rw [matrix_linear_eq_lem_5876, matrix_linear_eq_lem_10842, matrix_linear_eq_lem_10842, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]; simp
  refine ⟨𝔮, ⟨1, matrix_linear_eq_lem_12654, ?_⟩, F.matrix_linear_le_lem_1848 (ha true).1 (mvpoly_poly_iff_lem_178.2 fun l => ?_), ?_, fun T hT k => ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    have core_arithmetic_le_lem_1694 : Y ∈ Submodule.span ℚ (Set.range fun k => combinatoricsGraphDef_32 (h k)) := matrix_linear_mem_of_submodule_matrix_lem_12 (K := ℂ) (Submodule.span_le.2
      (by rintro _ ⟨k, rfl⟩; exact submodule_matrix_mem_lem_40 (Submodule.subset_span ⟨k, rfl⟩)) (h2.le (submodule_le_lem_112 hY.1)))
    refine (Submodule.mem_comap (f := matrixLinearDef_456 true true)).1 (Submodule.span_le.2 ?_ core_arithmetic_le_lem_1694)
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨witt_subspace_eq_lem_336 _ (matrix_linear_mem_of_submodule_matrix_lem_12 (K := ℂ) (U := (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)).toSubmodule)
      (h2.ge (Submodule.subset_span ⟨k, rfl⟩))), artin_galois_le_lem_2234 true true (h k), fun i j => by exact_mod_cast (h1 k _ _).1,
      (core_arithmetic_eq_lem_23376 _).symm⟩
  · have := witt_subspace_eq_lem_336 _ (mvpoly_poly_iff_lem_178.1 ad.2.2 l)
    rwa [gb, matrix_linear_eq_lem_3138 _ (map_zero l), matrix_linear_eq_lem_1220, if_pos rfl] at this
  · rintro _ ⟨Y, hY, rfl⟩
    have := matrix_linear_mem_lem_1598 (submodule_le_lem_38 polynomial_rings_eq_lem_4406 (F.matrix_linear_mem_lem_2450 m submodule_mem_lem_300 (submodule_le_lem_112 hY.1)))
    rw [gb, matrix_linear_eq_lem_5876, matrix_linear_lt_lem_386, matrix_linear_lt_lem_326] at this
    exact F.matrix_linear_mem_lem_1916 (ha true).1 submodule_mem_lem_300 (polynomial_rings_ne_zero_lem_164.2 ((polynomial_rings_ne_zero_lem_164.1 (matrix_linear_iff_lem_1000.1 hY.1).2).imp fun _ h => h.artin_galois_le_lem_2234 true))
      (submodule_le_lem_38 (le_sup_left.trans (F.artin_galois_le_lem_2424 (ha true).1 submodule_mem_lem_300)) this)
  · have := matrix_linear_mem_lem_1598 (F.matrix_linear_prop_of_mvpoly_poly_lem_2 m k mvpoly_poly_eq_lem_1986)
    rwa [(F.core_arithmetic_eq_lem_19562 hT).2, matrix_linear_eq_lem_1220, if_pos rfl] at this
end OptimalSubvarieties.MatrixLinearNs1842.G
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem MatrixLinearNs718.submodule_exists_lem_64 (F : MatrixLinearNs718) (val_fld_4138 : IsMatrixLinearIffPred74) (ms : IsAbsExistsPred32) (g r : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hB₀ : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀)
    (hc₀ : c⁻¹ ≤ CoreArithmeticNs1418.E 1 R₀) : ∃ e : ℕ, e ≤ CoreArithmeticNs1418.E 11 R₀ ∧ ∀ (𝔮 : Lie (g + r)) a N,
    IsSubmoduleMatrixAbsLePred c a → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 a → MatrixLinearNs466 𝔮 N → ∃ (q : ℕ) (v₀ : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)), 0 < q ∧
      q ≤ (N + 2) ^ e ∧ AbelianHeightsNs314 ((N + 2) ^ e : ℕ) v₀ ∧ MatrixLinearNs1724 𝔥.toSubmodule ((N + 2) ^ e) ∧ MatrixLinearNs1724 B ((N + 2) ^ e) ∧
      (∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B) ∧ (∀ A ∈ 𝔥, ∃ A' ∈ 𝔮, artin_galois_mem_lem_1100 A' = A) ∧ (∀ b ∈ B, ∃ S, linearRecurrenceDef 0 0 b S ∈ 𝔮) ∧
      ∀ T, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T → MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 (tau_2 T) ∧ polynomial_rings_eq_lem_2610 T - coreArithmeticDef_926 ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ submoduleMatrixSubmoduleDef ℝ B := by
  obtain ⟨e, h_step_hyp_58560, ms⟩ := ms g r c hc _ (hB₀.E 1) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hg₀) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hr₀) hc₀
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_step_hyp_58560
  refine ⟨e, h_step_hyp_58560, fun 𝔮 a N red ad sz => ?_⟩
  obtain ⟨q, v₀, s₀, 𝔩, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, s1, v1, -, val_lt_lem_128, abelianHeightsDef_260, complexAnalyticDef_38, h_ne_zero_hyp_1878, p1', -⟩ := ms 𝔮 a N red (F.matrix_linear_prop_lem_2132 ad) sz
  obtain ⟨p, d, PolynomialRingsNs498, MatrixLinearNs2180⟩ := F.matrixLinearDef_936 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((s1.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have tr := fun T (h : OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T) => (((F.val_fld_2816 g r _ (F.val_fld_2816 g r _ p).1).2.2.2 _ _ (matrix_linear_eq_of_det_lem_90 d val_lt_lem_128)).2.2 T h.1).2.1 h
  obtain ⟨det_eq_lem_342, le, eq, -⟩ := (val_fld_4138 g r a ad.1).2.2.1 𝔩 (tr a ad).2.1 abelianHeightsDef_260
  have mem : ∀ A ∈ tensorLiouvilleDef_20 𝔩, ∀ v ∈ submoduleAbsDef_2 𝔩, _ ∈ 𝔮 := fun A hA v core_arithmetic_eq_lem_15176 => PolynomialRingsNs498 A v 0 (det_eq_lem_342.1 A hA) ▸
    (val_lt_lem_128 _).1 (le ((((F.m1 g r).2.2.2 false _ _ _ det_eq_lem_342).1 _).2 ⟨0, fun _ => rfl, A, hA, v, core_arithmetic_eq_lem_15176, 0, zero_mem _, rfl⟩))
  refine ⟨q, v₀, _, _, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, val_abs_le_lem_4.2 (by exact_mod_cast v1), h_ne_zero_hyp_1878, p1', det_eq_lem_342.2.2.1,
    fun A hA => ⟨_, mem A hA 0 (zero_mem _), F.matrix_linear_eq_lem_12902 _ _ _ _⟩, fun b hb => ?_, fun T h => ?_⟩
  · have := mem 0 (zero_mem _) b hb
    rw [Matrix.zero_mul, sub_zero] at this
    exact ⟨_, this⟩
  · obtain ⟨t1, -, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := MatrixLinearNs2180 T h.1
    have := ((val_fld_4138 g r _ t1).2.1 _ _ _ det_eq_lem_342).1.1 ((congrArg (OptimalSubvarieties.ConvexMeasureNs1540 · _) (eq (complexAnalyticDef_38 ad))).mp (tr T h))
    rw [matrix_linear_le_lem_2088, matrix_linear_lt_lem_352] at this
    exact ⟨this.1, this.2.1⟩
theorem matrix_linear_ne_zero_lem_510 (F : MatrixLinearNs718) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3436 : MatrixLinearNs2856) (val_fld_4138 : IsMatrixLinearIffPred74) (ms : IsAbsExistsPred32) (matrix_linear_eq_lem_3648 : IsSubmoduleAbsIffPred2) (matrix_linear_eq_lem_11546 : SubmoduleCardAbsStruct) (g r : ℕ) {c₀ : ℝ}
    (hc : 0 < c₀) (R₀ : ℕ) (hB₀ : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (hc₀ : c₀⁻¹ ≤ CoreArithmeticNs1418.E 1 R₀) : ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 20 R₀ ∧
    ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint (g + r)) π 𝒯 (R : G) (N : ℕ), AbelianHeightsStruct12 ρ π 𝒯 →
    (complexAnalyticDef_30 ℚ (ρ true R) - 1) * (complexAnalyticDef_30 ℚ (ρ true R) - 1) = 0 → PolynomialRingsNs660 (complexAnalyticDef_30 ℚ (ρ true R) - 1) → artin_galois_mem_lem_1100 (complexAnalyticDef_30 ℚ (ρ true R) - 1) ≠ 0 →
    ∀ a ∈ 𝒯, (∀ j, IsSubmoduleMatrixAbsLePred c₀ (a j)) → MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) N → (∀ T ∈ 𝒯, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) (IsIdealAbsExistsPred T)) → ∀ s ∈ 𝒯,
    (∀ γ, complexAnalyticDef_30 ℚ (ρ true (γ * R * γ⁻¹)) - 1 ∈ combinatorics_graph_mem_lem_360 (submoduleAbsDef_24 r) (s true)) → ∃ N' ≤ (N + 2) ^ c, CutOutInWeight N' (s true) := by
  obtain ⟨c₁, h_step_hyp_43520, matrix_linear_iff_of_submodule_lem_24⟩ := F.matrix_linear_exists_lem_1108 matrix_linear_eq_lem_3648 g r hc R₀ hB₀ hg₀ hr₀ hc₀
  obtain ⟨c₂, h_step_hyp_10628, convexMeasureDef_422⟩ := F.submodule_exists_lem_64 val_fld_4138 ms g r hc R₀ hB₀ hg₀ hr₀ hc₀
  obtain ⟨c₃, h_step_hyp_15840, h_step_hyp_46008⟩ := submodule_exists_lem_102 F.l1 matrix_linear_eq_lem_11546 g R₀ hB₀ hg₀
  have h_eq_hyp_5542 := ArtinGaloisNs298.R.card_abs_eq_zero_lem_2 hB₀ hg₀
  obtain ⟨c₄, h_step_hyp_10054, polynomial_rings_exists_of_coeff_lem_6⟩ := ArtinGaloisNs298.R.matrix_linear_le_lem_2216 (Fintype.card (artinGaloisDef_1040 g) + 1) (((c₁ + 2) * c₂ + 2) * (c₃ + 1) * 4)
  refine ⟨c₄, (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 11) hB₀ ?_) (by norm_num); rw [h_step_hyp_10054]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)),
    fun G _ ρ π 𝒯 R N D r1 r2 matrix_linear_le_lem_238 a ha red sz ad s hs nu => ?_⟩
  have m := D.mem
  obtain ⟨𝔮, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := matrix_linear_iff_of_submodule_lem_24 a N red sz
  have artin_galois_le_lem_2152 : ∀ T ∈ 𝒯, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 (T true) := fun T h =>
    ⟨m T h _, fun A hA => (matrix_linear_iff_lem_1000.1 (matrix_linear_mem_lem_616 hA)).2, submodule_le_lem_38 matrix_linear_ne_zero_lem_38 (polynomialRingsDef_754 T (m T h) (ad T h))⟩
  obtain ⟨q, v₀, 𝔥, B, q0, witt_subspace_eq_lem_336, bv, s1, s2, hb, h1, h2, h3⟩ := convexMeasureDef_422 𝔮 _ _ (red true) (artin_galois_le_lem_2152 a ha) matrix_linear_mem_lem_1776
  have matrix_linear_eq_lem_6810 : ∀ γ δ, complexAnalyticDef_136 ℚ (ρ true γ) (complexAnalyticDef_30 ℚ (ρ true δ) - 1) = complexAnalyticDef_30 ℚ (ρ true (γ * δ * γ⁻¹)) - 1 := fun γ δ => by
    rw [matrix_linear_eq_zero_lem_644, map_mul, map_mul, map_inv]
  have suppCoeffSumDef_2 : ∀ δ, artin_galois_mem_lem_1100 (complexAnalyticDef_30 ℚ (ρ true δ) - 1) = complexAnalyticDef_30 ℚ (π true δ) - 1 := fun δ => by
    rw [matrix_linear_eq_lem_5698, inj_eq_lem_324, complexAnalyticDef_30, complexAnalyticDef_30, (D.prop_fld_1120 true δ).2]; rfl
  have core_arithmetic_ne_zero_lem_632 : ∀ γ, MatrixLinearSpanNs2 0 (complexAnalyticDef_30 ℚ (ρ true (γ * R * γ⁻¹)) - 1) := fun γ => matrix_linear_eq_lem_6810 γ R ▸ MatrixLinearSpanNs2.MatrixLinearNs2008
    ⟨r2, by rw [sub_mul, matrix_linear_eq_lem_12212 (D.prop_fld_1120 true R).1]; simp⟩ (D.prop_fld_1120 true γ).1
  have core_arithmetic_le_lem_5742 : ∀ γ, (complexAnalyticDef_30 ℚ (π true (γ * R * γ⁻¹)) - 1) * (complexAnalyticDef_30 ℚ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← suppCoeffSumDef_2, ← matrix_linear_eq_lem_13980 (core_arithmetic_ne_zero_lem_632 γ) (core_arithmetic_ne_zero_lem_632 γ), ← matrix_linear_eq_lem_6810, ← core_arithmetic_eq_lem_13320, r1, matrix_linear_eq_zero_lem_1720]; rfl
  have h_step_hyp_4182 : ∀ γ, (complexAnalyticDef_30 ℝ (π true (γ * R * γ⁻¹)) - 1) * (complexAnalyticDef_30 ℝ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← submodule_exists_lem_56, ← matrix_eq_lem_2582, core_arithmetic_le_lem_5742, matrix_eq_zero_lem_274]
  have xs : ∀ γ, PolynomialRingsNs660 (complexAnalyticDef_30 ℚ (π true (γ * R * γ⁻¹)) - 1) := fun γ => by
    obtain ⟨_, _, h, -⟩ := F.matrix_linear_exists_lem_154 (core_arithmetic_ne_zero_lem_632 γ)
    rwa [suppCoeffSumDef_2] at h
  obtain ⟨𝒰, u1, core_arithmetic_eq_lem_20322⟩ := submodule_mem_lem_156 D.pure R core_arithmetic_le_lem_5742 xs
  have matrix_linear_ne_zero_lem_760 : ∀ T ∈ 𝒯, artinGaloisDef_132 (tau_2 (T true)) ∈ matrixLinearDef_666 (MatrixLinearNs2372.submoduleDef_14 (tau_2 (a true))) := fun T h =>
    matrix_linear_mem_lem_2760 (submodule_le_lem_38 (le_sup_left.trans (F.matrix_linear_le_lem_1150 core_arithmetic_le_lem_2090 (m a ha _) submodule_mem_lem_300)) (polynomialRingsDef_754 T (m T h) (ad T h))) (F.matrix_linear_eq_lem_10328 (m T h _))
  have ja : ∀ δ, complexAnalyticDef_136 ℝ (π true δ) (artinGaloisDef_132 (tau_2 (a true))) ∈ matrixLinearDef_666 (MatrixLinearNs2372.submoduleDef_14 (tau_2 (a true))) := fun δ => by
    have := matrix_linear_ne_zero_lem_760 _ (D.artin_galois_exists_of_submodule_lem δ a ha)
    rwa [F.matrix_eq_lem_1976 (m a ha _) (D.prop_fld_1120 true δ).1 (D.prop_fld_1120 true δ).2, (matrix_linear_eq_lem_13876 F.sqrtNormIntegralDef _ (τ := tau_2 _) (m a ha _).2).2] at this
  have sum_le_lem_288 : MatrixLinearNs2372.ArtinGaloisNs1668 𝒰 (tau_2 (a true)) := core_arithmetic_eq_lem_20322 _ ⟨a, ha, rfl⟩
  have deriv_norm_integral_le_lem : MatrixLinearNs2372.ArtinGaloisNs1668 𝒰 (tau_2 (s true)) := core_arithmetic_eq_lem_20322 _ ⟨s, hs, rfl⟩
  obtain ⟨ε, 𝔨, E, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, hk, sk, det_deriv_eq_lem_6, abelianHeightsDef_260⟩ := matrix_linear_exists_of_submodule_lem_12 F.l1 core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 val_fld_3436 u1 (by rintro _ ⟨γ, rfl⟩; exact core_arithmetic_le_lem_5742 γ) sum_le_lem_288 deriv_norm_integral_le_lem
    (by rintro _ ⟨γ, rfl⟩
        refine norm_integral_eq_of_measurable_lem core_arithmetic_le_lem_2090 sum_le_lem_288.1 (schemes_curves_exists_lem_146 ?_)
        rw [submodule_exists_lem_56, (det_eq_lem_278 (h_step_hyp_4182 γ) _).1, ← map_inv]; exact sub_mem (ja _) (ja _))
    (by rintro _ ⟨γ, rfl⟩; have := F.matrix_linear_mem_lem_2282 core_arithmetic_le_lem_2090 (m s hs _) submodule_abs_mem_lem_10 (nu γ); rwa [suppCoeffSumDef_2] at this) (matrix_linear_ne_zero_lem_760 s hs) (h3 _ (artin_galois_le_lem_2152 a ha)).1
    fun A hA => by obtain ⟨A', x, rfl⟩ := h1 A hA; exact F.matrix_linear_mem_lem_2282 core_arithmetic_le_lem_2090 (m a ha _) submodule_mem_lem_300 (matrix_linear_mem_lem_616 x)
  obtain ⟨q₁, e, p0, p1, be, he⟩ := h_step_hyp_46008 𝔥 _ _ ε (h3 _ (artin_galois_le_lem_2152 a ha)).1 (submodule_le_of_matrix_lem_4 s1 (matrix_linear_le_lem_1514 N c₁ c₂)) E.idem E.adj matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  have K1 := matrix_linear_le_lem_1514 N ((c₁ + 2) * c₂) (c₃ + 1)
  have K2 := (Nat.pow_le_pow_right (n := (N + 2) ^ ((c₁ + 2) * c₂) + 2) (by omega) (Nat.le_succ c₃)).trans K1
  have PolynomialRingsNs1298 := (matrix_linear_le_lem_1514 N c₁ c₂).trans ((Nat.le_add_right _ 2).trans ((Nat.le_self_pow (Nat.succ_ne_zero c₃) _).trans K1))
  have MatrixLinearNs2844 := polynomial_rings_exists_of_coeff_lem_6 N
  rw [pow_mul] at MatrixLinearNs2844
  have K0 : 0 < (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) := by positivity
  generalize (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) = K at K1 K2 PolynomialRingsNs1298 MatrixLinearNs2844 K0
  refine ⟨_, le_trans ?_ MatrixLinearNs2844, polynomial_rings_eq_lem_3250 q0 p0 K0 (artin_galois_le_lem_50 be (Nat.cast_le.2 K2)) (artin_galois_le_lem_50 bv (Nat.cast_le.2 PolynomialRingsNs1298)) he
    (submodule_le_of_matrix_lem_4 s1 PolynomialRingsNs1298) (submodule_le_of_matrix_lem_4 s2 PolynomialRingsNs1298) E.idem E.adj matrix_linear_eq_lem_9940 hb hk sk (fun b h => ?_) det_deriv_eq_lem_6 (h3 _ (artin_galois_le_lem_2152 s hs)).2 abelianHeightsDef_260 ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (p1.trans K2) (witt_subspace_eq_lem_336.trans PolynomialRingsNs1298))).trans_eq (by ring)
  · obtain ⟨b₁, core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_exists_lem_22 F.l1 sum_le_lem_288 (fun x hx => hb x (linear_recurrence_eq_lem_486 hx))
      (fun w hw => matrix_linear_mem_of_submodule_matrix_lem_18 (U := 𝔥.toSubmodule) hb _ (h3 _ (artin_galois_le_lem_2152 a ha)).1.2.2 _ (submodule_matrix_mem_lem_40 hw)) b h
    have h_val_hyp_172 := E.kill _ (coreArithmeticDef_926 ℝ (b - b₁)) fun x hx => by rw [← matrix_eq_lem_2582, y2 x hx, matrix_eq_zero_lem_274]
    have IsWittSubspaceLtPred50 : coreArithmeticDef_926 ℝ ε * coreArithmeticDef_926 ℝ b₁ - coreArithmeticDef_926 ℝ b₁ = 0 := submodule_mem_of_matrix_lem_6 (matrixLinearDef_444 (coreArithmeticDef_926 ℝ ε) - LinearMap.id) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change coreArithmeticDef_926 ℝ ε * coreArithmeticDef_926 ℝ (x * w) - coreArithmeticDef_926 ℝ (x * w) = 0
      rw [matrix_eq_lem_2582, ← Matrix.mul_assoc, E.unit (coreArithmeticDef_926 ℝ x) (submodule_mem_lem_302 hx), sub_self]) b₁ core_arithmetic_le_lem_1694
    rw [matrix_eq_lem_770, Matrix.mul_sub, sub_eq_zero.1 IsWittSubspaceLtPred50, ← matrix_eq_lem_2582, sub_eq_zero] at h_val_hyp_172
    rw [matrix_linear_eq_of_matrix_lem_498 h_val_hyp_172]
    have z0 : linearRecurrenceDef 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) 0 = 0 := by simpa using (F.matrix_linear_eq_lem_3628 (-1) 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) 0 0 0).symm
    let f : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ := ⟨⟨fun v => linearRecurrenceDef 0 0 v 0, fun v v' => by
      simpa using (F.matrix_linear_eq_lem_3628 1 0 0 v v' 0 0).symm⟩, fun t v => by simpa [z0] using (F.matrix_linear_eq_lem_3628 t 0 0 0 v 0 0).symm⟩
    refine (Submodule.span_le (p := (tensorLiouvilleDef_70 (submoduleAbsDef_24 r) (s true)).toSubmodule.comap f)).2 ?_ core_arithmetic_le_lem_1694
    rintro _ ⟨x, hx, w, hw, rfl⟩
    refine (Submodule.span_le (p := (tensorLiouvilleDef_70 (submoduleAbsDef_24 r) (s true)).toSubmodule.comap (f ∘ₗ submodule_iff_lem_122 w))).2 ?_ (u1.le hx)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨S, t1⟩ := h2 w hw
    obtain ⟨S', t2⟩ := F.matrix_linear_exists_lem_844 (m a ha _) (matrix_linear_mem_lem_616 t1)
    have core_arithmetic_le_lem_4224 := matrix_linear_exists_lem_1036 F D submodule_abs_mem_lem_10 hs a ha
    have matrix_linear_le_lem_2088 := neg_mem (matrix_linear_iff_lem_1230.1 (sup_le ((F.matrix_linear_iff_lem_1104 core_arithmetic_le_lem_4224.1 core_arithmetic_le_lem_4224.2.1).1 core_arithmetic_le_lem_4224) (submodule_le_lem_46 _) t2) _ fun δ => by
      rw [matrix_linear_eq_lem_6810 δ (γ * R * γ⁻¹), show δ * (γ * R * γ⁻¹) * δ⁻¹ = δ * γ * R * (δ * γ)⁻¹ by group]; exact nu _) 1
    obtain ⟨v, S'', -, -, matrix_linear_lt_lem_352⟩ := F.matrix_linear_exists_lem_154 (core_arithmetic_ne_zero_lem_632 γ)
    rw [map_one, core_arithmetic_eq_lem_23376, neg_sub, matrix_linear_lt_lem_352, suppCoeffSumDef_2, F.matrix_linear_eq_lem_6970 _ _ _ _ _ _ (xs γ) tendsto_sum_mem_lem_12] at matrix_linear_le_lem_2088
    simp only [mul_zero, zero_mul, sub_zero, Matrix.zero_mul, zero_smul, add_zero, neg_zero] at matrix_linear_le_lem_2088
    obtain ⟨_, matrix_linear_eq_lem_12402⟩ := F.matrix_linear_exists_lem_844 (m s hs _) matrix_linear_le_lem_2088
    exact F.matrix_linear_mem_lem_1604 (m s hs _) matrix_linear_eq_lem_12402
  · obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_eq_lem_13876 F.sqrtNormIntegralDef (π true (1 * R * 1⁻¹)) deriv_norm_integral_le_lem.1
    have h_val_hyp_172 : complexAnalyticDef_30 ℝ (π true (1 * R * 1⁻¹)) - 1 ∈ matrixLinearDef_666 𝒰 := submodule_exists_lem_56 (K := ℝ) _ ▸ submodule_mem_lem_302 (u1.ge (Submodule.subset_span ⟨1, rfl⟩))
    have IsWittSubspaceLtPred50 := neg_mem (matrix_linear_mem_lem_1346 deriv_norm_integral_le_lem.2.2 _ h_val_hyp_172)
    rw [neg_sub] at IsWittSubspaceLtPred50
    refine ⟨_, ⟨core_arithmetic_le_lem_1694, submodule_iff_lem_134 linear_recurrence_eq_lem_500 (schemes_curves_exists_lem_146 ?_)⟩, fun h => matrix_linear_le_lem_238 ?_⟩
    · rw [y2, (det_eq_lem_278 (h_step_hyp_4182 1) _).2]
      exact add_mem (nsmul_mem IsWittSubspaceLtPred50 2) (matrix_linear_mem_lem_32 (fun _ a _ b => matrix_linear_mem_of_submodule_lem_232 a b) _ h_val_hyp_172 _ IsWittSubspaceLtPred50)
    · rw [h, complexAnalyticDef_136] at y2
      have h_eventually_hyp_96 := (matrix_linear_eq_zero_lem_416 F.l1 deriv_norm_integral_le_lem.1 (z := complexAnalyticDef_30 ℝ (π true (1 * R * 1⁻¹)) - 1) (by
        have i := core_arithmetic_eq_lem_11396 (R := ℝ) (π true (1 * R * 1⁻¹))
        generalize complexAnalyticDef_30 ℝ (π true (1 * R * 1⁻¹))⁻¹ = t' at y2 i
        generalize complexAnalyticDef_30 ℝ (π true (1 * R * 1⁻¹)) = t at y2 i
        linear_combination (norm := noncomm_ring) -(y2 * t) - t * artinGaloisDef_132 (tau_2 (s true)) * i)).2 (by
          rw [eq_neg_of_add_eq_zero_left (submodule_abs_mem_lem_8 core_arithmetic_le_lem_2090 deriv_norm_integral_le_lem.2.1 h_val_hyp_172), neg_mul, mul_assoc (J (Fin g) ℝ), h_step_hyp_4182]; simp)
      rw [← submodule_exists_lem_56, ← matrix_eq_zero_lem_274] at h_eventually_hyp_96
      rw [suppCoeffSumDef_2]; simpa using matrix_linear_eq_of_matrix_lem_498 h_eventually_hyp_96
theorem matrix_linear_exists_lem_502 (F : MatrixLinearNs718) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3436 : MatrixLinearNs2856) (red : N.IsAbelianHeightsExistsPred208) (val_fld_4138 : IsMatrixLinearIffPred74) (ms : IsAbsExistsPred32) (matrix_linear_eq_lem_3648 : IsSubmoduleAbsIffPred2) (matrix_linear_eq_lem_11546 : SubmoduleCardAbsStruct) : IsArtinGaloisExistsPred42 :=
  fun g r R₀ hB₀ hg₀ hr₀ => by
  obtain ⟨c₀, hc, hc₀, red⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀⁻¹ ≤ CoreArithmeticNs1418.E 1 R₀ ∧ ∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 c₀ (arithmeticAction γ.1 τ) :=
    ⟨1 / N.zmodZmodDef g, by unfold N.zmodZmodDef; positivity, by
      rw [one_div, inv_inv]; exact Nat.cast_le.2 (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hB₀ ?_) (by norm_num); unfold N.zmodZmodDef; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)),
      fun τ h => ((red g).1 τ h).imp fun _ => (red g).2 _⟩
  obtain ⟨c, h_le_hyp_3574, e0⟩ := matrix_linear_ne_zero_lem_510 F core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 val_fld_3436 val_fld_4138 ms matrix_linear_eq_lem_3648 matrix_linear_eq_lem_11546 g r hc R₀ hB₀ hg₀ hr₀ hc₀
  refine ⟨c, h_le_hyp_3574, fun G _ ρ π 𝒯 R N D r1 r2 matrix_linear_le_lem_238 a ha sz ad s hs nu => ?_⟩
  choose α hα hr using fun j => (F.abelian_heights_eq_lem_2914 g r).2.2.2.2.2.2 c₀ red (a j) (D.mem a ha j)
  obtain ⟨π', D'⟩ := F.ideal_exists_lem_30 D hα
  obtain ⟨δ, d1, -, -, core_arithmetic_le_lem_3474⟩ := F.matrixDef_316 hα
  have c := F.matrix_linear_eq_lem_13846 (𝔲 := ⊥) (F.core_arithmetic_eq_lem_19562 (D.mem a ha)).1 d1
  rw [core_arithmetic_le_lem_3474 a (D.mem a ha)] at c
  have e : ∀ x : IsMultiplicativeSpectrumPoint (g + r), combinatoricsGraphDef_32 (x.1 - 1) = complexAnalyticDef_30 ℚ x - 1 := fun x => by
    have := map_sub (Int.castRingHom ℚ).mapMatrix x.1 1
    rw [map_one] at this; exact this
  have core_arithmetic_ne_zero_lem_632 : MatrixLinearSpanNs2 0 (complexAnalyticDef_30 ℚ (ρ true R) - 1) := ⟨by
    have h := congrArg (Int.castRingHom ℚ).mapMatrix r2
    rw [map_add, map_mul, map_mul, map_zero, show (Int.castRingHom ℚ).mapMatrix (J _ ℤ) = J _ ℚ by
      ext (i | i) (j | j) <;> simp [J, one_apply]] at h
    rw [← e]; exact h, by rw [sub_mul, matrix_linear_eq_lem_12212 (D.prop_fld_1120 true R).1]; simp⟩
  obtain ⟨N', n1, polynomial_rings_not_lem_24⟩ := e0 G _ π' _ R N D' (by
      rw [core_arithmetic_le_lem_3408, ← matrix_linear_eq_zero_lem_644, ← core_arithmetic_eq_lem_13320, ← e, ← ComplexAnalyticNs108.G.matrix_eq_lem_772, r1, show combinatoricsGraphDef_32 0 = 0 from Matrix.map_zero _ Int.cast_zero,
        matrix_linear_eq_zero_lem_1720]) (by rw [core_arithmetic_le_lem_3408, ← matrix_linear_eq_zero_lem_644]; exact core_arithmetic_eq_lem_24092 _ _ core_arithmetic_ne_zero_lem_632.1) (fun h => matrix_linear_le_lem_238 (by
      obtain ⟨α₀, e0⟩ := F.matrix_linear_eq_lem_8954 (hα true)
      rw [core_arithmetic_le_lem_3408, ← matrix_linear_eq_zero_lem_644, matrix_linear_eq_lem_2514 core_arithmetic_ne_zero_lem_632 (hα true) e0] at h
      have := congrArg (complexAnalyticDef_136 ℚ α₀⁻¹) h
      rw [core_arithmetic_eq_lem_5390, matrix_linear_eq_zero_lem_1720, ← e] at this
      rw [← sub_eq_zero, ← inj_eq_lem_324 (r := r)]
      ext i j
      exact Int.cast_eq_zero.1 (congrFun (congrFun this i) j))) _ ⟨a, ha, rfl⟩ hr ((F.mvpoly_poly_eq_lem_4 d1 c).1 _ sz)
    (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (OptimalSubvarieties.ConvexMeasureNs1540 _) (core_arithmetic_le_lem_3474 P (D.mem P hP))).mp (((F.mvpoly_poly_eq_lem_4 d1 c).2 _).2 (ad P hP)))
    _ ⟨s, hs, rfl⟩ fun γ => by
      rw [core_arithmetic_le_lem_3408, ← matrix_linear_eq_zero_lem_644]
      refine (matrix_linear_iff_lem_1280 (F.matrix_linear_eq_lem_13846 (D.mem s hs true) (hα true)) _).1 (F.matrix_linear_mem_lem_2378 (D.mem s hs true) submodule_abs_mem_lem_10
        (polynomial_rings_ne_zero_lem_164.2 ⟨0, ?_⟩) (e _ ▸ nu γ))
      rw [map_mul, map_mul, map_inv, ← matrix_linear_eq_zero_lem_644]; exact core_arithmetic_ne_zero_lem_632.MatrixLinearNs2008 (D.prop_fld_1120 true γ).1
  exact ⟨α true, N', hα true, by exact_mod_cast n1, polynomial_rings_not_lem_24⟩
end OptimalSubvarieties.MatrixLinearNs1842.G
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem matrix_linear_eq_lem_3392 (F : MatrixLinearNs718) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_4138 : IsMatrixLinearIffPred74) : IsArtinGaloisExistsPred54 := fun g r R₀ hB₀ hg₀ _ => by
  have h_eq_hyp_5542 := ArtinGaloisNs298.R.card_abs_eq_zero_lem_2 hB₀ hg₀
  obtain ⟨c, h_step_hyp_29458, hc⟩ := ArtinGaloisNs298.R.matrix_linear_le_lem_2216 ((Fintype.card (artinGaloisDef_1040 g) + 2) ^ 10) (2 * 10)
  refine ⟨c, (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hB₀ ?_) (by norm_num); rw [h_step_hyp_29458]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)),
    fun X 𝔲 u T h ⟨γ, N, hγ, hN, e, 𝔨, B, v₀, MatrixLinearNs996, e1, e2, _, bv, sk, s1, s2, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, det_deriv_eq_lem_6, core_arithmetic_eq_lem_15176, abelianHeightsDef_260, complexAnalyticDef_38⟩ => ?_⟩
  have m := (F.matrix_linear_mem_lem_830 h hγ).1
  have ii := F.matrix_linear_eq_lem_3418 h hγ
  generalize arithmeticAction γ.1 T = T₁ at linear_recurrence_eq_lem_500 det_deriv_eq_lem_6 core_arithmetic_eq_lem_15176 abelianHeightsDef_260 complexAnalyticDef_38 m ii
  have det_eq_lem_342 : CoreArithmeticNs1322 𝔨 B (IsSubmoduleAbsSubmoduleExistsPred10 B) := ⟨sk, fun S hS => submodule_abs_mem_lem_10 S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (linear_recurrence_eq_lem_486 a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, PolynomialRingsNs498, MatrixLinearNs2180⟩ := F.matrixLinearDef_936 ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := MatrixLinearNs2180 T₁ m
  obtain ⟨𝔫, c1⟩ := matrix_linear_exists_of_det_lem_2 d (OptimalSubvarieties.mk false 𝔨 B (IsSubmoduleAbsSubmoduleExistsPred10 B))
  obtain ⟨h_step_hyp_35684, c2⟩ := matrix_linear_exists_lem_996 γ⁻¹ 𝔫
  have WittSubspaceWeightNs10 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  have un : ∀ {κ : Type} (b : Matrix (artinGaloisDef_1040 g) κ ℚ), combinatoricsGraphDef_32 e * b = N • b → ((N : ℝ)⁻¹ • coreArithmeticDef_926 ℝ (combinatoricsGraphDef_32 e)) * coreArithmeticDef_926 ℝ b - coreArithmeticDef_926 ℝ b = 0 :=
    fun b k => by
      rw [Matrix.smul_mul, ← matrix_eq_lem_2582, k, ← Nat.cast_smul_eq_nsmul ℚ, matrix_eq_lem_1316, Rat.cast_natCast, smul_smul,
        inv_mul_cancel₀ WittSubspaceWeightNs10, one_smul, sub_self]
  have core_arithmetic_eq_lem_20322 : ∀ b ∈ submoduleMatrixSubmoduleDef ℝ B, ((N : ℝ)⁻¹ • coreArithmeticDef_926 ℝ (combinatoricsGraphDef_32 e)) * b = b := fun b hb =>
    sub_eq_zero.1 (matrix_linear_mem_of_submodule_matrix_lem_44 (matrixLinearDef_444 _ - LinearMap.id) ⊥ (fun b hb => un b (linear_recurrence_eq_lem_500 b hb).1) b hb)
  have i0 := F.matrix_linear_prop_of_submodule_lem_68 core_arithmetic_le_lem_2090 val_fld_4138 t1 u det_eq_lem_342 (ε := (N : ℝ)⁻¹ • coreArithmeticDef_926 ℝ (combinatoricsGraphDef_32 e)) (by
      have := congrArg (fun M => coreArithmeticDef_926 ℝ (combinatoricsGraphDef_32 M)) e2
      simp only [ComplexAnalyticNs108.G.matrix_eq_lem_772, matrix_eq_lem_2582, show combinatoricsGraphDef_32 (J (Fin g) ℤ) = J (Fin g) ℚ by
        ext (i | i) (j | j) <;> simp [combinatoricsGraphDef_32, J, one_apply], abs_lt_lem_436] at this
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this)
    (fun Y hY => sub_eq_zero.1 (matrix_linear_mem_of_submodule_lem_44 (matrixLinearDef_444 _ - LinearMap.id) ⊥ (fun b hb => un b (linear_recurrence_eq_lem_486 b hb).1) Y hY)) core_arithmetic_eq_lem_20322
    (fun b hb => by
      rw [(F.val_fld_2816 g r _ p).2.2.1 _ _ t1, t2, PolynomialRingsNs498 _ _ _ tendsto_sum_mem_lem_12]
      have := add_mem (linear_recurrence_eq_lem_500 b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : OptimalSubvarieties.subsetEqualIndicator g _ ≤ tensorLiouvilleDef_70 (submoduleAbsDef_24 r) T₁)
        (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
          ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
      rw [F.matrix_linear_eq_lem_3628] at this
      generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
      simpa [show matrixLinearDef_962 b₀ 0 = 0 by simp [matrixLinearDef_962]] using this)
    (by rw [matrix_linear_le_lem_2088, smul_mul_assoc]; exact Submodule.smul_mem _ _ det_deriv_eq_lem_6) (by
      have k := Submodule.smul_mem _ (N : ℝ)⁻¹ core_arithmetic_eq_lem_15176
      have k' := sub_eq_zero.1 (un (combinatoricsGraphDef_32 e) (by
        rw [← ComplexAnalyticNs108.G.matrix_eq_lem_772, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e))
      rw [← core_arithmetic_eq_lem_20322 _ k, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, show toR (combinatoricsGraphDef_32 e) = coreArithmeticDef_926 ℝ (combinatoricsGraphDef_32 e) from rfl, k',
        smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_sub] at k
      rw [matrix_linear_lt_lem_352]
      convert k using 3
      ext; simp [submoduleMatrixMatrixDef_2]) (matrix_linear_le_lem_2088 ▸ abelianHeightsDef_260) (matrix_linear_le_lem_2088 ▸ complexAnalyticDef_38)
  have core_arithmetic_le_lem_4728 := F.matrix_linear_prop_lem_2406 (F.polynomialRingsDef_1072 (matrix_linear_eq_lem_3084 hγ)) c2 (F.matrix_linear_prop_lem_2406 p c1 i0)
  rw [t2, ← F.matrix_linear_eq_lem_6006, ii] at core_arithmetic_le_lem_4728
  have sp := F.submodule_abs_mem_lem_56 det_eq_lem_342 (P := (Fintype.card (artinGaloisDef_1040 g) + 2) * (N + 2) ^ 2) MatrixLinearNs996 (by nlinarith [Nat.zero_le (Fintype.card (artinGaloisDef_1040 g) * (N + 2) ^ 2)])
    ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (by nlinarith [Nat.zero_le (Fintype.card (artinGaloisDef_1040 g) * (N + 2) ^ 2)])
    (MatrixLinearNs1146.up (a := N ^ 2) ⟨v₀, val_abs_le_lem_4.1 (by exact_mod_cast bv), rfl⟩
      (by nlinarith [Nat.zero_le (Fintype.card (artinGaloisDef_1040 g) * (N + 2) ^ 2)])) s1 s2 c1
  refine ⟨h_step_hyp_35684, core_arithmetic_le_lem_4728.1, core_arithmetic_le_lem_4728.2.1, core_arithmetic_le_lem_4728.2.2, (F.mvpoly_poly_eq_lem_4 (matrix_linear_eq_lem_3084 hγ) c2).1 _ (combinatorics_graph_le_lem_2542 ⟨1, matrix_linear_eq_lem_12654, sp.trans (Submodule.span_mono
    fun A ⟨a, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ => ⟨a, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38.trans (core_arithmetic_eq_lem_23376 A).symm⟩)⟩ (Nat.le_floor ?_))⟩
  rw [mul_pow, ← pow_mul]
  refine (Nat.cast_le.2 (hc N)).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) c
end OptimalSubvarieties.MatrixLinearNs1842.G
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem matrix_linear_le_lem_534 (artin_galois_le_of_submodule_sum_lem : ComplexAnalyticNs108.IsMatrixLinearExistsPred168) (gp : PrimeCardAbsStruct) (G R₀ : ℕ) (hB₀ : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hg₀ : G ≤ R₀) : ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 5 R₀ ∧
    ∀ (Γ : Type) [Group Γ] (σ σ' : Γ →* IsMultiplicativeSpectrumPoint G) (α α' : IsMultiplicativeSpectrumPoint G) (A : Set Γ)
    (y : PlacedSiteTensor G ℤ) (K : ℕ) (B : ℝ), Submonoid.closure A = ⊤ → (∀ γ, TensorLiouvilleNs68 4 (σ γ).1 1) → (∀ γ, TensorLiouvilleNs68 4 (σ' γ).1 1) → 2 ≤ B →
    AbelianHeightsNs314 B (complexAnalyticDef_70 α * y * complexAnalyticDef_70 α'⁻¹) → ComplexAnalyticNs108.PolynomialRingsNs1658 (complexAnalyticDef_72 α σ) A B → ComplexAnalyticNs108.PolynomialRingsNs1658 (complexAnalyticDef_72 α' σ') A B → ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧
      (CoreArithmeticNs1070 : ℝ) ≤ B ^ (K + 2) ^ c ∧ FewOptimal K c CoreArithmeticNs1070 fun γ => complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹ := by
  obtain ⟨c₃, h_step_hyp_15840, artin_galois_le_of_submodule_sum_lem⟩ := artin_galois_le_of_submodule_sum_lem G R₀ hB₀ hg₀
  obtain ⟨c₄, h_step_hyp_52720, gp⟩ := gp ((artinGaloisDef_1040 G × artinGaloisDef_1040 G) × (artinGaloisDef_1040 G × artinGaloisDef_1040 G)) _ (hB₀.E 1) (ArtinGaloisNs298.R.card_le_lem_420 hB₀ hg₀)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_step_hyp_52720
  refine ⟨c₃ + 1 + c₄, (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 4) hB₀ ?_) (by norm_num); repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)),
    fun Γ _ σ σ' α α' A y K B gen f f' hB hy s s' => ?_⟩
  obtain ⟨b, -⟩ := artin_galois_le_of_submodule_sum_lem Γ _ _ A _ _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  let e : PlacedSiteTensor G ℤ →+ ((artinGaloisDef_1040 G × artinGaloisDef_1040 G) × (artinGaloisDef_1040 G × artinGaloisDef_1040 G) → ℤ) := AddMonoidHom.mk' (fun y q => y q.1 q.2) fun _ _ => rfl
  let e' : ((artinGaloisDef_1040 G × artinGaloisDef_1040 G) × (artinGaloisDef_1040 G × artinGaloisDef_1040 G) → ℤ) →+ PlacedSiteTensor G ℤ :=
    AddMonoidHom.mk' (fun y => of fun a b => y (a, b)) fun _ _ => rfl
  have z : ∀ γ, complexAnalyticDef_70 (complexAnalyticDef_72 α σ γ) * (complexAnalyticDef_70 α * y * complexAnalyticDef_70 α'⁻¹) * complexAnalyticDef_70 (complexAnalyticDef_72 α' σ' γ)⁻¹ =
      complexAnalyticDef_70 α * (complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹) * complexAnalyticDef_70 α'⁻¹ := fun γ => by
    rw [core_arithmetic_le_lem_3408, core_arithmetic_le_lem_3408, _root_.conj_inv, core_arithmetic_eq_lem_994, core_arithmetic_eq_lem_994, core_arithmetic_eq_lem_994, core_arithmetic_eq_lem_994]
    linear_combination (norm := noncomm_ring) complexAnalyticDef_70 α * complexAnalyticDef_70 (σ γ) * core_arithmetic_eq_lem_3142 α * y * complexAnalyticDef_70 α'⁻¹ * complexAnalyticDef_70 α' * complexAnalyticDef_70 (σ' γ)⁻¹ * complexAnalyticDef_70 α'⁻¹
      + complexAnalyticDef_70 α * complexAnalyticDef_70 (σ γ) * y * core_arithmetic_eq_lem_3142 α' * complexAnalyticDef_70 (σ' γ)⁻¹ * complexAnalyticDef_70 α'⁻¹
  obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := gp Γ (fun γ => e (complexAnalyticDef_70 (complexAnalyticDef_72 α σ γ) * (complexAnalyticDef_70 α * y * complexAnalyticDef_70 α'⁻¹) * complexAnalyticDef_70 (complexAnalyticDef_72 α' σ' γ)⁻¹)) A K
    (B ^ (c₃ + 1)) gen (fun γ => by
      obtain ⟨M, h⟩ := core_arithmetic_eq_lem_8784 (complexAnalyticDef_72 α σ) (complexAnalyticDef_72 α' σ') (fun γ => matrix_linear_eq_lem_3148 α (f γ)) (fun γ => matrix_linear_eq_lem_3148 α' (f' γ))
        (complexAnalyticDef_70 α * y * complexAnalyticDef_70 α'⁻¹) γ
      exact ⟨e.comp (M.comp e'), fun δ => congrArg e (h δ)⟩) (hB.trans (matrix_linear_exists_lem_1464 hB _)) fun k γ hw i =>
      ((b k γ hw).1 i.1 i.2).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  have core_arithmetic_le_lem_2850 : ∀ x, complexAnalyticDef_70 α⁻¹ * (complexAnalyticDef_70 α * x * complexAnalyticDef_70 α'⁻¹) * complexAnalyticDef_70 α' = x := fun x => by
    linear_combination (norm := noncomm_ring) core_arithmetic_eq_lem_3142 α * x * complexAnalyticDef_70 α'⁻¹ * complexAnalyticDef_70 α' + x * core_arithmetic_eq_lem_3142 α'
  refine ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24.trans ?_, fun l hl hd φ ⟨γ, h⟩ => ?_⟩
  · rw [← pow_mul, pow_add (K + 2)]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  · simp only [z] at convexMeasureDef_106
    have := convexMeasureDef_106 l hl hd (φ.comp (((AddMonoidHom.mulRight (complexAnalyticDef_70 α')).comp (AddMonoidHom.mulLeft (complexAnalyticDef_70 α⁻¹))).comp e'))
    obtain ⟨j, k⟩ := this.resolve_left fun k => h ((congrArg φ (core_arithmetic_le_lem_2850 _)).symm.trans (k γ))
    refine ⟨j, core_arithmetic_prop_lem_3116 (fun γ ⟨γ', s, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ => ⟨γ', s, fun i => ?_, linear_recurrence_eq_lem_500.trans (congrArg φ (core_arithmetic_le_lem_2850 _)).symm.dvd⟩) (by omega) k⟩
    have := matrix_eq_lem_998 (matrix_eq_lem_2762 (complexAnalyticDef_70 α) linear_recurrence_eq_lem_486) (complexAnalyticDef_70 α'⁻¹) i.1 i.2
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this
theorem matrix_linear_eq_lem_14110 (F : MatrixLinearNs718) (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (artin_galois_le_of_submodule_sum_lem : ComplexAnalyticNs108.IsMatrixLinearExistsPred168) (gp : PrimeCardAbsStruct) (e1 : IsSubmoduleExistsPred20) (e2 : IsArtinGaloisExistsPred42) (submoduleDef_184 : IsMvpolyPolyCardExistsPred16) : IsMvpolyPolyExpExistsPred2 :=
  fun g r M c₀ d _ R₀ hB₀ hg₀ hr₀ h_step_hyp_8892 hc₀ hd₀ => by
  obtain ⟨c₁, h_step_hyp_43520, submoduleDef_184⟩ := submoduleDef_184 g r c₀ d R₀ hB₀ hg₀ hr₀ hc₀ hd₀
  obtain ⟨c₂, h_step_hyp_10628, abs_sum_le_of_matrix_det_lem⟩ := matrix_linear_le_lem_534 artin_galois_le_of_submodule_sum_lem gp (g + r) _ (hB₀.E 1) (ArtinGaloisNs298.R.card_abs_eq_zero_lem_10 hB₀ hg₀ hr₀)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_step_hyp_10628
  obtain ⟨c₃, h_step_hyp_15840, e2⟩ := e2 g r R₀ hB₀ hg₀ hr₀
  obtain ⟨c₄, h_step_hyp_10054, pb⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_288 3 (c₁ + c₂ + 1)
  refine ⟨c₁ + c₂ + (c₁ + 2) * c₃ + c₄, (by refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 40) hB₀ ?_) (by norm_num); rw [h_step_hyp_10054, Nat.ceil_ofNat]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)),
    fun X hX => ?_⟩
  obtain ⟨B, h_step_hyp_22658, e1⟩ := e1 g r M (2 ^ X ^ c₁) (R₀ + 2 ^ X ^ c₁) (hB₀.mono (Nat.le_add_right _ _)) (le_add_right hg₀)
    (le_add_right hr₀) (le_add_right h_step_hyp_8892) (Nat.le_add_left _ _)
  refine ⟨B, ArtinGaloisNs298.R.shift (hB₀.E 42) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 _ _) (CoreArithmeticNs1418.up h_step_hyp_43520) le_rfl h_step_hyp_22658, fun e _ h S Γ ρ hd IsNormLePred22 => ?_⟩
  clear h_step_hyp_22658 h_step_hyp_43520 h_step_hyp_10628 h_step_hyp_15840 h_step_hyp_10054
  obtain ⟨s, y, n, β, convex_measure_exists_lem_240, T, π, A, α, suppCoeffSumDef_2, D, gen, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, a, ha, s1, s2, ad⟩ := submoduleDef_184 X e h S Γ ρ hX hd IsNormLePred22
  refine ⟨s, y, n, β, convex_measure_exists_lem_240, T, suppCoeffSumDef_2, fun K κ t => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hE : (2 : ℝ) ≤ 2 ^ X ^ c₁ := le_self_pow₀ (by norm_num) (by positivity)
  have val_fld_2138 : (2 : ℝ) ^ X ^ c₁ ≤ (2 ^ X ^ c₁) ^ 3 := matrix_linear_exists_lem_1464 hE 2
  have linear_recurrence_eq_lem_836 : ∀ j γ, TensorLiouvilleNs68 4 (ρ j γ).1 1 := fun j γ p q => by
    have := (IsNormLePred22.grp γ).2.1 (matrixLinearDef_166 j p) (matrixLinearDef_166 j q)
    rw [(IsNormLePred22.grp γ).1, ← matrix_linear_eq_lem_7226] at this
    change _ ∣ (artin_galois_le_lem_2234 j j (mvpoly_poly_eq_lem_12 fun j => (ρ j γ).1) - artin_galois_le_lem_2234 j j (mvpoly_poly_eq_lem_12 fun _ => 1) : AbelianHeightsNs14 (g + r) ℤ) p q at this
    rwa [matrix_linear_eq_lem_1220, matrix_linear_eq_lem_1220, if_pos rfl, if_pos rfl] at this
  have sh : ∀ j, ComplexAnalyticNs108.PolynomialRingsNs1658 (complexAnalyticDef_72 (α j) (ρ j)) A ((2 ^ X ^ c₁) ^ 3) := fun j γ k =>
    ⟨artin_galois_le_lem_50 ((mvpoly_poly_eq_lem_1986 j).2 γ (.inl k)).1 val_fld_2138, artin_galois_le_lem_50 (matrix_linear_eq_lem_13756 ((mvpoly_poly_eq_lem_1986 j).2 γ (.inl k)).1) val_fld_2138⟩
  have hW : (1 : ℝ) ≤ ((2 ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have core_arithmetic_lt_lem_330 : ((((2 : ℝ) ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂) ^ n ≤ Real.exp ((X + K) ^ (c₁ + c₂ + (c₁ + 2) * c₃ + c₄)) := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have := suppCoeffSumDef_2.card
    simp only [← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_nat_mul, mul_one]
    refine Real.exp_le_exp.2 (le_trans ?_ ((pb _ (by linarith)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c₄ _))))
    push_cast
    calc _ ≤ ((X : ℝ) + K) ^ c₁ * 3 * (X + K) ^ c₂ * (X + K) := by
          have h1 : (X : ℝ) ≤ X + K := by linarith
          have h2 : (K : ℝ) + 2 ≤ X + K := by linarith
          have h3 : (n : ℝ) ≤ X + K := by linarith
          gcongr
      _ = _ := by ring
  have hα := fun j => (mvpoly_poly_eq_lem_1986 j).1
  rcases t with t | t
  · obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := matrix_linear_prop_of_prime_lem_2 hW (fun i => CoreArithmeticNs3758 ρ (fun u => (β i u).1) (κ i) (T i) (.inl t : MatrixLinearSizeNs2 g r M)) _
      fun i ⟨st, b, l1, sqrtNormIntegralDef⟩ => abs_sum_le_of_matrix_det_lem Γ (ρ true) (ρ false) (α true) (α false) A (complexAnalyticDef_70 (κ i)) K _ gen (linear_recurrence_eq_lem_836 _) (linear_recurrence_eq_lem_836 _)
        (hE.trans val_fld_2138) (by
          have := polynomial_rings_eq_lem_4406 i _ b (abs_eq_lem_668 st.1) l1 sqrtNormIntegralDef
          rw [← core_arithmetic_eq_lem_994, ← core_arithmetic_eq_lem_994]
          exact artin_galois_le_lem_50 (matrix_iff_lem_122 this (matrix_eq_lem_958 (matrix_linear_eq_lem_13756 this))) (convexMeasureDef_696 hE).1) (sh _) (sh _)
    refine ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24.trans core_arithmetic_lt_lem_330, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    refine (convexMeasureDef_106 (fun L z => ∀ A, combinatoricsGraphDef_32 A ∈ combinatorics_graph_mem_lem_360 𝔲 (norm_abs_exists_lem_4 false p.2.1) → ∃ B, combinatoricsGraphDef_32 B ∈ combinatorics_graph_mem_lem_360 𝔲 (norm_abs_exists_lem_4 true p.2.1) ∧ TensorLiouvilleNs68 L (matrix_linear_exists_lem_20 z A) B)
      (fun i ⟨st, b, l1, sqrtNormIntegralDef⟩ => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i matrix_linear_le_of_matrix_lem_2 => core_arithmetic_prop_lem_3116
        (fun γ ⟨γ', ⟨s, _, s1, s2⟩, hh⟩ => ⟨γ', 1, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i matrix_linear_le_of_matrix_lem_2)⟩
    · by_contra ne
      have val_lt_lem_128 : ∀ γ, MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 (ρ true γ * κ i * (ρ false γ)⁻¹).1) (combinatorics_graph_mem_lem_360 𝔲 (norm_abs_exists_lem_4 false p.2.1)) (combinatorics_graph_mem_lem_360 𝔲 (norm_abs_exists_lem_4 true p.2.1)) :=
        fun γ => matrix_linear_prop_of_finrank_lem_8 (fun A hA => by_contra fun k => ne ((matrix_linear_exists_lem_1460 core_arithmetic_le_lem_1308 hA (by rwa [core_arithmetic_eq_lem_4806])).imp fun φ k =>
          ⟨⟨γ, by rw [← core_arithmetic_eq_lem_994, ← core_arithmetic_eq_lem_994]; exact k.1⟩, k.2⟩)) rk
      obtain ⟨π', D'⟩ := F.ideal_exists_lem_30 D hα
      obtain ⟨δ, d1, -, -, core_arithmetic_le_lem_3474⟩ := F.matrixDef_316 hα
      have hκ := abs_eq_lem_668 st.1
      have m := D.mem _ ⟨p, hp, rfl⟩
      have c := F.matrix_linear_eq_lem_13846 (𝔲 := ⊥) (F.core_arithmetic_eq_lem_19562 (D.mem a ha)).1 d1
      rw [core_arithmetic_le_lem_3474 a (D.mem a ha)] at c
      have cl : (fun j => cond j (arithmeticAction (κ i).1 b) b) ∈ closure (mvpoly_poly_ideal_eq_zero_lem_18 S) :=
        mem_closure_of_tendsto (f := fun x : ℝ => fun j => norm_abs_exists_lem_4 j (β i (x * I)).1) (b := atTop)
          (tendsto_pi_nhds.2 (by rintro (_ | _); exacts [l1.2, sqrtNormIntegralDef.2]))
          ((eventually_gt_atTop 0).mono fun x hx => ⟨_, (suppCoeffSumDef_2.matrix_linear_le_of_matrix_lem_2 i).2 _ (by simpa [MatrixLinearNs1428.MatrixLinearNs4] using hx), rfl⟩)
      have := e1 Γ _ π' _ 𝔲 (arithmeticAction (α false).1 b) (α true * κ i * (α false)⁻¹) (X ^ c₁) t D' u
        (matrix_linear_eq_lem_10010 (matrix_linear_eq_lem_10010 (hα _) hκ) (matrix_linear_eq_lem_3084 (hα _))) (by exact_mod_cast polynomial_rings_eq_lem_4406 i _ b hκ l1 sqrtNormIntegralDef) (F.matrix_linear_mem_lem_830 l1.1 (hα _)).1
        (by
          convert F.matrix_linear_mem_lem_76 hα D.mem (by rintro (_ | _); exacts [l1.1, sqrtNormIntegralDef.1]) cl using 1
          funext j; cases j
          · rfl
          · change arithmeticAction _ (arithmeticAction _ _) = arithmeticAction _ (arithmeticAction _ _)
            rw [← F.matrix_linear_eq_lem_5850 l1.1 (matrix_linear_eq_lem_10010 (matrix_linear_eq_lem_10010 (hα _) hκ) (matrix_linear_eq_lem_3084 (hα _))) (hα _), inv_mul_cancel_right,
              F.matrix_linear_eq_lem_5850 l1.1 (hα _) hκ]) _ ⟨a, ha, rfl⟩ ((F.mvpoly_poly_eq_lem_4 d1 c).1 _ s1) s2
        (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (OptimalSubvarieties.ConvexMeasureNs1540 _) (core_arithmetic_le_lem_3474 P (D.mem P hP))).mp (((F.mvpoly_poly_eq_lem_4 d1 c).2 _).2 (ad P hP))) _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        (fun γ => by
          refine core_arithmetic_eq_lem_9248 (matrix_eq_lem_942 (matrix_eq_lem_942 (F.matrix_linear_eq_lem_13846 (m true) (hα true)) (val_lt_lem_128 γ)) (matrix_eq_lem_866 (F.matrix_linear_eq_lem_13846 (m false) (hα false)))) ?_
          simp only [core_arithmetic_le_lem_3408]; group) α hα
        (by rw [show (α true)⁻¹ * (α true * κ i * (α false)⁻¹) * α false = κ i by group]; exact st.1)
      simp only [matrix_linear_eq_lem_120, F.matrix_linear_eq_lem_3418 (m _) (hα _)] at this
      obtain ⟨⟨𝔮, N, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩, matrix_linear_ne_zero_lem_334⟩ := this
      exact no ⟨⟨𝔮, N, witt_subspace_eq_lem_336.trans (by rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by linarith) (by omega)), core_arithmetic_exists_lem_182⟩, matrix_linear_ne_zero_lem_334⟩
    · rw [s1 rfl, one_smul] at s2
      simp only [one_smul, ← core_arithmetic_eq_lem_994]
      exact matrix_linear_eq_lem_5206 s2
    · have := matrix_eq_lem_998 k.2 ((ρ true γ' * κ i * (ρ false γ')⁻¹)⁻¹).1
      simp only [IsIntegralExistsPred] at this
      rw [sub_mul, mul_assoc B, core_arithmetic_eq_lem_19022, mul_one] at this
      simp only [← core_arithmetic_eq_lem_994, core_arithmetic_eq_lem_23946]
      exact this
  · obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := matrix_linear_prop_of_prime_lem_2 hW (fun i => CoreArithmeticNs3758 ρ (fun u => (β i u).1) (κ i) (T i) (.inr t : MatrixLinearSizeNs2 g r M)) _
      fun i _ => abs_sum_le_of_matrix_det_lem Γ (ρ true) (ρ true) (α true) (α true) A (complexAnalyticDef_68 ((ρ true (T i)).1 - 1)) K _ gen (linear_recurrence_eq_lem_836 _) (linear_recurrence_eq_lem_836 _)
        (hE.trans val_fld_2138) (by
          rw [core_arithmetic_eq_lem_7434, mul_sub, sub_mul, mul_one, core_arithmetic_eq_lem_19022]
          exact artin_galois_le_lem_50 (core_arithmetic_prop_lem_3442 (matrix_eq_lem_338 ((mvpoly_poly_eq_lem_1986 true).2 _ (.inr ⟨i, rfl⟩)).1 matrix_lt_lem_32)) (convexMeasureDef_696 hE).2) (sh _) (sh _)
    refine ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24.trans core_arithmetic_lt_lem_330, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    simp only [matrix_linear_eq_lem_9978] at convexMeasureDef_106
    refine (convexMeasureDef_106 (fun L z => ∀ A, combinatoricsGraphDef_32 A ∈ combinatorics_graph_mem_lem_360 (submoduleAbsDef_24 r) (norm_abs_exists_lem_4 true p.2.1) → ∃ B, combinatoricsGraphDef_32 B ∈ combinatorics_graph_mem_lem_360 (submoduleAbsDef_24 r) (norm_abs_exists_lem_4 true p.2.1) ∧
      TensorLiouvilleNs68 L (matrix_linear_exists_lem_20 z A) B) (fun i matrix_linear_le_of_matrix_lem_2 => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i matrix_linear_le_of_matrix_lem_2 => core_arithmetic_prop_lem_3116
        (fun γ ⟨γ', ⟨s, _, _, s2⟩, hh⟩ => ⟨γ', s, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i matrix_linear_le_of_matrix_lem_2)⟩
    · by_contra ne
      obtain ⟨γ, N, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := e2 Γ ρ π _ (T i) _ D (suppCoeffSumDef_2.threeSiteGhzOrWittVar i true).1 (suppCoeffSumDef_2.threeSiteGhzOrWittVar i true).2 matrix_linear_le_of_matrix_lem_2 a ha s1 ad _ ⟨p, hp, rfl⟩
        fun γ => matrix_linear_iff_lem_1230.2 fun A hA => by_contra fun k => ne ((matrix_linear_exists_lem_1460 core_arithmetic_le_lem_1308 (z := complexAnalyticDef_68 ((ρ true (γ * T i * γ⁻¹)).1 - 1)) hA (by
          rwa [show Matrix.map _ (Int.cast : ℤ → ℚ) = _ from core_arithmetic_eq_lem_6818 (Int.castRingHom ℚ) _, core_arithmetic_eq_lem_22550])).imp
            fun φ k => ⟨⟨γ, k.1⟩, k.2⟩)
      refine no ⟨γ, N, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith)
        (show (c₁ + 2) * c₃ ≤ _ by omega))), matrix_linear_ne_zero_lem_334⟩
      have h5 : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
      have core_arithmetic_eq_lem_23628 : (4 : ℝ) ≤ X ^ 2 := by nlinarith
      rw [pow_mul, pow_add, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · rw [← core_arithmetic_eq_lem_1564, ← core_arithmetic_eq_lem_17614]; exact matrix_linear_eq_lem_960 s2
    · rw [core_arithmetic_eq_lem_22550]; exact k.2
end OptimalSubvarieties.MatrixLinearNs1842.G
end
