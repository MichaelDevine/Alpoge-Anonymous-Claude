import Proofs.ArtinGalois.TMatrixLinearNs1132
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.ArtinGalois.ArtinGaloisNs872PolynomialRingsLe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.T
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854 MatrixLinearNs2372.MatrixLinearNs1854.T IntermediateField
open W (CombinatoricsGraphNs186 CoreArithmeticNs86)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g m N : ℕ} {τ τ' : ArtinGaloisNs1088 g} {V : Fin m → AbelianHeightsNs14 g ℤ}
theorem abs_le_lem_2204 (g : ℕ) {c : ℝ} (hc : 0 < c) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3500 c)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 3) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (C : ℕ) => ∀ (τ : ArtinGaloisNs1088 g) (A : AbelianHeightsNs14 g ℤ) (N : ℕ), CombinatoricsGraphNs10 c τ → combinatoricsGraphDef_32 A ∈ matrixDef_710 τ → matrixDef_582 A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  have io := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 (PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs872.matrixLinearDef_28 (le_refl (g + g)))
  obtain ⟨c', hc', witt_subspace_eq_lem_3180⟩ := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs872.witt_subspace_eq_lem_3180 g c hc
  obtain ⟨C, witt_subspace_le_lem_560⟩ := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs872.witt_subspace_le_lem_560 (artinGaloisDef_1040 g) c' hc'
  refine ⟨⌈C⌉₊, fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -⟩ := (matrix_linear_eq_lem_7998 g).1 τ r.1
  replace mvpolyPolyDef_950 : _ = _ := mvpolyPolyDef_950
  have IsCardProdExistsPred12 : matrixMatrixDef_80 (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have combinatoricsGraphDef_306 := J_squared (Fin g) ℝ
  have ad : ∀ A : AbelianHeightsNs14 g ℤ, matrixMatrixDef_80 (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (matrixMatrixDef_80 A)ᵀ * J _ ℝ) := fun A => by
    rw [← IsCardProdExistsPred12, show (matrixMatrixDef_80 A)ᵀ = matrixMatrixDef_80 Aᵀ from rfl, ← matrix_eq_lem_2440, ← matrix_eq_lem_2440]
    exact Matrix.map_neg _ (by simp) _
  have linear_recurrence_eq_lem_486 : ∀ A : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 A ∈ matrixDef_710 τ → combinatoricsGraphDef_32 (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ matrixDef_710 τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [core_arithmetic_eq_lem_9436, transpose_mul, transpose_mul] at this
    change _ = _
    rw [core_arithmetic_eq_lem_9436, ad]
    have h_eq_hyp_8928 : J (Fin g) ℝ * (artinGaloisDef_132 τ)ᵀ + artinGaloisDef_132 τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (artinGaloisDef_132 τ)ᵀ * combinatoricsGraphDef_306 + combinatoricsGraphDef_306 * artinGaloisDef_132 τ * J (Fin g) ℝ -
        J (Fin g) ℝ * mvpolyPolyDef_950 * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (matrixMatrixDef_80 A)ᵀ * mvpolyPolyDef_950 - h_eq_hyp_8928 * (matrixMatrixDef_80 A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have linear_recurrence_eq_lem_500 : ∀ A : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 A ∈ matrixDef_710 τ → (matrixMatrixDef_250 τ)⁻¹ * (matrixMatrixDef_80 A)ᵀ * matrixMatrixDef_250 τ = matrixMatrixDef_80 (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := linear_recurrence_eq_lem_486 A h
    rw [core_arithmetic_eq_lem_9436] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (matrixMatrixDef_80 (-_)) core_arithmetic_eq_lem_9840.det_pos.ne'.isUnit, matrixMatrixDef_250, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -combinatoricsGraphDef_306 * (matrixMatrixDef_80 A)ᵀ * J (Fin g) ℝ * artinGaloisDef_132 τ
  refine (witt_subspace_le_lem_560 _ _ (N + 1) {A | combinatoricsGraphDef_32 A ∈ matrixDef_710 τ ∧ matrixDef_582 A ≤ N} (witt_subspace_eq_lem_3180 τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨linear_recurrence_eq_lem_486 A a1, le_of_eq_of_le ?_ a2⟩, (linear_recurrence_eq_lem_500 A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, linear_recurrence_eq_lem_500 A hA.1, ← matrix_eq_lem_2440, ← core_arithmetic_eq_lem_9436, T.matrix_linear_mem_lem_1104, matrix_linear_eq_lem_4956, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [matrixDef_582, matrixDef_582, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
theorem submodule_exists_lem_66 (base : PureShimuraBounds.CoreArithmeticNs3752.IsConvexMeasureEqPred2) (g : ℕ) {c : ℝ} (hc : 0 < c) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3500 c)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 4) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (κ : ℕ) => ∀ (τ : ArtinGaloisNs1088 g) m (V : Fin m → AbelianHeightsNs14 g ℤ) (N : ℕ), CombinatoricsGraphNs10 c τ →
    (∀ k, combinatoricsGraphDef_32 (V k) ∈ matrixDef_710 τ ∧ matrixDef_582 (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    artinGaloisDef_132 τ ∈ Submodule.span ℝ (Set.range fun k => matrixMatrixDef_80 (V k)) → ∃ N', CoreArithmeticNs2664 τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, en⟩ := abs_le_lem_2204 g hc
  have io := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 (PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs872.matrixLinearDef_28 (le_refl (g + g)))
  obtain ⟨b, Z⟩ := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs872.matrix_linear_ne_zero_lem_38 (artinGaloisDef_1040 g)
  obtain ⟨κ, H⟩ := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs872.artin_galois_eq_lem_4184 (artin_galois_eq_lem_4184 matrix_linear_eq_lem_1458 (matrix_linear_eq_lem_11138 matrix_linear_eq_lem_7998 artin_galois_eq_lem_5302 matrix_linear_eq_lem_1458 tensor_liouville_eq_lem_446 core_arithmetic_eq_lem_17102 combinatorics_graph_eq_lem_1990 matrix_linear_eq_lem_1390) MatrixLinearNs790.Z.matrix_linear_mem_lem_1776) g c hc
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, fun τ m V N r h1 h2 h3 => ?_⟩
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (abs_mem_lem_390 g).2.1
  have ad : ConvexMeasureNs1540 (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (submodule_eq_lem_226 abs_mem_lem_390 _ _).ge ⟨a2, (s2 _).2 ((matrix_linear_eq_lem_7998 g).1 τ r.1).2.1⟩⟩
  have MatrixLinearNs996 : (0 : ℝ) ≤ N := N.cast_nonneg
  have core_arithmetic_le_lem_5742 : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans core_arithmetic_le_lem_5742
  have t2 : MatrixLinearNs790.ConvexMeasurePermNs (matrix_linear_le_lem_32 𝔰) ((N + 2) ^ b) := by
    convert (Z N MatrixLinearNs996).2.1 _ (abs_lt_lem_182 matrix_linear_eq_lem_7998 base (convexMeasureDef_34 matrix_linear_eq_lem_7998) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * combinatoricsGraphDef_32 _ + combinatoricsGraphDef_32 _ * A = 0
    rw [← zero_sub, matrix_linear_eq_lem_9496, T.abs_lt_lem_476, show combinatoricsGraphDef_32 (0 : AbelianHeightsNs14 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, PolynomialRingsNs660]
  obtain ⟨N', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (H _ τ ((matrix_linear_eq_lem_10910 g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((witt_subspace_eq_of_mvpoly_poly_lem C 1 core_arithmetic_le_lem_5742).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, mvpoly_poly_eq_lem_1986⟩,
    polynomial_rings_eq_lem_4406.trans (T.up core_arithmetic_le_lem_5742 (by positivity) (T.up core_arithmetic_le_lem_5742 (by positivity) le_rfl b) κ)⟩
end PureShimura.CoreArithmeticNs3740.T
