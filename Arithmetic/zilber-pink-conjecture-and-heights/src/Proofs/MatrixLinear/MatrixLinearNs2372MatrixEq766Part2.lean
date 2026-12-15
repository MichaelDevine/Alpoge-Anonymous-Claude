import Proofs.MatrixLinear.MatrixLinearNs2372ProdExists4
import Proofs.MatrixLinear.MatrixLinearNs2372FinrankSubmoduleEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace PolynomialRingsNs244

theorem matrix_eq_lem_766 (A B : AbelianHeightsNs14 g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem matrix_linear_eq_zero_lem_812 (h5 : MatrixLinearNs992) {𝔩 : Lie g} {x : ArtinGaloisNs1088 g} (n : ArtinGaloisNs1668 𝔩 x) {C : AbelianHeightsNs14 g ℚ} (hC : C ∈ 𝔩)
    (h : ∀ Y ∈ 𝔩, (C * Y).trace = 0) : C = 0 := by
  have := (h5 g 𝔩 x n).2.1 (toR C) (Submodule.subset_span ⟨C, hC, rfl⟩) fun Z IsConvexMeasureExistsPred82 => by
    induction IsConvexMeasureExistsPred82 using Submodule.span_induction with
    | mem Z IsConvexMeasureExistsPred82 =>
      obtain ⟨Y, hY, rfl⟩ := IsConvexMeasureExistsPred82
      have e : (toR (C * Y)).trace = ((C * Y).trace : ℚ) := by simp [toR, Matrix.trace]
      have := h Y hY
      change (toR C * toR Y).trace = 0
      rw [← matrix_eq_lem_766, e, this, Rat.cast_zero]
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add, trace_add, a, b, add_zero]
    | smul _ _ _ a => rw [mul_smul_comm, trace_smul, a, smul_zero]
  ext i j
  exact Rat.cast_eq_zero.1 (congrFun (congrFun this i) j)

def IsSubmoduleAbsExistsPred66 (𝔩 : Lie g) : Set ((AbelianHeightsNs14 g ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ) × Submodule ℚ (AbelianHeightsNs14 g ℚ)) :=
  {p | p = (matrixLinearDef_1320 g, ⊥) ∨ ∃ Y : AbelianHeightsNs14 g ℤ, PolynomialRingsNs660 Y ∧ (combinatoricsGraphDef_32 Y ∈ 𝔩 ∧ p = (matrix_linear_le_of_matrix_lem_2 (combinatoricsGraphDef_32 Y), 𝔩.toSubmodule) ∨
    (∀ A ∈ 𝔩, combinatoricsGraphDef_32 Y * A = A * combinatoricsGraphDef_32 Y) ∧ p = (matrix_linear_le_of_matrix_lem_2 (combinatoricsGraphDef_32 Y), ⊥))}
def polynomial_rings_eq_lem_2 (𝔩 : Lie g) : Submodule ℚ (AbelianHeightsNs14 g ℚ) := ⨅ p ∈ IsSubmoduleAbsExistsPred66 𝔩, p.2.comap p.1
theorem submodule_iff_lem_34 {𝔩 : Lie g} {A : AbelianHeightsNs14 g ℚ} : A ∈ polynomial_rings_eq_lem_2 𝔩 ↔ ∀ p ∈ IsSubmoduleAbsExistsPred66 𝔩, p.1 A ∈ p.2 := by
  simp [polynomial_rings_eq_lem_2, Submodule.mem_iInf]
theorem matrix_linear_mem_of_submodule_lem_224 {U : Submodule ℚ (AbelianHeightsNs14 g ℚ)} {D : ℕ} (hD : 0 < D) {A : AbelianHeightsNs14 g ℚ} (h : (D : ℚ) • A ∈ U) : A ∈ U :=
  (U.smul_mem_iff (Nat.cast_ne_zero.2 hD.ne')).1 h

theorem matrix_linear_mem_lem_878 (h5 : MatrixLinearNs992) {𝔩 : Lie g} {x : ArtinGaloisNs1088 g} (n : ArtinGaloisNs1668 𝔩 x) {A B : AbelianHeightsNs14 g ℚ} (hA : A ∈ polynomial_rings_eq_lem_2 𝔩) (hB : B ∈ polynomial_rings_eq_lem_2 𝔩) :
    A * B - B * A ∈ 𝔩 := by
  have norm : ∀ C ∈ polynomial_rings_eq_lem_2 𝔩, ∀ Y ∈ 𝔩, C * Y - Y * C ∈ 𝔩 := fun C hC Y hY => by
    obtain ⟨D, hD, Y', e⟩ := core_arithmetic_le_lem_102 Y
    have m : combinatoricsGraphDef_32 Y' ∈ 𝔩 := e ▸ 𝔩.smul_mem _ hY
    have := submodule_iff_lem_34.1 hC _ (Or.inr ⟨Y', matrix_linear_iff_lem_1172.1 (n.2.1 _ m), Or.inl ⟨m, rfl⟩⟩)
    refine matrix_linear_mem_of_submodule_lem_224 (U := 𝔩.toSubmodule) hD ?_
    rwa [matrix_linear_eq_lem_7000, e, mul_smul_comm, smul_mul_assoc, ← smul_sub] at this
  obtain ⟨N, hN, den⟩ := (h5 g 𝔩 x n).2.2.1
  obtain ⟨D, hD, B', e⟩ := core_arithmetic_le_lem_102 B
  obtain ⟨C, hC, polynomial_rings_mem_of_separable_val_lem⟩ := den B'
  have coreArithmeticDef_2210 : (N : ℚ) • combinatoricsGraphDef_32 B' ∈ polynomial_rings_eq_lem_2 𝔩 := (polynomial_rings_eq_lem_2 𝔩).smul_mem _ (e ▸ (polynomial_rings_eq_lem_2 𝔩).smul_mem _ hB)
  have coreArithmeticDef_660 : combinatoricsGraphDef_32 ((N : ℤ) • B' - C) = (N : ℚ) • combinatoricsGraphDef_32 B' - combinatoricsGraphDef_32 C := by rw [matrix_linear_eq_lem_9496, matrix_eq_lem_1510, Int.cast_natCast]
  have artinGaloisDef_1286 : PolynomialRingsNs660 ((N : ℤ) • B' - C) := by
    rw [← matrix_linear_iff_lem_1172, coreArithmeticDef_660]
    have a : matrixLinearDef_1320 g ((N : ℚ) • combinatoricsGraphDef_32 B') = 0 := submodule_iff_lem_34.1 coreArithmeticDef_2210 _ (Or.inl rfl)
    have b : matrixLinearDef_1320 g (combinatoricsGraphDef_32 C) = 0 := n.2.1 _ hC
    have : matrixLinearDef_1320 g ((N : ℚ) • combinatoricsGraphDef_32 B' - combinatoricsGraphDef_32 C) = 0 := by rw [map_sub, a, b, sub_zero]
    exact this
  have mvpoly_poly_eq_lem_1628 : ∀ Y ∈ 𝔩, combinatoricsGraphDef_32 ((N : ℤ) • B' - C) * Y = Y * combinatoricsGraphDef_32 ((N : ℤ) • B' - C) := fun Y hY => by
    rw [coreArithmeticDef_660, ← sub_eq_zero]
    refine matrix_linear_eq_zero_lem_812 h5 n ?_ fun Y' hY' => ?_
    · have := 𝔩.sub_mem (norm _ coreArithmeticDef_2210 Y hY) (𝔩.lie_mem hC hY)
      convert this using 1
      rw [LieRing.of_associative_ring_bracket]; noncomm_ring
    · have := polynomial_rings_mem_of_separable_val_lem _ (𝔩.lie_mem hY hY')
      rw [LieRing.of_associative_ring_bracket] at this
      generalize (N : ℚ) • combinatoricsGraphDef_32 B' - combinatoricsGraphDef_32 C = P at *
      rw [mul_sub, trace_sub] at this
      rw [sub_mul, trace_sub, mul_assoc P, mul_assoc Y, trace_mul_comm Y, mul_assoc P]
      exact this
  have z : matrix_linear_le_of_matrix_lem_2 (combinatoricsGraphDef_32 ((N : ℤ) • B' - C)) A = 0 := submodule_iff_lem_34.1 hA _ (Or.inr ⟨_, artinGaloisDef_1286, Or.inr ⟨mvpoly_poly_eq_lem_1628, rfl⟩⟩)
  rw [matrix_linear_eq_lem_7000, coreArithmeticDef_660, e] at z
  refine matrix_linear_mem_of_submodule_lem_224 (U := 𝔩.toSubmodule) hD (matrix_linear_mem_of_submodule_lem_224 hN ?_)
  have : (N : ℚ) • (D : ℚ) • (A * B - B * A) = A * combinatoricsGraphDef_32 C - combinatoricsGraphDef_32 C * A := by
    rw [← sub_eq_zero, ← z]
    simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc]; abel
  rw [this]; exact norm A hA _ hC

theorem sum_eq_lem_30 {R ι : Type} [Ring R] [Fintype ι] (u v A Y : R) (δ δ' β β' : ι → R) (D : ℤ) (n : ι → ℤ)
    (matrixMatrixDef_198 : u * v = 1) (hδ : ∀ i, δ' i * δ i = 1) (val_iff_lem_340 : v * u = 1) (hβ : ∀ i, β i * β' i = 1)
    (e : ∀ i, u * δ i = β i * u)
    (h : D • (A * (v * Y * u) - v * Y * u * A) = ∑ i, n i • (δ i * (v * Y * u) * δ' i - v * Y * u)) :
    D • (u * A * v * Y - Y * (u * A * v)) = ∑ i, n i • (β i * Y * β' i - Y) := by
  have h_step_hyp_14628 : ∀ z, u * (v * z) = z := fun z => by rw [← mul_assoc, matrixMatrixDef_198, one_mul]
  have e1 : ∀ i, β i = u * δ i * v := fun i => by rw [e, mul_assoc, matrixMatrixDef_198, mul_one]
  have e2 : ∀ i, β' i = u * δ' i * v := fun i => by
    have : u * δ' i * v * β i = 1 := by
      rw [e1, mul_assoc (u * δ' i), ← mul_assoc v, ← mul_assoc v, val_iff_lem_340, one_mul, mul_assoc u, ← mul_assoc (δ' i),
        hδ, one_mul, matrixMatrixDef_198]
    rw [← mul_one (u * δ' i * v), ← hβ i, ← mul_assoc, this, one_mul]
  have := congrArg (fun z => u * z * v) h
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, matrixMatrixDef_198, h_step_hyp_14628,
    mul_one] at this
  simp only [e2, mul_assoc]
  simp only [e1, mul_assoc]
  exact this

theorem combinatoricsGraphDef_290 (h5 : MatrixLinearNs992) (h_step_hyp_48100 : PolynomialRingsNs1912) (c0 : CoreArithmeticNs100) (c2 : ArtinGaloisNs674) (matrix_linear_eq_lem_7444 : MatrixStruct26) (matrix_linear_eq_lem_12938 : MatrixLinearNs1582) : PolynomialRingsNs2338 := by
  intro g M 𝒯 ρ x' x u 𝔩 h_step_hyp_27536 B l mk ht gen hx' matrix_linear_mem_lem_2820 ht' mono
  obtain ⟨⟨u', mk', hu'⟩, convex_measure_eq_lem_4656⟩ := c0 g ρ x' x u mk
  have sumDef_346 : ∀ δ ∈ artin_galois_exists_of_submodule_lem g M, arithmeticAction δ.1 x' ∈ B → ∀ N, 0 < N → ∃ β : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 N (u N * δ.1) (β.1 * u N) ∧
      CoreArithmeticNs3204 (combinatoricsGraphDef_32 β.1) 𝔩 𝔩 ∧ ∀ z : AbelianHeightsNs14 g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → combinatoricsGraphDef_32 β.1 * z = z * combinatoricsGraphDef_32 β.1 := by
    intro δ hδ hB N hN
    have matrix_linear_le_lem_512 : 0 < 4 * N := by omega
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := matrix_linear_mem_lem_2820 _ matrix_linear_le_lem_512 _ hB
    obtain ⟨β, rfl, cβ⟩ := convex_measure_eq_lem_4656 δ q u₁ m₁
    have k : ∀ K, 0 < K → K ∣ 4 * N → TensorLiouvilleNs68 K (u K * δ.1) (β.1 * u K) := fun K a b =>
      polynomial_rings_dvd_lem_58 (matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_eq_lem_6244 (matrix_linear_prop_lem_2460 mk m₁ matrix_linear_le_lem_512 b c₁)) (polynomial_rings_eq_lem_5264 _ _)) (cβ K a)
    obtain ⟨a, b⟩ := c2 g 𝔩 x β ht (gen.2 β hq)
    refine ⟨β, k N hN (Dvd.intro_left 4 rfl), a, b ?_⟩
    have e1 := matrix_eq_lem_1104.1 (k 4 (by norm_num) (Dvd.intro N rfl))
    have e2 := matrix_eq_lem_1104.1 (hu' 4 (by norm_num)).2.1
    rw [map_mul, map_mul] at e1
    rw [map_mul, map_one] at e2
    have matrix_linear_eq_lem_9940 : matrix_linear_exists_lem_470 4 β.1 = matrix_linear_exists_lem_470 4 (u 4) * matrix_linear_exists_lem_470 4 δ.1 * matrix_linear_exists_lem_470 4 (u' 4) := by rw [e1, mul_assoc, e2, mul_one]
    refine (polynomial_rings_prop_lem_1970 l hδ).imp (fun h => ?_) fun h => ?_ <;> rw [matrix_eq_lem_1104] at h ⊢ <;> rw [matrix_linear_eq_lem_9940, h] <;> simp [e2]
  have linear_recurrence_eq_lem_486 : CombinatoricsGraphNs26 u h_step_hyp_27536.toSubmodule (polynomial_rings_eq_lem_2 𝔩) := by
    intro N hN A hA
    have coreArithmeticDef_2880 : PolynomialRingsNs660 A := matrix_linear_iff_lem_1172.1 (ht'.1.2.1 _ hA)
    obtain ⟨n, c, δ, hδ, ad⟩ := mono _ hA
    obtain ⟨F, hF, r, hr⟩ := prod_exists_lem_4 c
    have h_step_hyp_36714 : ∀ Y : AbelianHeightsNs14 g ℤ, PolynomialRingsNs660 Y →
        (F : ℤ) • (A * Y - Y * A) = ∑ i, r i • ((δ i).1 * Y * (δ i)⁻¹.1 - Y) := fun Y hY => by
      apply core_arithmetic_exists_lem_626
      simp only [matrix_sum_exists_lem, matrix_eq_lem_1510, matrix_linear_eq_lem_9496, matrix_eq_lem_772, ad _ (matrix_linear_iff_lem_1172.2 hY), Finset.smul_sum, smul_smul, ← hr,
        Int.cast_natCast]
    have main : ∀ Y : AbelianHeightsNs14 g ℤ, PolynomialRingsNs660 Y → ∀ K, 0 < K → ∃ β : Fin n → IsMultiplicativeSpectrumPoint g, (∀ i, CoreArithmeticNs3204 (combinatoricsGraphDef_32 (β i).1) 𝔩 𝔩 ∧
        ∀ z : AbelianHeightsNs14 g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → combinatoricsGraphDef_32 (β i).1 * z = z * combinatoricsGraphDef_32 (β i).1) ∧ ∃ Z : AbelianHeightsNs14 g ℤ,
        ((F * 2 : ℕ) : ℚ) • matrix_linear_le_of_matrix_lem_2 (combinatoricsGraphDef_32 Y) (combinatoricsGraphDef_32 (u K * A * u' K)) - (K : ℚ) • combinatoricsGraphDef_32 Z =
          ∑ i, ((r i * 2 : ℤ) : ℚ) • (combinatoricsGraphDef_32 (β i).1 * combinatoricsGraphDef_32 Y * (combinatoricsGraphDef_32 (β i).1)⁻¹ - combinatoricsGraphDef_32 Y) := by
      intro Y hY K hK
      choose β hβ using fun i => sumDef_346 (δ i) (hδ i).1 ((hδ i).2 x' hx') K hK
      have e := congrArg (matrix_linear_exists_lem_470 K) (h_step_hyp_36714 _ (matrix_linear_eq_lem_11332 (u' K * Y * u K)))
      have w : matrix_linear_exists_lem_470 K (u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ) =
          (2 : ℤ) • (matrix_linear_exists_lem_470 K (u' K) * matrix_linear_exists_lem_470 K Y * matrix_linear_exists_lem_470 K (u K)) := by
        have j : matrix_linear_exists_lem_470 K (J (Fin g) ℤ) = J (Fin g) (ZMod K) := matrix_linear_eq_lem_174 _
        have t : matrix_linear_exists_lem_470 K (u' K * Y * u K)ᵀ = (matrix_linear_exists_lem_470 K (u' K * Y * u K))ᵀ := rfl
        rw [map_add, map_mul (matrix_linear_exists_lem_470 K) _ (J (Fin g) ℤ), map_mul (matrix_linear_exists_lem_470 K) (J (Fin g) ℤ), j, t,
          matrix_linear_eq_lem_6722 (matrix_linear_prop_lem_384 mk' hK (hu' K hK).1 hY), two_zsmul, map_mul, map_mul]
      generalize u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ = W at e w
      simp only [map_zsmul, map_sum, map_sub, map_mul, w, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul] at e
      have e' := sum_eq_lem_30 (matrix_linear_exists_lem_470 K (u K)) (matrix_linear_exists_lem_470 K (u' K)) (matrix_linear_exists_lem_470 K A) (matrix_linear_exists_lem_470 K Y) (fun i => matrix_linear_exists_lem_470 K (δ i).1)
        (fun i => matrix_linear_exists_lem_470 K (δ i)⁻¹.1) (fun i => matrix_linear_exists_lem_470 K (β i).1) (fun i => matrix_linear_exists_lem_470 K (β i)⁻¹.1) _ _
        (by simpa using matrix_eq_lem_1104.1 (hu' K hK).2.1) (fun i => by rw [← map_mul, matrix_linear_exists_lem_144, map_one])
        (by simpa using matrix_eq_lem_1104.1 (hu' K hK).1) (fun i => by rw [← map_mul, matrix_linear_eq_lem_11938, map_one])
        (fun i => by simpa using matrix_eq_lem_1104.1 (hβ i).1) e
      have cg : TensorLiouvilleNs68 K (((F : ℤ) * 2) • (u K * A * u' K * Y - Y * (u K * A * u' K)))
          (∑ i, (r i * 2) • ((β i).1 * Y * (β i)⁻¹.1 - Y)) := by
        rw [matrix_eq_lem_1104]
        simp only [map_zsmul, map_sum, map_sub, map_mul]
        exact e'
      obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := matrix_eq_lem_130 cg
      refine ⟨β, fun i => (hβ i).2, Z, ?_⟩
      generalize u K * A * u' K = A' at IsConvexMeasureExistsPred82 ⊢
      simp only [matrix_sum_exists_lem, matrix_eq_lem_1510, matrix_linear_eq_lem_9496, matrix_eq_lem_772] at IsConvexMeasureExistsPred82
      simp only [matrix_mem_lem_264, matrix_linear_eq_lem_7000]
      rw [← IsConvexMeasureExistsPred82]; push_cast; rfl
    obtain ⟨D, hD, h⟩ := sum_ne_zero_of_abs_lem matrix_linear_eq_lem_7444 (IsSubmoduleAbsExistsPred66 𝔩) (fun K => u K * A * u' K) (by
      rintro _ (rfl | ⟨Y, hY, ⟨m, rfl⟩ | ⟨m, rfl⟩⟩)
      · exact ⟨1, one_pos, fun K hK => submodule_mem_lem_398 (matrix_linear_prop_lem_384 mk hK (hu' K hK).2.1 coreArithmeticDef_2880)⟩
      · refine ⟨F * 2, by omega, fun K hK => ?_⟩
        obtain ⟨β, hβ, Z, e⟩ := main Y hY K hK
        exact ⟨Z, e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.sub_mem _ (((hβ i).1 _).1 m) m)⟩
      · refine ⟨F * 2, by omega, fun K hK => ?_⟩
        obtain ⟨β, hβ, Z, e⟩ := main Y hY K hK
        refine ⟨Z, e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_⟩
        rw [(hβ i).2 _ m, matrix_mem_lem_264, mul_assoc, ← matrix_eq_lem_772, matrix_linear_eq_lem_11938, matrix_eq_lem_1702, mul_one, sub_self]
        exact Submodule.zero_mem _)
    obtain ⟨C, hC, mvpoly_poly_coeff_le_lem_92⟩ := h N hN
    have p := Nat.mul_pos hD hN
    have d : N ∣ D * N := Dvd.intro_left D rfl
    refine ⟨C, submodule_iff_lem_34.2 hC, ?_⟩
    have a := matrix_linear_prop_of_matrix_lem_262 (matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_eq_lem_6244 (mk.core_arithmetic_ne_zero_lem_468 N _ p d)) (polynomial_rings_eq_lem_5264 N A)) (matrix_linear_eq_lem_9064 d (hu' _ p).1)
    rw [mul_one, ← mul_assoc] at a
    exact polynomial_rings_dvd_lem_58 (polynomial_rings_eq_lem_6244 a) (matrix_linear_prop_of_matrix_lem_262 mvpoly_poly_coeff_le_lem_92 (polynomial_rings_eq_lem_6244 (mk.core_arithmetic_ne_zero_lem_468 N _ p d)))
  intro N hN A hA
  obtain ⟨C, hC, mvpoly_poly_coeff_le_lem_92⟩ := (matrix_linear_eq_lem_12938 g u mk.core_arithmetic_ne_zero_lem_468 (matrix_linear_exists_lem_62 c0 mk) _ _ linear_recurrence_eq_lem_486).2.2 N hN A (((h_step_hyp_48100 g h_step_hyp_27536 x').2 ht').2.1 _ hA)
  refine ⟨C, (Submodule.span_le (p := 𝔩.toSubmodule)).2 ?_ hC, mvpoly_poly_coeff_le_lem_92⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact matrix_linear_mem_lem_878 h5 ht.1 ha hb

end PolynomialRingsNs244
end MatrixLinearNs2372
