import Proofs.CombinatoricsGraph.MatrixLinearNs2298CombinatoricsGraphEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1906
open Matrix OptimalSubvarieties OptimalSubvarieties.MatrixLinearNs748 OptimalSubvarieties.MatrixLinearNs2298 MatrixLinearNs2372

theorem polynomial_rings_eq_lem_3572 (core_arithmetic_le_lem_2090 : MatrixLinearNs2372.ConvexMeasureNs386) (hA : OptimalSubvarieties.MatrixLinearNs748.IsPrimeInjExistsPred) : OptimalSubvarieties.MatrixLinearNs748.SchemesCurvesNs34 := by
  intro g r m
  obtain ⟨c, hc⟩ := hA (artinGaloisDef_1040 g) (Fin r)
  refine ⟨(m * r + 3 + 2 + m) * c, fun τ hτ v ψ D X core_arithmetic_eq_lem_15176 hψ hE hR => ?_⟩
  have core_arithmetic_eq_of_has_deriv_lem_2 := fun b => prod_eq_lem_162 ψ D (fun l => (hψ l).1) b v
  generalize (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (combinatoricsGraphDef_32 (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ = V at hR core_arithmetic_eq_of_has_deriv_lem_2
  obtain ⟨B, hB⟩ : ∃ B, B = {b : Fin (m * r) → ℤ | (∀ j, |(b j : ℝ)| ≤ X) ∧ ∃ (e : ℕ) (a : artinGaloisDef_1040 g → ℤ), 0 < e ∧ (e : ℝ) ≤ X ∧
    e • (V *ᵥ fun j => (b j : ℝ)) = fun i => (a i : ℝ)} := ⟨_, rfl⟩
  obtain ⟨q, z, U, q0, witt_subspace_eq_lem_336, matrix_linear_mem_lem_1776, PolynomialRingsNs994, PolynomialRingsNs2000, PolynomialRingsNs1746, ArtinGaloisNs1026⟩ := hc (m * r * (X * ((X + 2) ^ m * X)) + X + 1)
    {a | ∃ b ∈ B, ∃ i, a = matrixDef_562 ψ D b i} (matrixMatrixDef_14 v) (fun i j => (core_arithmetic_eq_lem_15176 i j).trans (by exact_mod_cast Nat.le_add_left 1 _)) (by
      rintro _ ⟨b, hb, i, rfl⟩
      rw [hB] at hb
      obtain ⟨mvpoly_poly_eq_lem_1986, e, a, e0, e1, e2⟩ := hb
      have matrix_linear_eq_lem_9940 : e ≤ X := by exact_mod_cast e1
      refine ⟨fun k j => (abs_le_lem_1390 ψ D b i (fun p => by exact_mod_cast mvpoly_poly_eq_lem_1986 p) (fun l => (hψ l).2.2.2) (fun l => (hψ l).2.1)
        k j).trans ?_, e, (∏ l, D l : ℕ) * a i, e0, by omega, ?_⟩
      · push_cast
        linarith [Int.natCast_nonneg X]
      · have h1 : (e : ℝ) * ∑ k, ∑ j, ((matrixDef_562 ψ D b i k j : ℤ) : ℝ) * v k j = (∏ l, D l : ℕ) * (a i : ℝ) := by
          rw [sum_eq_of_matrix_lem_254, core_arithmetic_eq_of_has_deriv_lem_2, mul_left_comm, ← congrFun e2 i, Pi.smul_apply, nsmul_eq_mul]
        have h2 := congrArg Complex.ofReal h1
        simp only [matrixMatrixDef_14, map_apply]
        push_cast at h2 ⊢
        exact h2)
  have hb : (m * r * (X * ((X + 2) ^ m * X)) + X + 1 + 2) ^ c ≤ (X + 2) ^ ((m * r + 3 + 2 + m) * c) := by
    rw [pow_mul, pow_add _ _ m]
    exact Nat.pow_le_pow_left (combinatorics_graph_le_lem_3168 _ _ _ (Nat.one_le_pow _ _ (by omega))) _
  have hU : ∀ w, w ∈ U ↔ ∀ b ∈ B, ∀ i, matrixDef_24 ψ D b w i = 0 := fun w => (PolynomialRingsNs2000 w).trans
    ⟨fun h b hb i => (sum_eq_of_matrix_lem_254 ψ D b w i).symm.trans (h _ ⟨b, hb, i, rfl⟩), by
      rintro h _ ⟨b, hb, i, rfl⟩
      exact (sum_eq_of_matrix_lem_254 ψ D b w i).trans (h b hb i)⟩
  refine ⟨q, z, U, q0, witt_subspace_eq_lem_336.trans hb, fun i j => (matrix_linear_mem_lem_1776 i j).trans (by exact_mod_cast hb), matrix_linear_eq_of_matrix_lem_1150 PolynomialRingsNs994 hb, fun a ha w hw => ?_,
    (ArtinGaloisNs1026 ℝ _).2 fun a ha => ?_, fun φ hφ ⟨b, hb⟩ w hw => ?_⟩
  · obtain ⟨𝔷, h1, h2⟩ := (core_arithmetic_le_lem_2090 g).2.2.2.1 (Set.range fun l => combinatoricsGraphDef_32 (ψ l))
    have h3 := (h1 a).1 (((core_arithmetic_le_lem_2090 g).2.2.2.2 τ hτ).2 𝔷 ((h2 _).2 (by
      rintro _ ⟨l, rfl⟩
      have : -artinGaloisDef_132 τ * toR (combinatoricsGraphDef_32 (ψ l)) = toR (combinatoricsGraphDef_32 (ψ l)) * -artinGaloisDef_132 τ := (hψ l).2.2.1
      rwa [neg_mul, mul_neg, neg_inj] at this)) ha)
    refine (hU _).2 fun b hb i => ?_
    rw [sum_eq_of_matrix_lem_52 ψ D b a fun l => h3 _ ⟨l, rfl⟩]
    exact Finset.sum_eq_zero fun i' _ => by rw [(hU w).1 hw b hb, mul_zero]
  · have h1 := PolynomialRingsNs1746 a ha
    have h2 : ∀ i j, (v + submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q z)) i j = v i j + z i j / q := fun i j => by
      simp [submoduleMatrixMatrixDef_2, matrixMatrixDef_222, div_eq_inv_mul]
    simp only [matrixMatrixDef_14, map_apply] at h1
    simp only [h2]
    exact_mod_cast h1
  · choose t ht using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hE (hφ j))
    have h1 : ∀ j i k, φ j i k = ∑ l, t j l * (ψ l i k : ℚ) := fun j i k => by
      rw [← ht j, Matrix.sum_apply]
      rfl
    obtain ⟨N, MatrixLinearNs996, n, hn⟩ := combinatorics_graph_eq_lem_3490 fun p : Fin (m * r) => t p.modNat p.divNat * D p.divNat
    obtain ⟨e, e0, a, ha⟩ := combinatorics_graph_eq_lem_3490 fun i => N * b i
    have P0 : (∏ l, D l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => (hψ l).1.ne'
    obtain ⟨s, s0, hs⟩ := hR n ⟨e, a, e0, funext fun i => by
      have h2 : ∑ j, ∑ k, ((φ j i k : ℚ) : ℝ) * v k j = b i := by
        rw [← congrFun hb i, Finset.sum_apply]
        rfl
      have h3 := (core_arithmetic_eq_of_has_deriv_lem_2 n i).symm.trans (sum_prod_eq_of_matrix_lem_16 ψ D φ t h1 N n hn v i)
      rw [h2, mul_assoc, mul_left_comm] at h3
      rw [Pi.smul_apply, nsmul_eq_mul, mul_left_cancel₀ (Nat.cast_ne_zero.2 P0) h3]
      exact_mod_cast ha i⟩
    rw [← hB] at hs
    funext i
    have h2 : ∀ x ∈ Submodule.span ℤ B, matrixDef_24 ψ D x w i = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact (hU w).1 hw x hx i
      | zero => simp [matrixDef_24]
      | add _ _ _ _ p p' => rw [combinatorics_graph_eq_of_matrix_lem_52, p, p', add_zero]
      | smul _ _ _ p => rw [combinatorics_graph_eq_of_matrix_lem_86, p, mul_zero]
    have h3 := h2 _ hs
    rw [combinatorics_graph_eq_of_matrix_lem_86, sum_prod_eq_of_matrix_lem_16 ψ D φ t h1 N n hn w i] at h3
    rw [Finset.sum_apply]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (Int.cast_ne_zero.2 s0))).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.2 MatrixLinearNs996.ne') (Nat.cast_ne_zero.2 P0))

end OptimalSubvarieties.MatrixLinearNs1906
