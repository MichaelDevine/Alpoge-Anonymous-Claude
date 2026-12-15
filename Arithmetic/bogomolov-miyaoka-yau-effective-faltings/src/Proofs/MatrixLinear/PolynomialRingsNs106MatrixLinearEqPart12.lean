import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical Pointwise

theorem matrix_linear_eq_zero_lem_342 : IsMatrixLinearEqPred336 := by
  intro hC h_step_hyp_19992 h_mem_hyp_3354 hK val_fld_6544 prop_fld_2140 hSU h_step_hyp_56438 k F _ _ _ _ X hg Q Δ hΔ a b a' b' i i' hb IsPolyCoeffNatDegLePred6 h_step_hyp_39358 hSp
  have h_mvpoly_poly_ne_zero_hyp_28 : Q.Y.K Δ = 0 := ((hK k F X hg Q).2 Δ hΔ.1).1
  have hinj := (val_fld_6544 k F X hg Q).1
  have artin_galois_subset_lem_58 : ∀ (n : ℤ) (i0 : ℕ) s, s ∈ box ⊤ (X.R n 0) → s ∈ matrix_det_eq_lem_252 X.D i0 →
      Q.ι s ∈ matrixDef_200 Q.Φ (n • Q.Y.K + -Finsupp.single Δ (i0 : ℤ)) := by
    intro n i0 s hs core_arithmetic_eq_lem_15176
    have h1 := (hC.val_fld_2362 Q.Φ Q.G _ _).1 ((val_fld_6544 k F X hg Q).2.1 n s hs)
    have h2 := ((prop_fld_2140 k F X hg Q Δ hΔ i0).1 s).1 core_arithmetic_eq_lem_15176
    refine (hC.val_fld_2362 Q.Φ Q.G _ _).2 fun P' => ?_
    by_cases hP : P' = Δ
    · rw [hP]
      simpa [h_mvpoly_poly_ne_zero_hyp_28] using h2
    · have := h1 P'
      simpa [Finsupp.single_apply, Ne.symm hP] using this
  have h_step_hyp_9122 : ∀ (n n' : ℤ) (f f' : F), f ∈ X.R n 0 → f' ∈ X.R n' 0 → f * f' ∈ X.R (n' + n) 0 := by
    intro n n' f f' hf hf'
    have := ((h_step_hyp_19992 k F X).2 (n • X.K + 0)).2.1 (n' • X.K + 0) f hf f' hf'
    have e : n • X.K + 0 + (n' • X.K + 0) = (n' + n) • X.K + 0 := by rw [add_smul]; abel
    rw [e] at this
    exact this
  have h_mem_hyp_2050 : ∀ s t, s ∈ box (X.R a' 0) (X.R b' 0) → t ∈ box (X.R a 0) (X.R b 0) →
      s * t ∈ box (X.R (a + a') 0) (X.R (b + b') 0) := by
    intro s t hs ht
    refine matrix_linear_prop_of_submodule_lem_96 (p := fun s => s * t ∈ box (X.R (a + a') 0) (X.R (b + b') 0))
      (fun u hu q hq => ?_) (fun s1 s2 h1 h2 => ?_) hs
    · exact matrix_linear_mem_lem_1666 (fun f hf => h_step_hyp_9122 a' a u f hu hf) (fun f hf => h_step_hyp_9122 b' b q f hq hf) ht
    · rw [add_mul]
      exact Submodule.add_mem _ h1 h2
  have h_mem_hyp_4060 : ∀ s t, s ∈ CoreArithmeticNs3092 X a' b' i' → t ∈ CoreArithmeticNs3092 X a b i → s * t ∈ CoreArithmeticNs3092 X (a + a') (b + b') (i + i') := by
    intro s t hs ht
    obtain ⟨hs1, det_eq_lem_132⟩ := Submodule.mem_inf.1 hs
    obtain ⟨core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩ := Submodule.mem_inf.1 ht
    refine Submodule.mem_inf.2 ⟨h_mem_hyp_2050 s t hs1 core_arithmetic_eq_lem_1284, ((prop_fld_2140 k F X hg Q Δ hΔ _).1 _).2 ?_⟩
    have := Δ.matrix_linear_le_lem_176 hC.val_eq_lem_308 (((prop_fld_2140 k F X hg Q Δ hΔ i').1 s).1 det_eq_lem_132) (((prop_fld_2140 k F X hg Q Δ hΔ i).1 t).1 polynomial_rings_eq_lem_2624)
    rw [map_mul, Nat.cast_add, add_comm]
    exact this
  set A : SchemesCurvesNs8 Q.Φ Q.G := b' • Q.Y.K + -Finsupp.single Δ (i' : ℤ) with hA
  set B : SchemesCurvesNs8 Q.Φ Q.G := b • Q.Y.K + -Finsupp.single Δ (i : ℤ) with hB
  set M : Submodule Q.Φ Q.G := Submodule.span Q.Φ (Q.ι '' CoreArithmeticNs3092 X a' b' i') with hM
  have h_mem_hyp_444 : M ≤ matrixDef_200 Q.Φ A := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact artin_galois_subset_lem_58 b' i' s (matrix_linear_subset_lem_60 le_top le_rfl (Submodule.mem_inf.1 hs).1) (Submodule.mem_inf.1 hs).2
  have h_supp_mem_hyp_54 : ∀ P' : Place Q.Φ Q.G, ∃ s ∈ M, s ≠ 0 ∧ P'.nat_deg_exists_lem s + A P' = 0 := by
    intro P'
    obtain ⟨s, hs, hs0, he⟩ := h_step_hyp_39358 P'
    exact ⟨Q.ι s, Submodule.subset_span ⟨s, hs, rfl⟩, fun h => hs0 (hinj (by rw [h, map_zero])), he⟩
  have h_eq_hyp_800 : (B - A).deg_ne_lem = (b - b') * (2 * genus k F - 2) - i + i' := by
    rw [hA, hB, tot_deg_le_of_mvpoly_poly_lem_258, witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, matrix_linear_eq_lem_10116, matrix_linear_eq_lem_10116, matrix_linear_eq_lem_5160, matrix_linear_eq_lem_5160, polynomial_rings_eq_lem_1690, polynomial_rings_eq_lem_1690,
      hC.val_fld_2456 Q.Φ Q.G Q.Y, Q.finrank_mem_lem_8]
    ring
  have h_eq_hyp_8144 := h_mem_hyp_3354 Q.Φ Q.G Q.Y A B M h_mem_hyp_444 h_supp_mem_hyp_54 (by rw [h_eq_hyp_800, Q.finrank_mem_lem_8]; exact IsPolyCoeffNatDegLePred6)
  have mvpoly_poly_ideal_exists_lem_42 := hSU k F X hg Q Δ hΔ a b i hb hSp
  have hAB : A + B = (b + b') • Q.Y.K + -Finsupp.single Δ ((i + i' : ℕ) : ℤ) := by
    rw [hA, hB, add_smul, Nat.cast_add, Finsupp.single_add]
    abel
  intro e he
  obtain ⟨he1, matrix_linear_eq_lem_6442⟩ := Submodule.mem_inf.1 he
  apply h_step_hyp_56438 k F X hg Q
  have h1 := artin_galois_subset_lem_58 (b + b') (i + i') e he1 matrix_linear_eq_lem_6442
  rw [← hAB] at h1
  have h2 := (mul_le_mul' (le_refl M) mvpoly_poly_ideal_exists_lem_42) (h_eq_hyp_8144 h1)
  rw [hM, Submodule.span_mul_span] at h2
  refine Submodule.span_le.2 ?_ h2
  rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨s * t, h_mem_hyp_4060 s t hs ht, map_mul _ _ _⟩

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
