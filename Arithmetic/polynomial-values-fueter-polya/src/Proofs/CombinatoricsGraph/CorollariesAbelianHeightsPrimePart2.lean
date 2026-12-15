module
public import Proofs.MatrixLinear.CorollariesMatrixLinearExistsPart2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma abelian_heights_prop_of_prime_lem_42 {p : ℕ} [Fact p.Prime] {x : ℂ}
    (hx : x ∈ matrixZmodPrimeDef p) : IsIntegral ℤ x := by
  have hζ : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
    exact isIntegral_one
  have hle : matrixZmodPrimeDef p ≤ (integralClosure ℤ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hx

private lemma poly_prop_of_prime_lem {p : ℕ} [Fact p.Prime]
    (P : Polynomial (matrixZmodPrimeDef p)) {z : ℂ} (hz : IsIntegral ℤ z) :
    IsIntegral ℤ (Polynomial.aeval z P) := by
  have hmem : Polynomial.aeval z P ∈ integralClosure ℤ ℂ := by
    rw [Polynomial.aeval_eq_sum_range]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def]
    exact Subalgebra.mul_mem _ (abelian_heights_prop_of_prime_lem_42 (P.coeff i).2)
      (Subalgebra.pow_mem _ hz _)
  exact hmem

theorem combinatorics_graph_prop_of_prime_lem_14 (hS : PolyIdealHasSumStruct) {p : ℕ} [Fact p.Prime]
    {ι : Type} [Fintype ι] (F : ι → ℍ → ℂ) (b : ℕ) (β : ι → ℕ → ℂ)
    (h_step_hyp_4030 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm ι, ∀ i τ, F i (γ • τ) = F (e i) τ)
    (hβ : ∀ i n, β i n ∈ matrixZmodPrimeDef p) (matrix_linear_eq_lem_5150 : ∀ i, PolynomialRingsNs2194 p b (F i) (β i))
    {τ₀ : ℍ} (hj : IsIntegral ℤ (discrMatrixDef τ₀)) (i : ι) : IsIntegral ℤ (F i τ₀) := by
  classical
  set s : Multiset ℂ := Finset.univ.val.map fun i => F i τ₀ with hs
  have he : ∀ k, IsIntegral ℤ (s.esymm k) := by
    intro k
    obtain ⟨P, -, -, hP⟩ := hS (matrixZmodPrimeDef p) ⊤ ι F p b (fun i n => ⟨β i n, hβ i n⟩)
      (Fact.out : p.Prime).pos h_step_hyp_4030 (fun _ _ => Submodule.mem_top) (fun i τ => (matrix_linear_eq_lem_5150 i).2 τ) k
    rw [hs, hP τ₀]
    exact poly_prop_of_prime_lem P hj
  have hlift : (s.map fun t => Polynomial.X - Polynomial.C t).prod ∈
      Polynomial.lifts (algebraMap (integralClosure ℤ ℂ) ℂ) := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm]
    refine Subsemiring.sum_mem _ fun j _ => Subsemiring.mul_mem _ (Subsemiring.pow_mem _ ?_ _)
      (Subsemiring.mul_mem _ ?_ (Polynomial.X_pow_mem_lifts _ _))
    · simpa using Polynomial.C_mem_lifts (algebraMap (integralClosure ℤ ℂ) ℂ) (-1)
    · exact Polynomial.C_mem_lifts (algebraMap (integralClosure ℤ ℂ) ℂ) ⟨_, he j⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift
    (Polynomial.monic_multiset_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C t)
  refine isIntegral_trans (A := integralClosure ℤ ℂ) _ ⟨q, hqm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_multiset_prod]
  refine Multiset.prod_eq_zero (Multiset.mem_map.2
    ⟨Polynomial.X - Polynomial.C (F i τ₀), Multiset.mem_map.2 ⟨F i τ₀, ?_, rfl⟩, by simp⟩)
  exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩

theorem combinatorics_graph_prop_of_matrix_det_lem_2 (hT : AbelianHeightsStruct128) {l : ℕ} (hl : l.Prime) {τ₀ : ℍ}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = l) (h_mem_hyp_3518 : CoreArithmeticNs3616 A τ₀ τ₀) :
    IsIntegral ℤ (discrMatrixDef τ₀) := by
  obtain ⟨γ, b, h_step_hyp_41906⟩ := matrix_linear_exists_of_matrix_det_lem_6 hl A hA
  obtain ⟨F, -, hlead, -, hF⟩ := hT.val_fld_4716 l hl
  have h_ne_zero_hyp_608 : 0 < l := hl.pos
  let pt : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * (τ₀ : ℂ) + x.2.1) / x.2.2)
  have matrix_linear_exists_lem_288 : ∀ x ∈ IsCoreArithmeticLtPred88 l, (pt x : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
    intro x hx
    simp only [IsCoreArithmeticLtPred88, Finset.mem_filter] at hx
    obtain ⟨-, hmul, -⟩ := hx
    have h1 : 0 < x.1 := Nat.pos_of_ne_zero fun h => by simp [h] at hmul; omega
    have h2 : 0 < x.2.2 := Nat.pos_of_ne_zero fun h => by simp [h] at hmul; omega
    have core_arithmetic_eq_of_has_deriv_lem : 0 < ((x.1 * (τ₀ : ℂ) + x.2.1) / x.2.2).im := by
      rw [Complex.div_natCast_im]
      simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
        add_zero, UpperHalfPlane.coe_im]
      have := τ₀.im_pos
      positivity
    simp only [pt, ofComplex_apply_of_im_pos core_arithmetic_eq_of_has_deriv_lem]
  obtain ⟨x, hx, hK⟩ : ∃ x ∈ IsCoreArithmeticLtPred88 l,
      matrixAbsDef_12 l b = !![(x.1 : ℤ), x.2.1; 0, x.2.2] := by
    cases b with
    | none => exact ⟨(l, 0, 1), by simp [IsCoreArithmeticLtPred88]; omega, by simp [matrixAbsDef_12]⟩
    | some k => exact ⟨(1, k.val, l), by simp [IsCoreArithmeticLtPred88]; omega, by simp [matrixAbsDef_12]⟩
  have hd : (x.2.2 : ℂ) ≠ 0 := by
    have hx' := hx
    simp only [IsCoreArithmeticLtPred88, Finset.mem_filter] at hx'
    exact Nat.cast_ne_zero.2 (by omega)
  have h_step_hyp_34420 : discrMatrixDef (pt x) = discrMatrixDef τ₀ := by
    rw [hT.card_prod_le_lem_2.2]
    refine ⟨γ, UpperHalfPlane.ext ?_⟩
    have hD : ((algebraMap ℤ ℝ (γ 1 0) : ℂ) * (pt x : ℂ) + (algebraMap ℤ ℝ (γ 1 1) : ℂ)) ≠ 0 := by
      have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) (pt x)
      simpa [UpperHalfPlane.denom] using this
    rw [coe_specialLinearGroup_apply, div_eq_iff hD, matrix_linear_exists_lem_288 x hx]
    have e := h_mem_hyp_3518.2
    rw [h_step_hyp_41906, hK] at e
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    field_simp
    linear_combination e
  have h0 : (F.map (Int.castRingHom ℂ)).eval (discrMatrixDef τ₀) = 0 := by
    rw [hF τ₀ pt matrix_linear_exists_lem_288]
    exact Finset.prod_eq_zero hx (sub_eq_zero.2 h_step_hyp_34420.symm)
  refine ⟨-F, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hlead, neg_neg]
  · rw [Polynomial.eval₂_neg, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq, h0, neg_zero]

end Corollaries
