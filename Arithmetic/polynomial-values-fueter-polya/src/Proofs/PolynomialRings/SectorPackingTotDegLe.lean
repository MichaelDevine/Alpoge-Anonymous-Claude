module
public import Proofs.PolynomialRings.SectorPacking

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.SectorPacking
open MvPolynomial Arithmetic2.Deduction.BinaryValues

private theorem tot_deg_le_lem_210 (L : Fin 2 → BinaryPolynomial) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (g : BinaryPolynomial) : (aeval L g).totalDegree ≤ g.totalDegree := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hL i)

private def wittSubspaceDef_454 (a b : ℚ) : BinaryPolynomial →ₐ[ℚ] BinaryPolynomial := aeval ![C a⁻¹ * (X 0 + C b * X 1), X 1]

private def polynomialRingsDef_1010 (a b : ℚ) : BinaryPolynomial →ₐ[ℚ] BinaryPolynomial := aeval ![C a * X 0 - C b * X 1, X 1]

private theorem polynomial_rings_eq_lem_4520 {a b : ℚ} (ha : a ≠ 0) :
    (polynomialRingsDef_1010 a b).comp (wittSubspaceDef_454 a b) = AlgHom.id ℚ BinaryPolynomial := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [wittSubspaceDef_454, polynomialRingsDef_1010, ← C_mul, ← mul_assoc, ha]
  · simp [wittSubspaceDef_454, polynomialRingsDef_1010]

private theorem polynomial_rings_eq_lem_5418 {a b : ℚ} (ha : a ≠ 0) :
    (wittSubspaceDef_454 a b).comp (polynomialRingsDef_1010 a b) = AlgHom.id ℚ BinaryPolynomial := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [wittSubspaceDef_454, polynomialRingsDef_1010]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
    ring
  · simp [wittSubspaceDef_454, polynomialRingsDef_1010]

private theorem tot_deg_le_lem_34 (a b : ℚ) (i : Fin 2) :
    (![C a * X 0 - C b * X 1, X 1] i : BinaryPolynomial).totalDegree ≤ 1 := by
  fin_cases i
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp))
      ((totalDegree_mul _ _).trans (by simp)))
  · simp

theorem polynomial_rings_eq_lem_5666 : IsPolynomialRingsEqPred1508 := by
  intro hT hM f q hq IsPolyCoeffNatDegLePred6
  set a : ℚ := (q.num : ℚ) with h_step_hyp_7092
  set b : ℚ := (q.den : ℚ) with h_step_hyp_47810
  have ha : 0 < a := by rw [h_step_hyp_7092]; exact_mod_cast Rat.num_pos.mpr hq
  have hb : 0 < b := by rw [h_step_hyp_47810]; exact_mod_cast q.den_pos
  have h_step_hyp_15948 : q = a / b := (Rat.num_div_den q).symm
  let σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial := AlgEquiv.ofAlgHom (wittSubspaceDef_454 a b) (polynomialRingsDef_1010 a b)
    (polynomial_rings_eq_lem_5418 ha.ne') (polynomial_rings_eq_lem_4520 ha.ne')
  have matrix_linear_eq_lem_8968 : ∀ z, CombinatoricsGraphNs350 σ z = (a⁻¹ * (z.1 + b * z.2), z.2) := by
    intro z
    simp [σ, CombinatoricsGraphNs350, ev, wittSubspaceDef_454]
  have h0 : CombinatoricsGraphNs350 σ 0 = 0 := by rw [matrix_linear_eq_lem_8968]; simp
  have hpre : CombinatoricsGraphNs350 σ ⁻¹' IsAbsLePred38 q = CoreArithmeticNs2110 := by
    ext z
    simp only [Set.mem_preimage, matrix_linear_eq_lem_8968, IsAbsLePred38, CoreArithmeticNs2110, Set.mem_ofPred_eq]
    have key : ((z.2 : ℝ) ≤ (q : ℝ) * ((a⁻¹ * (z.1 + b * z.2) : ℚ) : ℝ)) ↔ 0 ≤ z.1 := by
      rw [← Rat.cast_mul, Rat.cast_le, h_step_hyp_15948]
      have e : a / b * (a⁻¹ * (z.1 + b * z.2)) = z.1 / b + z.2 := by
        field_simp
      rw [e, le_add_iff_nonneg_left]
      exact ⟨fun h => by simpa [hb.ne'] using mul_nonneg h hb.le, fun h => div_nonneg h hb.le⟩
    rw [key]
    tauto
  have hsurj : Function.Surjective (CombinatoricsGraphNs350 σ) := (hT σ f CoreArithmeticNs2110 h0).2.1.2
  have h_step_hyp_6472 : CombinatoricsGraphNs350 σ '' CoreArithmeticNs2110 = IsAbsLePred38 q := by rw [← hpre, Set.image_preimage_eq _ hsurj]
  have hint : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ,
      CombinatoricsGraphNs350 σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z
    refine ⟨(q.num * z.1 - q.den * z.2, z.2), ?_⟩
    rw [matrix_linear_eq_lem_8968]
    ext
    · simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, h_step_hyp_7092, h_step_hyp_47810]
      field_simp
      ring
    · rfl
  have h_finrank_le_hyp_42 : 3 ≤ (σ f).totalDegree := by
    refine IsPolyCoeffNatDegLePred6.trans ?_
    calc f.totalDegree = (polynomialRingsDef_1010 a b (wittSubspaceDef_454 a b f)).totalDegree := by
          rw [← AlgHom.comp_apply, polynomial_rings_eq_lem_4520 ha.ne', AlgHom.id_apply]
      _ ≤ (wittSubspaceDef_454 a b f).totalDegree :=
          tot_deg_le_lem_210 _ (tot_deg_le_lem_34 a b) _
  rcases hM (σ f) h_finrank_le_hyp_42 with h | h
  · left
    rw [← h_step_hyp_6472]
    exact (hT σ f CoreArithmeticNs2110 h0).2.2.2.2.2.2 hint h
  · right
    exact (hT σ f (IsAbsLePred38 q) h0).2.2.2.2.2.1 (by rwa [hpre])

end Arithmetic2.Deduction.SectorPacking
