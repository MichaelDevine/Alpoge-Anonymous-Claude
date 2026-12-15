import Proofs.ArtinGalois.MatrixLinearNs1896ContainsSpecialLinear
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq
import Proofs.ArtinGalois.InterArtinGaloisNs282

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace ArtinGaloisNs658

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}

theorem inj_exists_of_matrix_lem (N : CoreArithmeticNs172 Ω x) (y : N.1) (hy : (y : K) = x) : finrank Ω⟮y⟯ N.1 = finrank Ω⟮x⟯ N.1 := by
  have : IsScalarTower Ω N.1 K := .of_algebraMap_eq fun _ => rfl
  have h := IntermediateField.adjoin_map Ω {y} (IsScalarTower.toAlgHom Ω N.1 K)
  rw [Set.image_singleton, show IsScalarTower.toAlgHom Ω N.1 K y = x from hy] at h
  exact Algebra.finrank_eq_of_equiv_equiv ((Ω⟮y⟯.equivMap _).trans (equivOfEq h)).toRingEquiv (.refl _)
    (RingHom.ext fun _ => rfl)

theorem mvpoly_poly_eq_lem (hC : LinearRecurrenceNs64) (hA : DegStruct10) (h_step_hyp_41426 : MatrixLinearNs1578) (hx : CoreArithmeticValuesNs Ω x) {B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ}
    (hB : ArtinGaloisStruct472 L t x B) {S : Finset K} (hS : ArtinGaloisMemNs S) :
    Inter.ArtinGaloisNs282 (fun p : ArtinGaloisDefsNs6 Ω x => matrixLinearDef_900 (S.sup p.1)) (-B (convex_measure_eq_lem_120 K t) (core_arithmetic_eq_lem_154 K S)) := by
  have := hx.closed
  have hm := hA.mean Ω K x hx
  obtain ⟨N, -, hN, -⟩ := hm.level CoreArithmeticNs172.IsWittSubspaceLePred2 S
  obtain ⟨hc, π, -, -, p1, p2, -⟩ := hm.card_le_lem_860 N
  have : IsScalarTower Ω N.1 K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨S', rfl⟩ : ∃ S' : Finset N.1, S'.image (↑) = S :=
    ⟨S.preimage (↑) Subtype.val_injective.injOn, by
      rw [Finset.image_preimage, Finset.filter_true_of_mem fun a ha => ⟨⟨a, hN a ha⟩, rfl⟩]⟩
  have hS' : ArtinGaloisMemNs S' := by
    obtain ⟨_, h, h0⟩ := hS
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
    exact ⟨s, hs, fun h => h0 (by simp [h])⟩
  have e := (hB.polynomial_rings_mem_of_has_deriv_deriv_lem N.1 ⟨x, N.1.algebraMap_mem (AdjoinSimple.gen Ω x)⟩ rfl _ _ hS'.matrix_linear_ne_zero_of_matrix_lem_2).fibre
  rw [inj_exists_of_matrix_lem N _ rfl] at e
  rw [PolynomialRingsChainNs4.right hB (CombinatoricsGraphNs772.matrix_linear_prop_of_mvpoly_poly_lem_16 (D' := core_arithmetic_eq_lem_154 K S') fun V _ => by rw [val_eq_lem_230 hS, val_eq_lem_230 hS', Finset.sup_image]; rfl)]
  obtain ⟨s1, -, s2⟩ := (h_step_hyp_41426 Ω N.1).1 S' hS'
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := p2 ((-val_iff_lem_160 Ω S').mapRange Int.cast Int.cast_zero)
  have e1 : (fun p : ArtinGaloisDefsNs6 Ω x => matrixLinearDef_900 ((S'.image (↑)).sup p.1)) =
      fun p => (-val_iff_lem_160 Ω S').mapRange Int.cast Int.cast_zero (π p) * p.tensor_liouville_prop_lem_2 N := funext fun p => by
    obtain ⟨s, hs, h0, h⟩ := (s2 (π p)).2
    rw [Finsupp.mapRange_apply, Finsupp.neg_apply, ← h, ← p1]
    refine congrArg matrixLinearDef_900 (le_antisymm (Finset.sup_le fun a ha => ?_) (Finset.le_sup (Finset.mem_image_of_mem _ hs)))
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    rcases eq_or_ne a 0 with rfl | h1
    · simp
    rw [← log_iff_lem_6 (by simpa using h0) (by simpa using h1), p1, p1, h]
    exact mul_le_mul_of_nonneg_right (Int.cast_le.2 (((π p).matrix_linear_iff_lem_570 h1).1 ((hC.val_fld_2362 Ω _ _ _).1 (s1 a ha') _)))
      (hm.deriv_norm_eventually_lem N p).1.le
  have := N.2
  have hp : (finrank Ω⟮x⟯ N.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  refine ⟨e1 ▸ witt_subspace_eq_lem_336, ?_⟩
  rw [e1, core_arithmetic_exists_lem_182, Finsupp.sum_mapRange_index (by simp), div_eq_iff hp, neg_mul, mul_comm, core_arithmetic_eq_lem_154, e, ← Int.cast_neg,
    ← SchemesCurvesNs8.matrix_linear_eq_lem_5160, SchemesCurvesNs8.deg_ne_lem, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  rfl

theorem top [IsAlgClosed K] (v : Valuation K ℝ≥0) {S : Finset K} (hS : ArtinGaloisMemNs S) :
    ∃ s, s ≠ 0 ∧ v s = S.sup v ∧ v.valuationSubring.valuation s = matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) v.valuationSubring := by
  obtain ⟨s, hs, e⟩ := val_exists_lem_178 (K := K) hS v.valuationSubring
  exact ⟨s, fun h => artin_galois_ne_zero_lem_692 (core_arithmetic_eq_lem_154 K S) v.valuationSubring (by simp [← e, h]),
    le_antisymm (Finset.le_sup hs) (Finset.sup_le fun a ha =>
    (v.isEquiv_valuation_valuationSubring a s).2 ((val_le_lem_96 hS _ ha).trans_eq e.symm)), e⟩

end ArtinGaloisNs658

theorem artin_galois_eq_lem_6602 : IsArtinGaloisEqPred58 := by
  intro ⟨hC, hA⟩ h_step_hyp_41426 hSp L Ω K _ _ _ _ _ t x ht hx B hB D l hl
  have := hx.closed
  obtain ⟨S, T, hS, hT, e⟩ := hSp L Ω K t x ht hx D
  have h := ((ArtinGaloisNs658.mvpoly_poly_eq_lem hC hA h_step_hyp_41426 hx hB hS).core_arithmetic_prop_lem_12 (hA.mean Ω K x hx) (ArtinGaloisNs658.mvpoly_poly_eq_lem hC hA h_step_hyp_41426 hx hB hT)).2
  rw [PolynomialRingsChainNs4.right hB e.matrix_linear_prop_of_mvpoly_poly_lem_16, map_sub, show (fun p => matrixLinearDef_900 (l p)) = _ from funext fun p => ?_, h]
  · ring
  obtain ⟨s, a0, a1, a2⟩ := ArtinGaloisNs658.top p.1 hS
  obtain ⟨s', matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ArtinGaloisNs658.top p.1 hT
  rw [← hl p (s / s') (by rw [e _ fun c => p.artin_galois_exists_lem_4 _, artin_galois_eq_lem_2674, map_div₀, a2, polynomial_rings_eq_lem_4406]), ← a1, ← mvpoly_poly_eq_lem_1986]
  exact (Inter.artin_galois_eq_lem_8772 p.1).core_arithmetic_eq_lem_300 a0 matrix_linear_eq_lem_4104

end Arithmetic2.Parshin.MatrixLinearNs1896
