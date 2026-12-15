import Proofs.CoreArithmetic.KCoreArithmeticStruct478
import Proofs.ArtinGalois.ArtinGaloisNs1332ArtinGaloisStruct12

namespace ProjectiveVarieties.K
open Matrix IntermediateField Set UniformBounds MatrixLinearNs2160.MatrixLinearNs718.J
open DynamicalSetting (ArtinGaloisStruct462)

theorem ArtinGaloisNs1332.mono {k K : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K} {Z Z' : Set K} (h : Z ⊆ Z') {p m : ℕ}
    {τ : Fin p → K} {π : (Fin m → Fin p) → K} (f : IsMatrixLinearPropPred66 k O Z τ π) : IsMatrixLinearPropPred66 k O Z' τ π := by
  obtain ⟨q, z, t, a, b⟩ := f
  exact ⟨q, z, t, fun i => ⟨(a i).1, h (a i).2⟩, b⟩

theorem artin_galois_eq_lem_6964 : CoreArithmeticStruct478 → IsMatrixLinearEqPred248 → AbsStruct40 → IsValAbsExistsPred10 → CombinatoricsGraphNs168 → MatrixLinearStruct46 → MatrixValAbsStruct := by
  intro o matrixLinearDef_962 tb IsNormAbsLtPred IsCoreArithmeticLtPred24 lc K _ _ p m c A _ τ π fg h_step_hyp_26360 ind h_eq_hyp_8246 fr
  obtain ⟨E, τ, π, q, y, rfl, rfl, bas, top, ty, polynomial_rings_eq_of_mvpoly_poly_lem_1356⟩ :=
    ArtinGaloisNs1332.ArtinGaloisStruct12 τ π ind (lc ArtinGaloisStruct462 K p m τ π fg ind fun O hO => ArtinGaloisNs1332.mono (subset_univ _) (fr O hO))
  obtain ⟨r, hr⟩ := ArtinGaloisNs1332.artin_galois_eq_lem_8136 fg E
  have hp : Algebra.trdeg ArtinGaloisStruct462 E = p := by rw [← bas.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have h_step_hyp_6304 : ArtinGaloisNs ArtinGaloisStruct462 E := (congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite (finite_range y))
  obtain ⟨D, F⟩ := (o.matrixLinearDef_1116 ArtinGaloisStruct462 E h_step_hyp_6304 (Fin p) τ bas).1.exists
  choose ℬ matrixMatrixDef_114 core_arithmetic_eq_lem_13698 IsMvpolyPolyCardExistsPred10 using fun ν => IsCoreArithmeticLtPred24 ArtinGaloisStruct462 E K fg p r hp hr q τ D y (A ν) F (h_step_hyp_26360 ν)
  obtain ⟨μ, abelian_heights_le_lem_94, tm, matrix_linear_ne_zero_lem_412⟩ := IsNormAbsLtPred ArtinGaloisStruct462 E K fg p r hp hr m q τ π y (⋃ ν, ℬ ν) bas top ty polynomial_rings_eq_of_mvpoly_poly_lem_1356 (finite_iUnion matrixMatrixDef_114)
    (fun O hO => by obtain ⟨ν, h⟩ := mem_iUnion.1 hO; exact (core_arithmetic_eq_lem_13698 ν O h).2)
    (fun O hO => ArtinGaloisNs1332.mono (fun z hz h => by obtain ⟨ν, h⟩ := mem_iUnion.1 h; exact hz ⟨ν, (core_arithmetic_eq_lem_13698 ν O h).1⟩) (fr O hO))
  have alg := bas.isAlgebraic_field
  obtain ⟨M, M0, g, matrixLinearDef_936, hg⟩ := matrixLinearDef_962 ArtinGaloisStruct462 E p q τ D y μ F abelian_heights_le_lem_94 p τ alg
    (tb ArtinGaloisStruct462 E p q τ D y μ F abelian_heights_le_lem_94 p m τ π ArtinGaloisNs1332.matrix_det_prod_eq_lem_14 alg (fun e => h_eq_hyp_8246 (by rw [e]; funext I; exact map_zero _)) tm) p τ
  have one : ∀ i, SmoothHypersurfaces.mvpoly_poly_eq_lem (algebraMap E K ∘ τ) i = algebraMap E K (SmoothHypersurfaces.mvpoly_poly_eq_lem τ i) ∧ SmoothHypersurfaces.mvpoly_poly_eq_lem τ i ∈ insert 1 (range τ) ∧ SmoothHypersurfaces.mvpoly_poly_eq_lem τ i ≠ 0 :=
    fun i => Fin.cases ⟨(map_one _).symm, Or.inl rfl, one_ne_zero⟩ (fun j => ⟨rfl, Or.inr ⟨j, rfl⟩, bas.1.ne_zero j⟩) i
  refine ⟨M, algebraMap E K g, M0, (map_ne_zero _).2 matrixLinearDef_936, fun O hO => ?_, fun ν δ hδ i => ?_⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (SmoothHypersurfaces.mvpoly_poly_eq_lem (algebraMap E K ∘ τ) i)
    have s0 := mul_ne_zero matrixLinearDef_936 (one i).2.2
    obtain ⟨l, e, h, matrix_linear_le_lem_604, -, hs⟩ := o.core_arithmetic_eq_lem_17810 ArtinGaloisStruct462 E h_step_hyp_6304 (Fin p) τ D F M M0 _ s0 (hg _ (one i).2.1).2 (O.comap (algebraMap E K))
      fun a => hO a
    have h0 : ∏ c, h c ≠ 0 := fun z => s0 (by rw [hs, z, div_zero, zero_pow M0.ne', mul_zero])
    refine ⟨algebraMap E K ∘ h, of fun b a => algebraMap E K (D a (h b)) / algebraMap E K (h b), fun b =>
      ⟨(map_ne_zero _).2 (Finset.prod_ne_zero_iff.1 h0 b (Finset.mem_univ b)), fun θ => ?_⟩, fun j => ?_⟩
    · have ch : θ (algebraMap E K (h b)) = ∑ a, θ (algebraMap E K (τ a)) * algebraMap E K (D a (h b)) := log_card_sum_le_lem F.dual E.val θ (h b)
      simp only [Function.comp_apply, of_apply]
      rw [ch, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring
    · have d : (of fun b a => algebraMap E K (D a (h b)) / algebraMap E K (h b)).det = algebraMap E K (IsDerivExistsPred14 D h / ∏ c, h c) :=
        ArtinGaloisNs1332.artin_galois_prop_of_matrix_exp_lem (algebraMap E K) (fun a b => D a (h b)) h
      have e1 : algebraMap E K (∏ j, e j) ∈ O := prod_mem (S := O.comap (algebraMap E K)) fun j _ => matrix_linear_le_lem_604 j
      rw [d, map_mul]
      refine (mul_le_mul_right (hi j) _).trans ?_
      rw [← map_mul, (one i).1, ← map_mul, hs, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 e1)
  · rw [(one i).1, ← map_mul]
    exact IsMvpolyPolyCardExistsPred10 ν μ M _ δ abelian_heights_le_lem_94 (fun O h => matrix_linear_ne_zero_lem_412 O (mem_iUnion_of_mem ν h)) (hg _ (one i).2.1).1 hδ
end ProjectiveVarieties.K
