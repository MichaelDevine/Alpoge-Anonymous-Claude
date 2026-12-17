import Proofs.General.AuxDefs2
import Proofs.IntermediateField.IntermediateFieldMatrixDetEq2

namespace aux_sym_7646.K
open Matrix IntermediateField Set aux_sym_9017 AuxNs5267.aux_sym_2504.J
open AuxNs5946 (aux_sym_7787)

theorem aux_sym_4637.mono {k K : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K} {Z Z' : Set K} (h : Z ⊆ Z') {p m : ℕ}
    {τ : Fin p → K} {π : (Fin m → Fin p) → K} (f : derivationSumDef_8 k O Z τ π) : derivationSumDef_8 k O Z' τ π := by
  obtain ⟨q, z, t, a, b⟩ := f
  exact ⟨q, z, t, fun i => ⟨(a i).1, h (a i).2⟩, b⟩

theorem aux_lem_22266 : AuxStruct310 → auxDef_2076 → auxDef_4246 → algHomComapDef_13 → AuxNs1271 → auxDef_1343 → derivationMatrixDetDef_20 := by
  intro o aux_sym_6869 tb aux_sym_6407 aux_sym_3044 lc K _ _ p m c A _ τ π fg h_step_23306 ind h_step_47251 fr
  obtain ⟨E, τ, π, q, y, rfl, rfl, bas, top, ty, aux_sym_10818⟩ :=
    aux_sym_4637.aux_sym_363 τ π ind (lc aux_sym_7787 K p m τ π fg ind fun O hO => aux_sym_4637.mono (subset_univ _) (fr O hO))
  obtain ⟨r, hr⟩ := aux_sym_4637.eq_of_intermediate_field_lem_30 fg E
  have hp : Algebra.trdeg aux_sym_7787 E = p := by rw [← bas.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have h_step_5506 : AuxNs15 aux_sym_7787 E := (congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite (finite_range y))
  obtain ⟨D, F⟩ := (o.aux_sym_7649 aux_sym_7787 E h_step_5506 (Fin p) τ bas).1.exists
  choose ℬ aux_sym_3597 aux_sym_5987 aux_sym_2926 using fun ν => aux_sym_3044 aux_sym_7787 E K fg p r hp hr q τ D y (A ν) F (h_step_23306 ν)
  obtain ⟨μ, aux_sym_1032, tm, aux_sym_5212⟩ := aux_sym_6407 aux_sym_7787 E K fg p r hp hr m q τ π y (⋃ ν, ℬ ν) bas top ty aux_sym_10818 (finite_iUnion aux_sym_3597)
    (fun O hO => by obtain ⟨ν, h⟩ := mem_iUnion.1 hO; exact (aux_sym_5987 ν O h).2)
    (fun O hO => aux_sym_4637.mono (fun z hz h => by obtain ⟨ν, h⟩ := mem_iUnion.1 h; exact hz ⟨ν, (aux_sym_5987 ν O h).1⟩) (fr O hO))
  have alg := bas.isAlgebraic_field
  obtain ⟨M, M0, g, aux_sym_6713, hg⟩ := aux_sym_6869 aux_sym_7787 E p q τ D y μ F aux_sym_1032 p τ alg
    (tb aux_sym_7787 E p q τ D y μ F aux_sym_1032 p m τ π aux_sym_4637.intermediate_field_lem_12 alg (fun e => h_step_47251 (by rw [e]; funext I; exact map_zero _)) tm) p τ
  have one : ∀ i, aux_sym_4033.aux_sym_62 (algebraMap E K ∘ τ) i = algebraMap E K (aux_sym_4033.aux_sym_62 τ i) ∧ aux_sym_4033.aux_sym_62 τ i ∈ insert 1 (range τ) ∧ aux_sym_4033.aux_sym_62 τ i ≠ 0 :=
    fun i => Fin.cases ⟨(map_one _).symm, Or.inl rfl, one_ne_zero⟩ (fun j => ⟨rfl, Or.inr ⟨j, rfl⟩, bas.1.ne_zero j⟩) i
  refine ⟨M, algebraMap E K g, M0, (map_ne_zero _).2 aux_sym_6713, fun O hO => ?_, fun ν δ hδ i => ?_⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (aux_sym_4033.aux_sym_62 (algebraMap E K ∘ τ) i)
    have s0 := mul_ne_zero aux_sym_6713 (one i).2.2
    obtain ⟨l, e, h, aux_sym_2833, -, hs⟩ := o.aux_sym_7694 aux_sym_7787 E h_step_5506 (Fin p) τ D F M M0 _ s0 (hg _ (one i).2.1).2 (O.comap (algebraMap E K))
      fun a => hO a
    have h0 : ∏ c, h c ≠ 0 := fun z => s0 (by rw [hs, z, div_zero, zero_pow M0.ne', mul_zero])
    refine ⟨algebraMap E K ∘ h, of fun b a => algebraMap E K (D a (h b)) / algebraMap E K (h b), fun b =>
      ⟨(map_ne_zero _).2 (Finset.prod_ne_zero_iff.1 h0 b (Finset.mem_univ b)), fun θ => ?_⟩, fun j => ?_⟩
    · have ch : θ (algebraMap E K (h b)) = ∑ a, θ (algebraMap E K (τ a)) * algebraMap E K (D a (h b)) := aux_decl_49 F.dual E.val θ (h b)
      simp only [Function.comp_apply, of_apply]
      rw [ch, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring
    · have d : (of fun b a => algebraMap E K (D a (h b)) / algebraMap E K (h b)).det = algebraMap E K (aux_sym_7980 D h / ∏ c, h c) :=
        aux_sym_4637.det_lem_36 (algebraMap E K) (fun a b => D a (h b)) h
      have e1 : algebraMap E K (∏ j, e j) ∈ O := prod_mem (S := O.comap (algebraMap E K)) fun j _ => aux_sym_2833 j
      rw [d, map_mul]
      refine (mul_le_mul_right (hi j) _).trans ?_
      rw [← map_mul, (one i).1, ← map_mul, hs, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 e1)
  · rw [(one i).1, ← map_mul]
    exact aux_sym_2926 ν μ M _ δ aux_sym_1032 (fun O h => aux_sym_5212 O (mem_iUnion_of_mem ν h)) (hg _ (one i).2.1).1 hδ
end aux_sym_7646.K
