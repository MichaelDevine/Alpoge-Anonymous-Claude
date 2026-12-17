import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixLe
import Proofs.Measure.MeasureMvpolyMatrix21

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 Module MvPolynomial IntermediateField

open private aux_lem_15065 from Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyIff3

variable {g M : ℕ}

theorem aux_lem_13349 (hM : 0 < M) (h₄ : 4 ∣ M) : numberFieldMvpolyMatrixDef_49 g M hM (auxDef_5372 g M) := by
  intro Ω h_step_54887 L _ _ i y hy F _ _ ρ hρ L'' _ _ K'' _ _ _ _ _ _ a top free
  obtain ⟨t, ht⟩ : ∃ t, t = ((g + 1) * M ^ 2) ^ g := ⟨_, rfl⟩
  have hk : (g + 1) * t ≠ 0 := by rw [ht]; positivity
  obtain ⟨L', _, _, _, z, rfl, rfl, d⟩ := number_field_finrank_le_of_matrix_lem hM.ne' h₄ hk Ω h_step_54887 L i y hy
  have := of_ring_hom_complex_lem_56 (M := M) z.i h_step_54887
  obtain ⟨K', _, _, π, ker⟩ := aux_lem_15065 (L := L') (mvpolyMatrixIdealDef_10 L' z.i z.Ω M)
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := .of_algebraMap_eq' rfl
  let o : aux_sym_10374 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨φ, hφ⟩ := alg_hom_eq_of_mvpoly_ring_hom_lem_2 ρ ((π.restrictScalars L).comp (mapAlgHom (Algebra.ofId L L')))
    (hρ.trans (Ideal.ext fun G => by
      rw [RingHom.mem_ker (f := AlgHom.comp _ _), AlgHom.comp_apply, AlgHom.restrictScalars_apply, ker,
        mvpolyMatrixIdealDef_10, mvpolyMatrixIdealDef_10, RingHom.mem_ker, RingHom.mem_ker, coe_eval₂Hom, coe_eval₂Hom,
        mapAlgHom_apply, eval₂_map]
      rfl)) o
  have ρ₀ : ρ (X o) ≠ 0 := fun e => of_ring_hom_complex_lem_62 _ h_step_54887 o (hρ.le e)
  have π₀ : π (X o) ≠ 0 := mt (ker _).1 (of_ring_hom_complex_lem_62 _ h_step_54887 o)
  let _ : Algebra (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' := φ.toAlgebra
  have : IsScalarTower L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' := .of_algebraMap_eq fun c => (φ.commutes c).symm
  refine (finrank_le_of_submodule_lem_3 (L := L) (L' := L') (K' := K') (t := t) (o := o)
    (x := fun c => (⟨_, subset_adjoin _ _ ⟨c, rfl⟩⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) ?_ (Subtype.ext (div_self ρ₀)) ?_
    L'' K'' (u := fun j => mvpolyAlgHomSumDef hM ρ (a j)) (fun _ => rfl) top free).imp_right fun h => h.trans ?_
  · refine lift_injective _ ?_
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  · obtain ⟨κ, s, hs, span, ind⟩ := exists_linearIndependent' L' fun f : Fin ((g + 1) * t) → aux_sym_10374 g M =>
      ∏ j, algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' ⟨_, subset_adjoin _ _ ⟨f j, rfl⟩⟩
    let _ := Fintype.ofInjective s hs
    rw [← span, finrank_span_eq_card ind]
    refine lt_of_le_of_lt (not_lt.1 fun h => ?_) (Nat.pow_lt_pow_left t.lt_succ_self g.succ_ne_zero)
    obtain ⟨c, c₀, hc⟩ := sum_ne_zero_of_number_field_mvpoly_lem z hM.ne' (even_iff_two_dvd.2 (.trans (by decide) h₄)) hk
      (G := fun b => ∏ j, X (s b j)) (fun b => by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X L' (s b j))
      (h.trans_eq' (by rw [mul_right_comm, mul_pow, ← ht, pow_succ']))
    refine c₀ (funext (Fintype.linearIndependent_iff.1 ind c ?_))
    have e := congrArg (· / π (X o) ^ ((g + 1) * t)) ((ker _).2 hc)
    simp only [map_sum, map_smul, map_prod, zero_div, Finset.sum_div, smul_div_assoc] at e
    refine .trans (Finset.sum_congr rfl fun b _ => congrArg _ ?_) e
    rw [← Fin.prod_const, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => (hφ _).trans (by simp)
  · rw [auxDef_5372, ← ht, show Fintype.card (aux_sym_10374 g M) = M ^ (2 * g) by simp [two_mul, pow_add]]
    exact Nat.mul_le_mul_right _ d

theorem computable_lem_235 : Computable₂ auxDef_5372 := by
  have level : Computable fun x : ℕ × ℕ => auxDef_7278 x.1 x.2 := by
    unfold auxDef_7278
    fun_prop
  have base : Computable fun x : ℕ × ℕ => ((x.1 + 1) * x.2 ^ 2) ^ x.1 := by fun_prop
  have card : Computable fun x : ℕ × ℕ => x.2 ^ (2 * x.1) := by fun_prop
  have index := Computable.fst.pair (aux_sym_9224.aux_sym_7783.mul Computable.snd (aux_sym_9224.aux_sym_7783.mul (aux_sym_9224.aux_sym_7783.aux_decl_289 Computable.fst) base))
  have power := aux_sym_9224.aux_sym_7783.pow base card
  have product := aux_sym_9224.aux_sym_7783.mul (aux_sym_9224.aux_sym_7783.comp level index) power
  exact product

end AuxNs4304
