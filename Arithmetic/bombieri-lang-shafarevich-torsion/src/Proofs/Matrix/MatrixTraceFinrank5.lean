import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.Matrix.MatrixDetTraceLe6
import Proofs.Matrix.MatrixTraceFinrankEq
import Proofs.IntermediateField.IntermediateFieldMatrixLinearMapMem
set_option autoImplicit false

open aux_sym_3085.P.AuxNs3942 Matrix Module in
theorem aux_sym_3085.P.aux_sym_4051 (aux_sym_3592 : aux_sym_3085.algHomDef_233) (aux_sym_7266 : aux_sym_9716.auxDef_12990) (aux_sym_1716 : aux_sym_9716.auxDef_2683) (aux_sym_3763 : aux_sym_9716.auxDef_3040) (aux_sym_2241 : aux_sym_9716.matrixCardDef_7) (adj : aux_sym_9716.auxDef_3765)
    (nm : aux_sym_9716.AuxNs1720) : aux_sym_3085.AuxNs1962 := by
  intro h e W c ε θ aux_sym_5355 k fd lv y hy hl
  obtain ⟨a, rfl⟩ := eq_of_linear_map_lem_59 y hl
  rcases h with _ | n
  · rw [Subsingleton.elim (aux_decl_389 a) 0]
    exact zero_mem _
  obtain ⟨R, sc, hb⟩ := nm.2.2 n
  have q := (k.equivMap e.toRatAlgHom).toLinearEquiv
  have s : W ∈ aux_sym_9078.aux_sym_5808 (n + 1) := aux_sym_5355.sg
  have le : n + 1 ≤ 32 * (n + 1) ^ 2 := (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 31))
  have g := gen aux_sym_7266 aux_sym_1716 aux_sym_3763 aux_sym_2241 adj nm (R := R) ⟨sc.1, fun h' l => sc.2 h' (l.trans le)⟩ q.finiteDimensional
    (aux_sym_7916 aux_sym_5355 k fun s N n0 => (lv s N n0).imp fun U u =>
      ⟨u.1, fun a ha => (aux_sym_3592 _ e W c ε θ aux_sym_5355 k lv).2 s N U a n0 u.1 u.2.1 ha⟩) a (aux_lem_290 s hy)
  rw [← q.finrank_eq] at g
  have d0 : 0 < finrank ℚ k := finrank_pos
  have hC : aux_sym_9716.aux_sym_9569 99 R (finrank ℚ k) ≤ (2 * finrank ℚ k) ^ ack 7 (n + 1) :=
    (hb _ d0).trans (aux_sym_373 5 n _ (Nat.le_add_right 3 2) d0)
  generalize aux_sym_9716.aux_sym_9569 99 R (finrank ℚ k) = X at g hC
  generalize (2 * finrank ℚ k) ^ ack 7 (n + 1) = C at hC ⊢
  refine (AddSubgroup.closure_le (AddSubgroup.comap linearMapDef_58 (AddSubgroup.closure
    {y' | aux_sym_3085.AuxNs1704 W W C y' ∧ ∀ l ∈ aux_sym_1701.AuxStruct291 _, y' l ∈ aux_sym_1701.AuxStruct291 _}))).2
    (fun b hb => AddSubgroup.mem_comap.2 (AddSubgroup.subset_closure ⟨?_, aux_mem_lem_2737 b⟩)) g
  obtain ⟨N, hN⟩ := aux_decl_946 (aux_sym_9716.P.AuxNs3812.aux_eq_lem_14745 s) (complex_injective_lem s) matrix_complex_eq_lem_17 hb.1
  have pd := ((aux_sym_9078.aux_lem_18853 _).1 W s).2.2.1
  refine ⟨N, aux_sym_8430 s hb.1 hN fun x => (aux_sym_1413 pd (aux_eq_lem_9948 s hb.1) x).trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · have t := hb.2.trans (Nat.cast_le.2 hC)
    generalize J (Fin (n + 1)) ℤ * (bᵀ * -J (Fin (n + 1)) ℤ * b) = M at t
    have : (aux_sym_9716.aux_sym_364 ℝ M).trace = (M.trace : ℤ) := by simp only [trace, diag, map_apply, Int.cast_sum]
    rw [this]
    exact_mod_cast t
  · simpa using pd.posSemidef.dotProduct_mulVec_nonneg x
