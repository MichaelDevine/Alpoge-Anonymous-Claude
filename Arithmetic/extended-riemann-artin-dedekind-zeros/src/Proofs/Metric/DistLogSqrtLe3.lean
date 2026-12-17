module

public import Proofs.General.ExpLogNnrealDefs5
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Measure.MeasureZmodLogLe10
public import Proofs.General.Nnreal43

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs819

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

open Classical

theorem log_sqrt_le_lem_48 : ∀ (ce c : ℕ)  (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ → aux_sym_2427) (D R o e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ) (ν : ℝ),
    AuxNs327 ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ aux_sym_10453 h_step_45206 em →
    ∀ s : ZmodSqrtNnrealStruct w sc h η σ (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ aux_sym_10453
      h_step_45206 em, aux_sym_1607 s.y ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) := by
  intro ce c Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ _ k₀ a b D R o e U δ δ₁ aux_sym_10453 h_step_45206 em ν H s
  have aux_sym_9572 : 1 ≤ sc.T := (one_le_pow₀ (by linarith [H.step.ge] : (1 : ℝ) ≤ Θ)).trans H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (pow_pos (by linarith) c) H.aux_sym_4392.fld_2143
  have hmn : m ≤ sc.n := by
    have hm := H.aux_sym_2600
    rw [← H.n_eq] at hm
    exact_mod_cast hm
  have h_step_21851 : η ≤ 1 / 50 := H.fld_1681.trans (by norm_num)
  have hpos : (0 : ℝ) ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) := by positivity
  unfold aux_sym_1607
  split_ifs with hX
  · set X := hX.choose with h_step_47152
    have h_step_45997 : AuxNs2909 X := hX.choose_spec
    obtain ⟨h_step_49150, h_step_44586, hgm, hgr, h_step_42453⟩ := s.aux_sym_3679
    have hd := h_step_42453 X h_step_45997
    have h1 : AuxNs2909 fun o => (X o).1 :=
      aux_sym_1069.aux_sym_9113 (E := fun o => (X o).1) (E' := fun o => (X o).2) h_step_45997
    have h2 : AuxNs2909 fun o => (X o).2 :=
      aux_sym_1069.aux_sym_10511 (E := fun o => (X o).1) (E' := fun o => (X o).2) h_step_45997
    have nm := MeasureZmodNs34.card_le_of_zmod_lem_4 aux_sym_9572 hh H.fld_2681 h_step_21851 hmn
      (fun α => aux_sym_10207.AuxNs259.aux_sym_6797.AuxNs1891.of_nnreal_lem_390 (H.aux_sym_2448 α) _) h_step_49150 hgm _ h1
    have aux_sym_10648 := MeasureZmodNs34.card_le_of_zmod_lem_4 aux_sym_9572 hh H.fld_2681 h_step_21851 hmn
      (fun α => aux_sym_10207.AuxNs259.aux_sym_6797.AuxNs1891.of_nnreal_lem_169 (H.aux_sym_2448 α) _) h_step_44586 hgr _ h2
    have aux_sym_903 : aux_sym_2804 ((AuxStruct302.box (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (h_step_44586 α).toAuxStruct302)).Y X) ≤
        Real.sqrt ((m + 1) * Fintype.card σ) + Real.sqrt ((m + 1) * Fintype.card σ) := by
      have hb := aux_sym_10020.dist_lem_19 ((AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302).Y fun o => (X o).1)
        ((AuxStruct302.aux_decl_151 fun α => (h_step_44586 α).toAuxStruct302).Y fun o => (X o).2) 0 0
      rw [aux_sym_10020.aux_sym_4274] at hb
      exact hb.trans (add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt nm))
        ((le_abs_self _).trans (Real.abs_le_sqrt aux_sym_10648)))
    have hsq : Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
    have he : e * Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
      have h0 := H.aux_sym_2272
      have h_step_51736 := H.aux_sym_3324
      calc e * Real.sqrt (Fintype.card σ) ≤ 1 * Real.sqrt (Fintype.card σ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hsq
    have h_step_35581 := dist_triangle (s.y.Y X)
      ((AuxStruct302.box (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (h_step_44586 α).toAuxStruct302)).Y X) 0
    change aux_sym_2804 (s.y.Y X) ≤ _
    have hn : aux_sym_2804 (s.y.Y X) = dist (s.y.Y X) 0 := rfl
    have hn' : aux_sym_2804 ((AuxStruct302.box (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (h_step_44586 α).toAuxStruct302)).Y X) =
        dist ((AuxStruct302.box (AuxStruct302.aux_decl_151 fun α => (h_step_49150 α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (h_step_44586 α).toAuxStruct302)).Y X) 0 := rfl
    linarith
  · exact hpos

end aux_sym_10207.AuxNs259.AuxNs819
