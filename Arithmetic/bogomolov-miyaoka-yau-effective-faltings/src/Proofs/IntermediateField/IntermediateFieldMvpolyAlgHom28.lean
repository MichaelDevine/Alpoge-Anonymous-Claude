import Proofs.IntermediateField.IntermediateFieldFinrankLinIndepEq

namespace aux_sym_5167.aux_sym_7037
open AuxNs6291 IntermediateField AuxNs916

theorem aux_sym_7751 : auxDef_1625 := by
  intro L hP k K _ _ _ _ z G n htop hG aux_sym_8921 h0
  have hPl := hP k K
  have hz : z = ![z 0, z 1] := by funext i; fin_cases i <;> rfl
  have hr : Set.range z = {z 0, z 1} := by
    ext a; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
  have h_step_36036 : adjoin k ({z 0, z 1} : Set K) = ⊤ := hr ▸ htop
  have h_step_39014 : adjoin k ({z 1, z 0} : Set K) = ⊤ := by rw [Set.pair_comm]; exact h_step_36036
  have aux_sym_3145 : MvPolynomial.aeval ![z 0, z 1] G = 0 := by rw [← hz]; exact h0
  let G' := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) G
  have h_step_42554 : MvPolynomial.aeval ![z 1, z 0] G' = 0 := by
    rw [MvPolynomial.aeval_rename]
    have e : (![z 1, z 0] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = z := by
      funext i; fin_cases i <;> simp
    rw [e]; exact h0
  have hG' : G' ≠ 0 := fun h => hG (MvPolynomial.rename_injective _ (Equiv.injective _)
    (by rw [show MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) G = G' from rfl, h, map_zero]))
  have h_step_13311 : G'.totalDegree ≤ n := (MvPolynomial.totalDegree_rename_le _ _).trans aux_sym_8921
  have pb : ∀ x y : K, adjoin k ({x, y} : Set K) = ⊤ → ∀ H : MvPolynomial (Fin 2) k, H ≠ 0 →
      H.totalDegree ≤ n → MvPolynomial.aeval ![x, y] H = 0 → aux_sym_7568 k x ≤ n := by
    intro x y hxy H hH hd h
    by_cases hc : ∀ c : k, x ≠ algebraMap k K c
    · rw [(hPl.rank x hc).1]; exact aux_lem_550 L hc hxy H hH n hd h
    · push_neg at hc
      obtain ⟨c, rfl⟩ := hc
      rw [hPl.const]; exact Nat.zero_le _
  have hex : ∃ j, ∀ c : k, z j ≠ algebraMap k K c := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨x0, hx0, _⟩ := (inferInstance : AuxNs699 k K).aux_sym_1031
    have hle : adjoin k (Set.range z) ≤ ⊥ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := hcon j
      rw [hc]; exact IntermediateField.algebraMap_mem _ c
    rw [htop] at hle
    have : x0 ∈ (⊥ : IntermediateField k K) :=
      hle (show x0 ∈ (⊤ : IntermediateField k K) from IntermediateField.mem_top)
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp this
    exact hx0 (hc ▸ isAlgebraic_algebraMap c)
  refine ⟨fun j => ?_, ?_, hex⟩
  · fin_cases j
    · exact pb _ _ h_step_36036 G hG aux_sym_8921 aux_sym_3145
    · exact pb _ _ h_step_39014 G' hG' h_step_13311 h_step_42554
  · obtain ⟨j, hj⟩ := hex
    fin_cases j
    · exact aux_le_lem_6016 L hP hj h_step_36036 n (aux_lem_550 L hj h_step_36036 G hG n aux_sym_8921 aux_sym_3145)
        (pb _ _ h_step_39014 G' hG' h_step_13311 h_step_42554)
    · exact aux_le_lem_6016 L hP hj h_step_39014 n (aux_lem_550 L hj h_step_39014 G' hG' n h_step_13311 h_step_42554)
        (pb _ _ h_step_36036 G hG aux_sym_8921 aux_sym_3145)

end aux_sym_5167.aux_sym_7037
