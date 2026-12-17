import Proofs.NumberField.NumberFieldMatrixFinrankExists
import Proofs.NumberField.NumberFieldMatrixFinrankNeZero2
import Proofs.NumberField.NumberFieldPolyMatrixNeZero4

namespace AuxNs4304

open Matrix NumberField Module AuxNs5712 AuxNs1944 aux_sym_4240 aux_sym_4240.aux_sym_7528 aux_sym_9917

theorem of_matrix_complex_lem_60 {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) : AuxNs5164 Ω Ω 1 :=
  ⟨1, le_rfl, fun _ => 1, fun _ => 1, fun _ => by simp, by simp⟩

theorem aux_lem_5153 (h : computableListDef_6) : complexComputableFinsetDef_2 := fun b => by
  classical
  obtain ⟨H, _, hH, -, h⟩ := h b
  obtain ⟨Q, hQ, q⟩ := aux_sym_1165
  obtain ⟨M, M₀, h_step_21241, level⟩ : ∃ M ≠ 0, 8 ∣ M ∧ ∀ g ≤ b, auxDef_8533 g ∣ M :=
    ⟨8 * ∏ g ∈ Finset.Iic b, auxDef_8533 g, by unfold auxDef_8533; positivity, dvd_mul_right _ _,
      fun g l => (Finset.dvd_prod_of_mem _ (Finset.mem_Iic.2 l)).mul_left _⟩
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((listDef_27 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, AuxNs1944.aux_sym_7783.computable_sum_of_list_lem_4 (AuxNs1944.aux_sym_7783.map computable_lem_819 (AuxNs1944.aux_sym_7783.aux_decl_250 .snd)), fun _ => rfl⟩
  have := computable_lem_25
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧
      ∀ n, auxDef_6245 (b + M + (H n).factorial) + H n + (b + b + 1 + M) = Y n := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => (W (3 ^ (Q (Y n) + Y n)) + 1) ^ (M ^ b * M ^ b * (M ^ b * M ^ b)) * 2 ^ (H n).factorial ^ (b + b),
    by fun_prop, fun n => ?_⟩
  have k₀ := (H n).factorial_ne_zero
  choose S c m using fun g l => number_field_matrix_le_lem_8 M₀ h_step_21241 (level g l) (3 ^ (Q (Y n) + Y n))
  choose T c' m' using fun g => complex_finset_le_of_matrix_lem (g := g) k₀
  refine ⟨fun g => if l : g ≤ b then (S g l).biUnion (T g) else ∅, fun g => ?_,
    fun K _ A σ U t u hb hA hK good x => ?_⟩
  · beta_reduce
    split_ifs with l
    · have := M₀.bot_lt
      have := k₀.bot_lt
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun Ω _ => c' g Ω).trans (Nat.mul_le_mul ((w _ ▸ c g l).trans
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) ?_)))
        (Nat.pow_le_pow_right two_pos ?_)) <;> gcongr <;> assumption
    · exact Nat.zero_le _
  obtain ⟨Ω, N, h_step_54887, hN, ker, exp, low, -⟩ := h n K A σ U t u hb hA hK good x
  obtain ⟨P, out, -⟩ := aux_lem_15662 K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := aux_lem_8347 (A := aux_sym_3836 A) (g := SchemeGaloisNs.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_54887 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := number_field_finrank_le_of_matrix_lem_2 (n := b + M + (H n).factorial) (hb.trans (by omega))
    (by omega) M₀ (by omega) h_step_21241 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.aux_decl_215 k₀ r)
    (by omega) k₀ le_add_self fun _ => B.aux_sym_4565 k₀ r
  rw [← eq] at ker exp low
  replace deg : finrank ℚ L ≤ Y n := y n ▸ le_add_right (le_add_right (le_add_right deg))
  obtain ⟨Ω, mem, φ, hφ⟩ := m _ hA L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (aux_le_lem_8027 ((q _ _ 1 M (Y n) L z _ (y n ▸ le_add_left (by omega)) one_ne_zero M₀ deg z.aux_sym_5808
      (low.mono (y n ▸ le_add_right le_add_self)) (of_matrix_complex_lem_60 _)).trans (Nat.cast_le.2 le_self_add)))
  let ψ := φ.symm.trans (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit))
  simp only [hA, dite_true]
  refine ⟨u.ker.comap ψ.toLinearMap.toAddMonoidHom, Finset.mem_biUnion.2 ⟨Ω, mem, m' _ _ _ (fun v o => ?_)
    fun v o => ?_⟩, ψ.symm, fun v => iff_of_eq (congrArg (· ∈ u.ker) (ψ.apply_symm_apply v))⟩
  · exact φ.apply_symm_apply v ▸ (hφ _).2 (ker _ o)
  · rw [AddSubgroup.mem_comap, map_nsmul]
    exact exp _ ((hφ _).1 ((φ.apply_symm_apply v).symm ▸ o))

end AuxNs4304
