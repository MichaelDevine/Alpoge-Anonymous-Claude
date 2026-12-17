import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly11
import Proofs.LinearMap.LinearMapSubgroupComplexEq

namespace AuxNs4304

open AuxNs2092.K

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : aux_sym_280 g k C Γ}

theorem aux_sym_280.aux_eq_lem_16128 {l : V (Fin g)} (hl : X.map l = 0) (t : V (Fin g)) :
    aux_sym_79 1 (16 • l) (aux_sym_79 1 t (aux_sym_4578 X.Ω)) = ex (2 * sym ((16 : ℝ) • t) l) • aux_sym_79 1 t (aux_sym_4578 X.Ω) := by
  conv_rhs => rw [← (aux_sym_280.aux_lem_26013 (X := X)).2 l hl]
  rw [eq_of_complex_lem_1000, eq_of_complex_lem_1000, add_comm, aux_sym_6445.aux_eq_lem_2536 _ t, aux_eq_lem_1436, aux_sym_6445.aux_eq_lem_6377, smul_smul, ← aux_sym_6445.aux_lem_32162]
  congr 2
  push_cast
  ring

theorem aux_lem_12097 : submoduleComplexDef_5 := by
  classical
  intro g k C _ Γ X F hF
  have key (s : Finset (aux_sym_6119 (Fin g) (16 * k))) : ∀ c : _ → ℂ, F = ∑ b, c b • aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 X.Ω) →
      (∀ b ∉ s, c b ≠ 0 → AuxNs1177 X.map.ker ((16 : ℝ) • aux_sym_283 b)) → F ∈ Submodule.span ℂ (Set.range X.aux_decl_183) := by
    induction s using Finset.induction with
    | empty =>
      refine fun c e hc => e ▸ sum_mem fun b _ => ?_
      rcases eq_or_ne (c b) 0 with h | h
      · simp [h]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ite_eq_left (hc b (by simp) h)⟩)
    | insert a s _ ih =>
      intro c e hc
      by_cases ha : AuxNs1177 X.map.ker ((16 : ℝ) • aux_sym_283 a)
      · exact ih c e fun b hb h => (eq_or_ne b a).elim (· ▸ ha) fun n => hc b (by simp [n, hb]) h
      obtain ⟨l, hl, ne⟩ : ∃ l, X.map l = 0 ∧ 1 - ex (2 * sym ((16 : ℝ) • aux_sym_283 a) l) ≠ 0 := by
        by_contra! h
        refine ha fun l hl => (Complex.exp_eq_one_iff.1 (sub_eq_zero.1 (h l hl)).symm).imp fun n hn => ?_
        exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
          (show _ * (sym ((16 : ℝ) • aux_sym_283 a) l : ℂ) = _ * (n : ℂ) by linear_combination hn)
      refine ih (fun b => (1 - ex (2 * sym ((16 : ℝ) • aux_sym_283 a) l))⁻¹ * (c b *
        (ex (2 * sym ((16 : ℝ) • aux_sym_283 b) l) - ex (2 * sym ((16 : ℝ) • aux_sym_283 a) l)))) ?_ fun b hb h => hc b ?_ ?_
      · have e' := hF.2 l hl
        conv_lhs at e' => rw [e, aux_sym_6445.aux_lem_25693]
        simp only [aux_sym_6445.aux_eq_lem_401, aux_sym_280.aux_eq_lem_16128 hl] at e'
        simp only [mul_smul, ← Finset.smul_sum, sub_smul, smul_sub, Finset.sum_sub_distrib, e',
          smul_comm (c _) (ex (2 * sym ((16 : ℝ) • aux_sym_283 a) l)), ← e]
        rw [← smul_sub, eq_inv_smul_iff₀ ne, sub_smul, one_smul]
      · exact fun m => (Finset.mem_insert.1 m).elim (fun n => h (by simp [n])) hb
      · exact fun z => h (by simp [z])
  obtain ⟨c, e⟩ := X.aux_sym_5808.aux_decl_369 (m := 16 * k) ⟨8 * k, by ring⟩ (mul_ne_zero (by norm_num) X.ne_zero) hF.1
    (by simpa using hF.aux_lem_157.period)
  exact key Finset.univ c e fun b hb => absurd (Finset.mem_univ b) hb

end AuxNs4304
