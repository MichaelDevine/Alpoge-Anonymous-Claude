import Proofs.Topology.ZmodPrimeFilter12

noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem aux_lem_31662 : auxDef_4877 := by
  intro K n s _ _ w p
  have ok := w.ok
  have ht : (10 : ℝ) ^ 6 ≤ aux_sym_5167.aux_sym_2357.aux_decl_268 s := (aux_sym_5167.aux_sym_2357.aux_le_lem_720 le_rfl).trans ok.1
  have aux_sym_3877 : aux_sym_5167.aux_sym_2357.aux_decl_268 s ≤ s.lam := by
    simpa using ok.aux_le_lem_3895 (a := 1) (by have := w.exponent; omega)
  have h_step_17263 : s.lam ≤ s.J := by simpa using ok.aux_sym_501 (a := 1) (by have := K.fld_299; omega)
  have aux_sym_5952 : 2 ≤ s.J := by linarith
  have h_step_45018 : 2 * s.J ≤ s.J ^ 10 := by
    have : s.J ≤ s.J ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) := p.2.1
  have h0 : 0 < aux_sym_5167.aux_sym_2357.aux_decl_268 s := by linarith
  refine ⟨⟨?_, by rw [aux_sym_5167.aux_sym_2357.aux_sym_36]; positivity, ?_, by linarith, by linarith⟩, rfl, ht,
    (aux_sym_5167.aux_sym_2357.aux_le_lem_3223 (n : ℝ)).trans ok.1, ok.aux_le_lem_3895 w.exponent⟩
  · exact_mod_cast (show (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) by linarith)
  · rw [aux_sym_5167.aux_sym_2357.aux_sym_36, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith

end aux_sym_5167.E.AuxNs6720
