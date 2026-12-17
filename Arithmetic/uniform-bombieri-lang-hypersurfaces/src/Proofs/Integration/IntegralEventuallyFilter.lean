import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

theorem aux_lem_9847 : auxDef_3837 := by
  intro h_step_12630 aux_sym_2434 aux_sym_5437 limit
  obtain ⟨c, hc⟩ := aux_sym_5437
  refine ⟨c, ?_⟩
  intro n Y _ _ C a Δ φ f M hC hbase h_step_51029 hanti hf hM
  obtain ⟨B, h_step_9834, h_step_24756, hB⟩ := aux_sym_2434 (n + 1) Δ
  have hloc : ∀ k, ∃ F, (C.aux_decl_105 (B k)).aux_sym_8435 F ∧
      (∀ x, C.p x ∈ B k → aux_sym_3447 a (C.p x) = 0 → F x = f x) ∧
      ∫⁻ x in C.p ⁻¹' B k, wt F (φ k + 2 • C.α) x ∂C.μ ≤
        c * ENNReal.ofReal (1 + AuxNs5459.aux_sym_1914 a) * M := fun k =>
    hc n Y C a (B k) (φ k) f M hC (hB k).1 (hB k).2.1 (by rw [hbase]; exact (hB k).2.2)
      (h_step_51029 k) hf (hM k)
  choose F h_step_7540 h_step_47360 h_step_30909 using hloc
  have h_step_41252 := h_step_12630.germ (n + 1) Y C hC
  have h_step_49721 : Continuous C.α := by
    have hp : Continuous C.p := hC.cont
    refine Continuous.log (by unfold AuxNs5459.aux_sym_1914; fun_prop) (fun x => ?_)
    have : 0 ≤ AuxNs5459.aux_sym_1914 (C.p x) :=
      Finset.sum_nonneg (fun i _ => sq_nonneg ‖C.p x i‖)
    linarith
  have hcont : ∀ k, ContinuousOn (φ k + 2 • C.α) C.aux_sym_94 := fun k =>
    ((h_step_41252.smooth ℝ (φ k) (h_step_51029 k).1).1).add (h_step_49721.const_smul 2).continuousOn
  have h_step_1084 : c * ENNReal.ofReal (1 + AuxNs5459.aux_sym_1914 a) * (M : ENNReal) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp)) (by simp)
  obtain ⟨G, ν, hν, hG, hlim, hint⟩ := limit (n + 1) Y C B (fun k => φ k + 2 • C.α) F
    (c * ENNReal.ofReal (1 + AuxNs5459.aux_sym_1914 a) * M) hC h_step_9834 (fun k => (hB k).1.1)
    (h_step_24756.trans hbase.symm) hcont (fun i j hij => add_le_add (hanti hij) le_rfl) h_step_1084
    (fun k => ⟨h_step_7540 k, h_step_30909 k⟩)
  refine ⟨G, hG, ?_, hint⟩
  intro x hx h0
  have hx' : C.p x ∈ ⋃ k, B k := by rw [h_step_24756, ← hbase]; exact hx
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 hx'
  have aux_sym_398 : ∀ᶠ j in Filter.atTop, f x = F (ν j) x := by
    filter_upwards [Filter.eventually_ge_atTop k₀] with j hj
    exact (h_step_47360 (ν j) x (h_step_9834 (hj.trans (hν.id_le j)) hk₀) h0).symm
  exact tendsto_nhds_unique (hlim x hx) (tendsto_const_nhds.congr' aux_sym_398)

end aux_sym_5167.aux_sym_7962.AuxNs289
