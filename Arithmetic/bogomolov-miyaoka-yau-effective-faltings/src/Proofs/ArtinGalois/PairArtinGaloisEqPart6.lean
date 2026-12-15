import Proofs.MatrixLinear.MatrixLinearNs2408MatrixMatrix2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open Module IntermediateField MatrixLinearNs2408
open scoped NNReal

theorem artin_galois_eq_lem_9346 : IsArtinGaloisEqPred418 := by
  intro hA hG h_card_hyp_78 h_step_hyp_5954 h_step_hyp_17296 h_step_hyp_52250 h_step_hyp_36078 L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT hH
  have hM := hA.mean L Ω t hB
  have hD := hA.degree L Ω t hB (V × V') (Fin r → Ω) (Fin r → Ω)
  obtain ⟨h_inj_hyp_40, -⟩ := h_step_hyp_17296 L Ω t hB N σ V V' r j ν ν' e hT
  have h_eq_hyp_606 := h_step_hyp_52250 L Ω t hB N σ V V' r j ν ν' e hT
  have h_has_deriv_hyp_10 := h_step_hyp_36078 L Ω t hB N σ V V' r j ν ν' e hT
  obtain ⟨C, hC⟩ := convex_measure_eq_lem_4896 hT.ind
  obtain ⟨C', h_le_hyp_15100⟩ := convex_measure_eq_lem_4896 h_inj_hyp_40
  have hC' : ∀ a : Fin r → Ω, C' (∑ i, a i • j (e i)) = a := h_le_hyp_15100
  set f : V × V' →ₗ[Ω] (Fin r → Ω) := C ∘ₗ LinearMap.fst Ω V V' - C' ∘ₗ LinearMap.snd Ω V V' with hf
  have h_step_hyp_8354 : ∀ p, f p = C p.1 - C' p.2 := fun p => rfl
  have h_step_hyp_30336 : ∀ a : Fin r → Ω, ∑ i, a i • e i ∈ Submodule.span Ω (Set.range e) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_step_hyp_58852 : ∀ a : Fin r → Ω, ∑ i, a i • j (e i) ∈ Submodule.span Ω (Set.range (j ∘ e)) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_step_hyp_44744 : ∀ a : Fin r → Ω,
      ∑ i, a i • (e i, j (e i)) ∈ Submodule.span Ω (Set.range fun i => (e i, j (e i))) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_step_hyp_42604 : both Ω j e ⊓ LinearMap.ker f = Submodule.span Ω (Set.range fun i => (e i, j (e i))) := by
    apply le_antisymm
    · rintro p ⟨hp, hk⟩
      obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp hp
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h1
      obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h2
      simp only [Function.comp_apply] at ha'
      have hk' : f p = 0 := LinearMap.mem_ker.mp hk
      rw [h_step_hyp_8354, ← ha, ← ha', hC, hC', sub_eq_zero] at hk'
      have hp' : p = ∑ i, a i • (e i, j (e i)) := by
        rw [sum_eq_lem_346]
        exact Prod.ext ha.symm (by rw [hk', ha'])
      rw [hp']
      exact h_step_hyp_44744 a
    · intro p hp
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp
      rw [sum_eq_lem_346]
      refine Submodule.mem_inf.mpr ⟨Submodule.mem_prod.mpr ⟨h_step_hyp_30336 a, h_step_hyp_58852 a⟩, LinearMap.mem_ker.mpr ?_⟩
      rw [h_step_hyp_8354, hC, hC', sub_self]
  have h_step_hyp_52604 : Submodule.span Ω (Set.range fun i => (e i, j (e i))) ≤ both Ω j e := h_step_hyp_42604 ▸ inf_le_left
  refine ⟨?_, ?_⟩
  · have hsurj : (both Ω j e).map f = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine Submodule.mem_map.mpr ⟨(∑ i, y i • e i, 0),
        Submodule.mem_prod.mpr ⟨h_step_hyp_30336 y, Submodule.zero_mem _⟩, ?_⟩
      rw [h_step_hyp_8354, hC, map_zero, sub_zero]
    have prop_fld_2334 : (fun b => matrixLinearDef_900 (expDef_38 N σ b)) = IsMatrixLinearMemPred78 N σ := funext fun b => matrix_linear_lt_lem_272 b
    have hle := hD.map_le (matrixLinearDef_206 N σ j ν ν' e) (fun b x => matrixMatrixDef_2 b.1 x) f (both Ω j e)
      (fun b => expDef_38 N σ b) h_has_deriv_hyp_10.1 (by rw [hsurj]; exact matrix_linear_eq_lem_8202)
      (fun b => exp_sum_le_lem_22 b) (by rw [prop_fld_2334]; exact (h_card_hyp_78 L Ω t hB N).1 σ hT.core_arithmetic_exists_lem_1016)
      (fun b v core_arithmetic_eq_lem_15176 => matrix_linear_le_of_submodule_sum_lem hM hG hT hH hC hC' b (h_eq_hyp_606 b).1 v core_arithmetic_eq_lem_15176)
    rw [hsurj, matrix_linear_eq_zero_lem_34 hA hB, finrank_top, Module.finrank_fin_fun, h_step_hyp_42604, prop_fld_2334, h_has_deriv_hyp_10.2.1] at hle
    linarith
  · intro W' hW'
    have h_step_hyp_44912 : W' ≤ both Ω j e := hW'.trans h_step_hyp_52604
    have h_eq_hyp_4572 := (h_step_hyp_5954 L Ω t hB (V × V') (matrixLinearDef_206 N σ j ν ν' e) W' (hD.sub _ _ _ h_has_deriv_hyp_10.1 h_step_hyp_44912)).2.2.1 0 ?_
    · simpa using h_eq_hyp_4572
    intro v core_arithmetic_eq_lem_15176 coeff_ne_zero_of_val_lem
    have hvb := h_step_hyp_44912 core_arithmetic_eq_lem_15176
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hW' core_arithmetic_eq_lem_15176)
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
      by_contra hc
      apply coeff_ne_zero_of_val_lem
      simp [not_exists] at hc
      simp [hc]
    have h_step_hyp_45128 := (hD.line (matrixLinearDef_206 N σ j ν ν' e) (both Ω j e) _ h_has_deriv_hyp_10.1 hvb coeff_ne_zero_of_val_lem).1
    have mvpoly_poly_tot_deg_le_lem_206 := hM.product (a k) hk
    refine (hM.val_fld_2324.mono hM.both h_step_hyp_45128 mvpoly_poly_tot_deg_le_lem_206.1 fun b => ?_).trans_eq mvpoly_poly_tot_deg_le_lem_206.2
    refine log_sum_prod_ne_zero_lem (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hk)) ?_
    calc b.1 (a k) ≤ ν b (∑ l, a l • e l) := hH b a k
      _ = ν b (∑ i, a i • (e i, j (e i))).1 := by rw [sum_eq_lem_346]
      _ ≤ ν b (∑ i, a i • (e i, j (e i))).1 ⊔ ν' b (∑ i, a i • (e i, j (e i))).2 := le_sup_left
      _ ≤ matrixLinearDef_206 N σ j ν ν' e b (∑ i, a i • (e i, j (e i))) := ((h_eq_hyp_606 b).2.2.2 _ hvb).1

end Arithmetic2.CoreArithmeticNs3662.Pair
