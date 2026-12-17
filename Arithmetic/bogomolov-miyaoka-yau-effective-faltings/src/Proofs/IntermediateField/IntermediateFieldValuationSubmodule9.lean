import Proofs.IntermediateField.IntermediateFieldValuationMatrix2

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair

open Module IntermediateField IntermediateFieldValuationNs57
open scoped NNReal

theorem aux_lem_29581 : auxDef_2755 := by
  intro hA hG h_step_24630 h_step_5210 h_step_15261 h_step_46249 h_step_31820 L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT hH
  have hM := hA.mean L Ω t hB
  have hD := hA.degree L Ω t hB (V × V') (Fin r → Ω) (Fin r → Ω)
  obtain ⟨h_step_5858, -⟩ := h_step_15261 L Ω t hB N σ V V' r j ν ν' e hT
  have h_step_3680 := h_step_46249 L Ω t hB N σ V V' r j ν ν' e hT
  have h_step_46039 := h_step_31820 L Ω t hB N σ V V' r j ν ν' e hT
  obtain ⟨C, hC⟩ := aux_sym_7249 hT.ind
  obtain ⟨C', h_step_54855⟩ := aux_sym_7249 h_step_5858
  have hC' : ∀ a : Fin r → Ω, C' (∑ i, a i • j (e i)) = a := h_step_54855
  set f : V × V' →ₗ[Ω] (Fin r → Ω) := C ∘ₗ LinearMap.fst Ω V V' - C' ∘ₗ LinearMap.snd Ω V V' with hf
  have h_step_7342 : ∀ p, f p = C p.1 - C' p.2 := fun p => rfl
  have h_step_26774 : ∀ a : Fin r → Ω, ∑ i, a i • e i ∈ Submodule.span Ω (Set.range e) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_step_52093 : ∀ a : Fin r → Ω, ∑ i, a i • j (e i) ∈ Submodule.span Ω (Set.range (j ∘ e)) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_step_39502 : ∀ a : Fin r → Ω,
      ∑ i, a i • (e i, j (e i)) ∈ Submodule.span Ω (Set.range fun i => (e i, j (e i))) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_step_37608 : both Ω j e ⊓ LinearMap.ker f = Submodule.span Ω (Set.range fun i => (e i, j (e i))) := by
    apply le_antisymm
    · rintro p ⟨hp, hk⟩
      obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp hp
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h1
      obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h2
      simp only [Function.comp_apply] at ha'
      have hk' : f p = 0 := LinearMap.mem_ker.mp hk
      rw [h_step_7342, ← ha, ← ha', hC, hC', sub_eq_zero] at hk'
      have hp' : p = ∑ i, a i • (e i, j (e i)) := by
        rw [sum_eq_lem_100]
        exact Prod.ext ha.symm (by rw [hk', ha'])
      rw [hp']
      exact h_step_39502 a
    · intro p hp
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp
      rw [sum_eq_lem_100]
      refine Submodule.mem_inf.mpr ⟨Submodule.mem_prod.mpr ⟨h_step_26774 a, h_step_52093 a⟩, LinearMap.mem_ker.mpr ?_⟩
      rw [h_step_7342, hC, hC', sub_self]
  have h_step_46571 : Submodule.span Ω (Set.range fun i => (e i, j (e i))) ≤ both Ω j e := h_step_37608 ▸ inf_le_left
  refine ⟨?_, ?_⟩
  · have hsurj : (both Ω j e).map f = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine Submodule.mem_map.mpr ⟨(∑ i, y i • e i, 0),
        Submodule.mem_prod.mpr ⟨h_step_26774 y, Submodule.zero_mem _⟩, ?_⟩
      rw [h_step_7342, hC, map_zero, sub_zero]
    have aux_sym_10702 : (fun b => aux_sym_6360 (expNnrealDef_5 N σ b)) = auxDef_11864 N σ := funext fun b => aux_eq_lem_9786 b
    have hle := hD.map_le (aux_sym_1470 N σ j ν ν' e) (fun b x => aux_sym_109 b.1 x) f (both Ω j e)
      (fun b => expNnrealDef_5 N σ b) h_step_46039.1 (by rw [hsurj]; exact aux_lem_19394)
      (fun b => aux_lt_lem_664 b) (by rw [aux_sym_10702]; exact (h_step_24630 L Ω t hB N).1 σ hT.aux_sym_8187)
      (fun b v aux_sym_6589 => linear_map_le_of_submodule_sum_lem hM hG hT hH hC hC' b (h_step_3680 b).1 v aux_sym_6589)
    rw [hsurj, aux_eq_zero_lem_70 hA hB, finrank_top, Module.finrank_fin_fun, h_step_37608, aux_sym_10702, h_step_46039.2.1] at hle
    linarith
  · intro W' hW'
    have h_step_39649 : W' ≤ both Ω j e := hW'.trans h_step_46571
    have h_step_26491 := (h_step_5210 L Ω t hB (V × V') (aux_sym_1470 N σ j ν ν' e) W' (hD.sub _ _ _ h_step_46039.1 h_step_39649)).2.2.1 0 ?_
    · simpa using h_step_26491
    intro v aux_sym_6589 aux_sym_8036
    have hvb := h_step_39649 aux_sym_6589
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hW' aux_sym_6589)
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
      by_contra hc
      apply aux_sym_8036
      simp [not_exists] at hc
      simp [hc]
    have h_step_39849 := (hD.line (aux_sym_1470 N σ j ν ν' e) (both Ω j e) _ h_step_46039.1 hvb aux_sym_8036).1
    have aux_sym_8200 := hM.product (a k) hk
    refine (hM.fld_1035.mono hM.both h_step_39849 aux_sym_8200.1 fun b => ?_).trans_eq aux_sym_8200.2
    refine aux_sym_6850 (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hk)) ?_
    calc b.1 (a k) ≤ ν b (∑ l, a l • e l) := hH b a k
      _ = ν b (∑ i, a i • (e i, j (e i))).1 := by rw [sum_eq_lem_100]
      _ ≤ ν b (∑ i, a i • (e i, j (e i))).1 ⊔ ν' b (∑ i, a i • (e i, j (e i))).2 := le_sup_left
      _ ≤ aux_sym_1470 N σ j ν ν' e b (∑ i, a i • (e i, j (e i))) := ((h_step_3680 b).2.2.2 _ hvb).1

end aux_sym_5167.AuxNs6291.Pair
