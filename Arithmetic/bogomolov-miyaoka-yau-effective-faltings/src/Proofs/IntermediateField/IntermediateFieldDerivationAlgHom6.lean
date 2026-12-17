import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly102

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs96

open AuxNs6291 IntermediateField Filter

namespace IntermediateFieldDerivationNs58

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def intermediateFieldDef_47 (D : Derivation k K K) : IntermediateField k K where
  carrier := {a | D a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' c := D.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz_inv, ha, smul_zero]

def auxDef_13346 (hL : AuxNs2638) [AuxNs699 k K] (x : K) (hx : ∀ c : k, x ≠ algebraMap k K c) : Frame k K :=
  ⟨x, Classical.choose (hL.aux_sym_4124 k K x hx), Classical.choose_spec (hL.aux_sym_4124 k K x hx)⟩

theorem aux_nonempty_lem_98 (hL : AuxNs2638) [AuxNs699 k K] : Nonempty (Frame k K) := by
  obtain ⟨x, hx, -⟩ := (inferInstance : AuxNs699 k K).aux_sym_1031
  refine ⟨auxDef_13346 hL x fun c hc => hx ?_⟩
  rw [hc]
  exact isAlgebraic_algebraMap c

end IntermediateFieldDerivationNs58

open IntermediateFieldDerivationNs58 in
theorem AuxNs2192 : AuxNs2438 := by
  intro hL hD I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_step_53029 X₀
  have hfr : ∀ i, Nonempty (Frame k (F i)) := fun i => aux_nonempty_lem_98 hL
  have key : ∀ᶠ i in U, ∀ c : k, Φ i X₀.x ≠ algebraMap k (F i) c := by
    by_contra aux_sym_8036
    rw [← Ultrafilter.eventually_not] at aux_sym_8036
    let Y : ∀ i, Frame k (F i) := fun i => (hfr i).some
    obtain ⟨z, hz⟩ := h_step_53029.gen
    have aux_sym_3246 : ∀ᶠ i in U, ∀ f ∈ z, (Y i).D (Φ i f) = Φ i (X₀.D f) * (Y i).D (Φ i X₀.x) :=
      (eventually_all_finset z).2 fun f _ => hD I U k₀ F₀ k F φ Φ h_step_53029 X₀ (fun i => (Y i).D) f
    obtain ⟨i, hi1, aux_sym_3241, h_step_49003⟩ := (aux_sym_8036.and (hz.and aux_sym_3246)).exists
    push Not at hi1
    obtain ⟨c, hc⟩ := hi1
    have aux_sym_5181 : adjoin k (Φ i '' (z : Set F₀)) ≤ intermediateFieldDef_47 (Y i).D := by
      rw [adjoin_le_iff]
      rintro _ ⟨f, hf, rfl⟩
      show (Y i).D (Φ i f) = 0
      rw [h_step_49003 f hf, hc, Derivation.map_algebraMap, mul_zero]
    rw [aux_sym_3241] at aux_sym_5181
    have h0 : (Y i).D (Y i).x = 0 := aux_sym_5181 (mem_top (x := (Y i).x))
    rw [(Y i).hD] at h0
    exact one_ne_zero h0
  classical
  refine ⟨fun i => if h : ∀ c : k, Φ i X₀.x ≠ algebraMap k (F i) c then auxDef_13346 hL (Φ i X₀.x) h
    else (hfr i).some, ?_⟩
  filter_upwards [key] with i hi
  simp only [hi, ne_eq, not_false_eq_true, implies_true, ↓reduceDIte, auxDef_13346]

end aux_sym_5167.AuxNs6225.AuxNs96
