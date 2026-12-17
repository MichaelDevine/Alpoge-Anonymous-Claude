import Proofs.General.AuxLemmas866

namespace aux_sym_5167.aux_sym_7962.AuxNs102
open aux_sym_5167.aux_sym_7962.Order

theorem aux_lem_13363 : auxDef_5944 := by
  intro hW hC h_step_24630 d V _ _ ε φ col hφ hb
  have h_step_29316 : ∀ v g, auxDef_106 ε v (φ g) = auxDef_106 ε v g := fun v g => (hφ.2 v g).1
  have hmul : ∀ v g h, aux_sym_310 ε v (g * h) = aux_sym_310 ε v g * aux_sym_310 ε (auxDef_106 ε v g) h :=
    fun v g h => (((hW d V ε v).2.2.2.2 g).1 h).2
  have aux_sym_3753 : ∀ v, aux_sym_310 ε v 1 = 1 := fun v => (hW d V ε v).2.2.1
  have hgen : ∀ i v, aux_sym_310 ε v (φ (gen i)) = aux_sym_310 ε v (gen i) := by
    intro i v
    have hmem : gen i ∈ aux_sym_60 (aux_sym_55 col i) := Subgroup.subset_closure ⟨i, by simp [aux_sym_55], rfl⟩
    have hnot : ¬aux_sym_10349 ε (aux_sym_55 col i) v (gen i) := fun hoff =>
      ((h_step_24630 d V ε (aux_sym_55 col i) v).2 (gen i) hmem hoff).1 ((hb i).2 v)
    simp only [aux_sym_10349, not_forall, not_not] at hnot
    obtain ⟨n, hn⟩ := hnot
    have key := ((((hC d V ε).2.1 φ ε hφ).2.2 v (gen i)).1 (aux_sym_160 (aux_sym_55 col i) ^ n)).mpr hn
    rw [key, map_zpow, (hb i).1, hn]
  intro v g
  have hg : g ∈ Subgroup.closure (Set.range (gen (d := d + 2))) := by
    rw [show Set.range (gen (d := d + 2)) = Set.range PresentedGroup.of from rfl,
      PresentedGroup.closure_range_of]
    exact Subgroup.mem_top g
  revert v
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hgen i
  | one => intro v; rw [map_one]
  | mul a b _ _ ha hb' =>
    intro v
    rw [map_mul, hmul, hmul, ha, h_step_29316, hb']
  | inv a _ ha =>
    intro v
    have e1 : aux_sym_310 ε v (φ a⁻¹) * aux_sym_310 ε (auxDef_106 ε v a⁻¹) a = 1 := by
      rw [← ha, ← h_step_29316 v a⁻¹, ← hmul, ← map_mul, inv_mul_cancel, map_one, aux_sym_3753]
    have e2 : aux_sym_310 ε v a⁻¹ * aux_sym_310 ε (auxDef_106 ε v a⁻¹) a = 1 := by
      rw [← hmul, inv_mul_cancel, aux_sym_3753]
    rw [eq_inv_of_mul_eq_one_left e1, eq_inv_of_mul_eq_one_left e2]

end aux_sym_5167.aux_sym_7962.AuxNs102
