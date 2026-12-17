module
public import Proofs.IntermediateField.IntermediateFieldFinrank

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

theorem mem_of_sum_lem_10 {x : F} (hx : auxDef_12956 k x) (D : aux_sym_4569 k F) {α : aux_sym_360 k F → F}
    (hα : α ∈ aux_sym_4330 k F)
    (h0 : ∀ h ∈ aux_sym_2217 (aux_sym_10661 k x - D), ∑ᶠ P : aux_sym_360 k F, aux_sym_269 k x P (α P * h) = 0) :
    ∃ f : F, (α - fun _ => f) ∈ aux_sym_7833 D := by
  classical
  obtain ⟨ω, hω, hres⟩ := linear_map_sum_eq_lem_6 hx
  set W := aux_sym_10661 k x
  by_contra aux_sym_8036
  let α' : aux_sym_4330 k F := ⟨α, hα⟩
  have hα' : α' ∉ aux_sym_6430 D := fun h => aux_sym_8036 (aux_sym_1025.1 h)
  obtain ⟨η, hη, aux_sym_5060⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hα' inferInstance
  have h_step_15859 : η ∈ (aux_sym_6430 D).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 fun β hβ => by
      have := Submodule.mem_map_of_mem (f := η) hβ
      rwa [aux_sym_5060, Submodule.mem_bot] at this
  let ω' : Module.Dual k (aux_sym_4330 k F) := ω ∘ₗ (aux_sym_4330 k F).subtype.restrictScalars k
  have m : ∀ E, ω' ∈ (aux_sym_6430 E).dualAnnihilator ↔ E ≤ W := fun E => aux_iff_lem_663.trans
    ((and_iff_right hω.const).trans
      (Iff.trans ⟨fun a β b => a ⟨β, _, b⟩ b, fun a β => a β⟩ (hω.kill E)))
  obtain ⟨P⟩ : Nonempty (aux_sym_360 k F) := inferInstance
  have n : ω' ≠ 0 := fun z => by simpa using (m (W + aux_sym_283 P)).1 (z ▸ zero_mem _) P
  obtain ⟨f, hf⟩ := aux_eq_lem_13656 ((m (D ⊓ W)).2 inf_le_right)
    (Submodule.dualAnnihilator_anti
      (Submodule.comap_mono (sup_le_sup_right (aux_le_lem_10698 (inf_le_left (a := D))) _)) h_step_15859) n
  have h_step_29554 : f ∈ aux_sym_2217 (W - D) := by
    rcases eq_or_ne f 0 with rfl | aux_sym_1305
    · exact zero_mem _
    have := aux_mem_lem_1997 (hf ▸ h_step_15859) ((aux_iff_lem_1617 (D := aux_sym_3308 k f) (inv_ne_zero aux_sym_1305)).2 (by
      rw [← aux_lem_28156 (inv_ne_zero aux_sym_1305) aux_sym_1305, inv_mul_cancel₀ aux_sym_1305, alg_hom_iff_lem_55.2 ⟨1, map_one _⟩]))
    rw [show aux_sym_9080 (aux_sym_9080 ω' f) f⁻¹ = ω' from LinearMap.ext fun β => by simp [aux_eq_lem_8922, aux_sym_1305], m] at this
    rw [aux_iff_lem_1617 aux_sym_1305, ← add_sub_assoc, sub_nonneg, add_comm]
    exact sub_le_iff_le_add.1 this
  apply hη
  rw [← hf, aux_eq_lem_8922]
  change ω (f • α) = 0
  rw [hres _ ((aux_sym_4330 k F).smul_mem f hα)]
  simpa [mul_comm] using h0 f h_step_29554

end AuxNs4718
