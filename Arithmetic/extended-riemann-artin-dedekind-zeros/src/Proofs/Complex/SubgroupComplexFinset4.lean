module

public import Proofs.Submodule.SubmoduleSubgroupPrime

@[expose] public section

namespace aux_sym_10207

open scoped Classical

open Module


variable {G : Type*} [Group G] [Fintype G]

theorem complex_lem_165 : AuxNs6687 (fun _ : G => (0 : ℂ)) :=
  ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, fun g => by simp⟩

theorem AuxNs6687.add {f f' : G → ℂ} (hf : AuxNs6687 f) (hf' : AuxNs6687 f') :
    AuxNs6687 (fun g => f g + f' g) := by
  obtain ⟨ι, _, H, ψ, n, hn⟩ := hf
  obtain ⟨ι', _, H', ψ', n', hn'⟩ := hf'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim H H', fun i => match i with
    | .inl i => ψ i
    | .inr i => ψ' i, Sum.elim n n', fun g => ?_⟩
  show f g + f' g = _
  rw [Fintype.sum_sum_type, hn g, hn' g]
  rfl

theorem AuxNs6687.aux_lem_1546 (n : ℤ) {f : G → ℂ} (hf : AuxNs6687 f) : AuxNs6687 (fun g => (n : ℂ) * f g) := by
  obtain ⟨ι, _, H, ψ, m, hm⟩ := hf
  refine ⟨ι, inferInstance, H, ψ, fun i => n * m i, fun g => ?_⟩
  simp only [hm g, Finset.mul_sum, Int.cast_mul, mul_assoc]

theorem AuxNs6687.sum_mem_of_complex_finset_lem_17 {ι : Type*} (s : Finset ι) (f : ι → G → ℂ)
    (hf : ∀ i ∈ s, AuxNs6687 (f i)) : AuxNs6687 (fun g => ∑ i ∈ s, f i g) := by
  induction s using Finset.induction_on with
  | empty => simpa using (complex_lem_165 (G := G))
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

theorem of_subgroup_complex_lem_18 (H : Subgroup G) (ψ : H →* ℂˣ) : AuxNs6687 (subgroupComplexDef_12 H ψ) :=
  ⟨Unit, inferInstance, fun _ => H, fun _ => ψ, fun _ => 1, fun g => by simp⟩

theorem complex_lem_185 (ψ : G →* ℂˣ) : AuxNs6687 (fun g => (ψ g : ℂ)) := by
  have hc : ∀ g x : G, ψ (x⁻¹ * g * x) = ψ g := fun g x => by
    rw [map_mul, map_mul, map_inv, mul_comm (ψ x)⁻¹ (ψ g), inv_mul_cancel_right]
  have h : ∀ g, subgroupComplexDef_12 (⊤ : Subgroup G) (ψ.comp (⊤ : Subgroup G).subtype) g = ψ g := by
    intro g
    have aux_sym_8036 : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [subgroupComplexDef_12, subgroup_complex_aux, hc, Nat.card_eq_fintype_card, aux_sym_8036]
  rw [show (fun g => (ψ g : ℂ)) = subgroupComplexDef_12 ⊤ (ψ.comp (⊤ : Subgroup G).subtype) from
    funext fun g => (h g).symm]
  exact of_subgroup_complex_lem_18 _ _

end aux_sym_10207
