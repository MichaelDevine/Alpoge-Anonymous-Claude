module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs3894

@[expose] public section

namespace ArtinDedekindLSeries

open scoped Classical

open Module


variable {G : Type*} [Group G] [Fintype G]

theorem core_arithmetic_eq_lem_10950 : CoreArithmeticNs3894 (fun _ : G => (0 : ℂ)) :=
  ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, fun g => by simp⟩

theorem CoreArithmeticNs3894.add {f f' : G → ℂ} (hf : CoreArithmeticNs3894 f) (hf' : CoreArithmeticNs3894 f') :
    CoreArithmeticNs3894 (fun g => f g + f' g) := by
  obtain ⟨ι, _, H, ψ, n, hn⟩ := hf
  obtain ⟨ι', _, H', ψ', n', hn'⟩ := hf'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim H H', fun i => match i with
    | .inl i => ψ i
    | .inr i => ψ' i, Sum.elim n n', fun g => ?_⟩
  show f g + f' g = _
  rw [Fintype.sum_sum_type, hn g, hn' g]
  rfl

theorem CoreArithmeticNs3894.abs_eq_lem_82 (n : ℤ) {f : G → ℂ} (hf : CoreArithmeticNs3894 f) : CoreArithmeticNs3894 (fun g => (n : ℂ) * f g) := by
  obtain ⟨ι, _, H, ψ, m, hm⟩ := hf
  refine ⟨ι, inferInstance, H, ψ, fun i => n * m i, fun g => ?_⟩
  simp only [hm g, Finset.mul_sum, Int.cast_mul, mul_assoc]

theorem CoreArithmeticNs3894.sum_mem_lem_1590 {ι : Type*} (s : Finset ι) (f : ι → G → ℂ)
    (hf : ∀ i ∈ s, CoreArithmeticNs3894 (f i)) : CoreArithmeticNs3894 (fun g => ∑ i ∈ s, f i g) := by
  induction s using Finset.induction_on with
  | empty => simpa using (core_arithmetic_eq_lem_10950 (G := G))
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

theorem core_arithmetic_eq_lem_18600 (H : Subgroup G) (ψ : H →* ℂˣ) : CoreArithmeticNs3894 (artinGaloisDef_1276 H ψ) :=
  ⟨Unit, inferInstance, fun _ => H, fun _ => ψ, fun _ => 1, fun g => by simp⟩

theorem core_arithmetic_eq_lem_12284 (ψ : G →* ℂˣ) : CoreArithmeticNs3894 (fun g => (ψ g : ℂ)) := by
  have hc : ∀ g x : G, ψ (x⁻¹ * g * x) = ψ g := fun g x => by
    rw [map_mul, map_mul, map_inv, mul_comm (ψ x)⁻¹ (ψ g), inv_mul_cancel_right]
  have h : ∀ g, artinGaloisDef_1276 (⊤ : Subgroup G) (ψ.comp (⊤ : Subgroup G).subtype) g = ψ g := by
    intro g
    have coeff_ne_zero_of_val_lem : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [artinGaloisDef_1276, combinatorics_graph_prop_lem_596, hc, Nat.card_eq_fintype_card, coeff_ne_zero_of_val_lem]
  rw [show (fun g => (ψ g : ℂ)) = artinGaloisDef_1276 ⊤ (ψ.comp (⊤ : Subgroup G).subtype) from
    funext fun g => (h g).symm]
  exact core_arithmetic_eq_lem_18600 _ _

end ArtinDedekindLSeries
