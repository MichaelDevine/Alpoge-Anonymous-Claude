module
public import Proofs.NumberField.NumberFieldPolyLog3

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

def auxDef_5491 (e H n : ℕ) : ℕ := aux_sym_4489 e (e, H + 1, n)

def auxDef_8750 (e H n : ℕ) : ℕ := auxDef_3162 e (e, H + 1, n)

theorem aux_lem_25225 : numberFieldPolyCoeffDef_7 auxDef_5491 auxDef_8750 := by
  intro f hf H n hH F _ _ B hB
  have hQ : AuxNs2898 (f.map (Int.castRingHom ℚ)) f.natDegree (H + 1) :=
    ((poly_of_coeff_lem_4 f hH).mono le_rfl (Nat.le_succ H)).of_poly_lem_202 (Nat.le_add_left 1 H)
  have hk : aux_sym_3658 (f.map (Int.castRingHom ℚ)) ≤ f.natDegree :=
    (poly_le_lem_66 hf).trans (natDegree_map_le)
  exact of_number_field_poly_lem_7 f.natDegree (f.natDegree, H + 1, n) _ hf hk hQ F B hB

theorem of_poly_lem_41 {D C : ℕ → ℕ → ℕ → ℕ} (h : numberFieldPolyCoeffDef_7 D C) (f : ℤ[X])
    (hf : (f.map (Int.castRingHom ℚ)).Separable) : numberFieldPolyDef_15 (f.map (Int.castRingHom ℚ)) := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  set H : ℕ := ∑ i ∈ f.support, (f.coeff i).natAbs
  have hH : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    rw [Int.abs_eq_natAbs]
    by_cases hi : i ∈ f.support
    · exact_mod_cast Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _) hi
    · simp only [Polynomial.mem_support_iff, not_not] at hi
      simp [hi]
  refine ⟨1 / ((D f.natDegree H n : ℝ) + 1), by positivity, C f.natDegree H n, ?_⟩
  intro F _ _ B hB
  exact of_number_field_poly_lem_9 hn.le (h f hf H n hH F B hB)

end AuxNs3019
