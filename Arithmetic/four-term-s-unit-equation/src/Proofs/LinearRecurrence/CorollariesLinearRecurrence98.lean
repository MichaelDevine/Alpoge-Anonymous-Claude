module
public import Proofs.LinearRecurrence.CorollariesSumExists172

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def linearRecurrenceDef_98 (e H n : ℕ) : ℕ := separableAbsAbsDef e (e, H + 1, n)

def linearRecurrenceDef_146 (e H n : ℕ) : ℕ := IsSeparableAbsEqZeroPred e (e, H + 1, n)

theorem nat_deg_eq_lem_158 : IsSeparableCoeffNatDegLePred10 linearRecurrenceDef_98 linearRecurrenceDef_146 := by
  intro f hf H n hH F _ _ B hB
  have hQ : AbelianHeightsNs242 (f.map (Int.castRingHom ℚ)) f.natDegree (H + 1) :=
    ((nat_deg_prop_of_coeff_abs_lem f hH).mono le_rfl (Nat.le_succ H)).coeff_nat_deg_abs_le_lem_18 (Nat.le_add_left 1 H)
  have hk : IsNcardAbsEqZeroPred2 (f.map (Int.castRingHom ℚ)) ≤ f.natDegree :=
    (nat_deg_le_of_separable_lem_4 hf).trans (natDegree_map_le)
  exact linear_recurrence_prop_of_separable_lem_16 f.natDegree (f.natDegree, H + 1, n) _ hf hk hQ F B hB

theorem linear_recurrence_prop_of_separable_lem_8 {D C : ℕ → ℕ → ℕ → ℕ} (h : IsSeparableCoeffNatDegLePred10 D C) (f : ℤ[X])
    (hf : (f.map (Int.castRingHom ℚ)).Separable) : IsAbelianHeightsExistsPred238 (f.map (Int.castRingHom ℚ)) := by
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
  exact abelian_heights_prop_lem_598 hn.le (h f hf H n hH F B hB)

end Corollaries
