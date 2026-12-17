module
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField11

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs2389

open aux_sym_4157

namespace AuxNs2629

theorem zmod_complex_eq_lem_15 (q : ℕ) [NeZero q] (x : ℤ) :
    (((x : ZMod q).val : ℕ) : ℂ) = x - q * ((x / q : ℤ) : ℂ) := by
  have h1 : (((x : ZMod q).val : ℕ) : ℂ) = ((((x : ZMod q).val : ℕ) : ℤ) : ℂ) := by norm_cast
  rw [h1, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

theorem zmod_complex_lem_2 (Λ : PeriodPair) (p : ℕ) [NeZero p] (h_step_20693 ν₁ α β : ℤ) (k : ℕ) :
    aux_sym_8280 Λ ![(α : ZMod 2), β] ((-(k : ZMod p)) • ![(h_step_20693 : ZMod p), ν₁]) =
      (α * Λ.ω₁ + β * Λ.ω₂) / 2 - k * ((h_step_20693 * Λ.ω₁ + ν₁ * Λ.ω₂) / p) +
        (((-(α / 2) - (-(k * h_step_20693)) / p : ℤ) : ℂ) * Λ.ω₁ +
          ((-(β / 2) - (-(k * ν₁)) / p : ℤ) : ℂ) * Λ.ω₂) := by
  have e0 : -(k : ZMod p) * (h_step_20693 : ZMod p) = ((-(k * h_step_20693) : ℤ) : ZMod p) := by push_cast; ring
  have e1 : -(k : ZMod p) * (ν₁ : ZMod p) = ((-(k * ν₁) : ℤ) : ZMod p) := by push_cast; ring
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  simp only [aux_sym_8280, aux_sym_728, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  rw [e0, e1, zmod_complex_eq_lem_15 p, zmod_complex_eq_lem_15 p, zmod_complex_eq_lem_15 2, zmod_complex_eq_lem_15 2]
  push_cast
  field_simp
  ring

end AuxNs2629

theorem aux_lem_14614 : AuxNs2629 := by
  intro Λ p _ h_step_20693 ν₁ α β f hf
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine Finset.sum_nbij' (fun k => -(k : ZMod p)) (fun t => (-t).val) ?_ ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_univ _
  · intro t _
    exact Finset.mem_range.2 (ZMod.val_lt _)
  · intro k hk
    simp [ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)]
  · intro t _
    simp
  · intro k _
    rw [AuxNs2629.zmod_complex_lem_2, hf _ _ (PeriodPair.mem_lattice.2 ⟨_, _, rfl⟩)]

end AuxNs3019.AuxNs6114.AuxNs2389
