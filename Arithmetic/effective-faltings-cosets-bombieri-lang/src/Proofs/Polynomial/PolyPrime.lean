module
public import Proofs.Polynomial.PolyPrimeCoeff

@[expose] public section

namespace aux_sym_5167.AuxNs6011
open Polynomial

private theorem of_prime_lem_121 {a : ℤ} {l : ℕ} (hl : l.Prime) (h : IsCoprime a l) : ¬ (l : ℤ) ∣ a := by
  intro hdvd
  have hu : IsUnit (l : ℤ) := h.isUnit_of_dvd' hdvd dvd_rfl
  exact hl.ne_one (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))

theorem aux_lem_31641 : polyPrimeEvalDef_20 := by
  intro f h l hl
  obtain ⟨a, hcop, hsq⟩ := h l hl
  exact ⟨a, of_prime_lem_121 hl hcop, hsq⟩

end aux_sym_5167.AuxNs6011
