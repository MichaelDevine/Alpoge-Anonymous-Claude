import Proofs.Polynomial.PolyFinrankLinearMapDefs

noncomputable section
namespace aux_sym_5167.AuxNs4750
open Polynomial
open aux_sym_5167.D hiding AuxNs838 aux_sym_10453 aux_sym_5336 aux_sym_6867 polyPrimeDef_8 polyPrimeDef_11 AuxNs506 polyPrimeDef polyPrimeEvalDef_2 polyPrimeDef_2

theorem AuxNs838.poly_lt_lem_8 {K : Type} [Field K] {p a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (h : AuxNs838 p a N G b c Δ) :
    N < Δ.natDegree := by
  obtain ⟨u, v, hR⟩ := h.R
  simpa using hR 1 (one_dvd _) (one_dvd _)

theorem aux_sym_9560 (p N : ℕ) (hN : N ≠ 0) : 2 * (N * aux_sym_165 p N) ≤ 2 * (N * p) + p + 2 * N := by
  have h := Nat.div_mul_le_self (p + 2 * N - 1) (2 * N)
  have e : 2 * (N * aux_sym_165 p N) = 2 * (N * p) + (p + 2 * N - 1) / (2 * N) * (2 * N) := by unfold aux_sym_165; ring
  omega

def polyPrimeDef_5 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), AuxNs838 p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ q qs aux_sym_626 R R' : K[X][X], aux_sym_96 p G b c Δ q qs aux_sym_626 R R' → aux_sym_10453 p a N Δ 0 R R' →
    ∃ q' h_step_52909 h_step_31508 ρ : K[X][X], aux_sym_96 p G b c Δ q' h_step_52909 h_step_31508 R R' ∧ aux_sym_7418 a (D.aux_sym_6867 p a N : ℕ) q' ∧
      aux_sym_7418 a ((D.aux_sym_6867 p a N : ℤ) - (a + 1) * p) h_step_52909 ∧ aux_sym_7418 a ((D.aux_sym_6867 p a N : ℤ) - 2 * p) h_step_31508 ∧
      aux_sym_7418 a (((p * Δ.natDegree : ℕ) : ℤ) + a * ((N : ℤ) - 1)) ρ ∧ G ∣ C (Δ ^ p) * q' - (R + c * ρ) ∧
      G ∣ C (Δ ^ p) * h_step_52909 - derivative G ^ p * ρ ∧ G ∣ C (Δ ^ p) * h_step_31508 - (R' + aux_decl_179 G ^ p * ρ)

end aux_sym_5167.AuxNs4750
