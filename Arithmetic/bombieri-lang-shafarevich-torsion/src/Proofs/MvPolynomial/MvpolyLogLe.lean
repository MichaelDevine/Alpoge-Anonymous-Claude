module
public import Proofs.Derivation.DerivationMvpolyLog

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303

namespace AuxNs2051

private theorem aux_sym_6891 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' := by
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem log_le_lem_746 {X : ℕ} (hX : 2 ≤ X) : 0 ≤ Real.log X :=
  Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))

private theorem aux_le_lem_5985 {n N : ℕ} {t : ℝ} (h : n ≤ N) (ht : 0 ≤ t) :
    (n : ℝ) * t ≤ (N : ℝ) * t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht

private theorem aux_sym_1680 {ι : Type} {k k' Q : ℕ} {J : ℝ} {H : MvPolynomial ι ℤ} (hk : k ≤ k')
    (h : aux_sym_5167.AuxNs296 k Q J H) : aux_sym_5167.AuxNs296 k' Q J H :=
  ⟨h.1.trans hk, h.2⟩

end AuxNs2051

open AuxNs2051 in
theorem aux_sym_9645 : AuxNs2051 := by
  intro F _ 𝒢 a X L L' J hD
  obtain ⟨_, _, _, hX, m, hm, hH⟩ := hD
  have aux_sym_5417 := log_le_lem_746 hX
  refine ⟨?_, fun a₁ L₁ L₁' hs ha hL hL' ↦ ⟨hs, ha, hL, hX, m, ?_, ?_⟩⟩
  · exact (aux_le_lem_5985 (Nat.pow_le_pow_left (by omega) _) aux_sym_5417).trans hm
  · exact (aux_le_lem_5985 (Nat.pow_le_pow_right (by omega) (aux_sym_6891 hL')) aux_sym_5417).trans hm
  · exact fun H aux_sym_8036 h_step_26619 ↦ hH H aux_sym_8036 (aux_sym_1680 (aux_sym_6891 hL') h_step_26619)

end aux_sym_5167.V.AuxNs1303
