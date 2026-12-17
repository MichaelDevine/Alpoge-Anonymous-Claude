import Proofs.WittVector.WittNumberFieldMvpoly46
import Proofs.WittVector.WittMvpolyPolyEqZero7
import Proofs.WittVector.WittMvpolyRingHom37

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_le_lem_739 {a : ℕ} {G G' : ℕ → ℕ} (hG : AuxNs57 a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, h_step_19720⟩, aux_sym_6565⟩ := hG
  have h_step_32201 : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (h_step_19720 b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (h_step_32201 b)
  have h_step_9810 : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have aux_sym_8159 : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := aux_sym_8159
    _ ≤ G g := h_step_32201 g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := h_step_9810
    _ ≤ G' g := aux_sym_6565 g

theorem AuxNs4522.aux_lem_17111 : AuxNs3273 AuxNs508.wittMvpolyIdealDef_2 := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨AuxNs6637.finsetDef_133 𝓜,
    (AuxNs508.aux_le_lem_7197 hB).trans (aux_le_lem_739 hG g),
    AuxNs508.witt_alg_hom_eq_zero_of_mvpoly_lem_2 AuxNs6637.aux_lem_13026 𝓜 I hH hC⟩

end aux_sym_4781.aux_sym_9190.AuxNs896
