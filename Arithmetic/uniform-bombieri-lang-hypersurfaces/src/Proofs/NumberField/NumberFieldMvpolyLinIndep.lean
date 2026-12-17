import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly112

noncomputable section

namespace aux_sym_5167.AuxNs3700

open MvPolynomial NumberField Module Height V V.aux_sym_7037 AuxNs228 AuxNs5459 aux_sym_7962.Cone aux_sym_7962.AuxNs2938

namespace AuxNs2257

def aux_sym_262 {M : ℕ} (X : AuxNs2966 M) : aux_sym_7962.Cone.aux_sym_6047 X.n where
  K := X.K
  τ := X.x ∘ X.T
  D := X.D
  basis := X.basis
  dual := X.dual
  fg := by
    classical
    exact ⟨Finset.univ.image X.x, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact X.top⟩

theorem aux_sym_9024 {M : ℕ} (X : AuxNs2966 M) : X.n ≤ M + 1 := by
  have h : Function.Injective (X.x ∘ X.T) := X.basis.1.injective
  simpa using Fintype.card_le_of_injective _ h.of_comp

theorem aux_lem_22474 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem aux_sym_582 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (aux_lem_22474 hG _)

theorem aux_sym_32 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) : G g ^ (2 * g + 2) ≤ G^[99] g := by
  have h0 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h1 : 2 * g ≤ G g := by
    have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h2 : G g ^ (2 * g + 2) ≤ (G g + 2) ^ (G g + 2) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : G^[2] g ≤ G^[99] g := by
    rw [show 99 = 2 + 97 from rfl, Function.iterate_add_apply]
    exact (hG.1.iterate 2) (aux_sym_582 hG 97 g)
  calc G g ^ (2 * g + 2) ≤ (G g + 2) ^ (G g + 2) := h2
    _ ≤ G (G g) := hG.2 _
    _ = G^[2] g := rfl
    _ ≤ G^[99] g := h3

end AuxNs2257

theorem AuxNs2257 : auxDef_2255 := by
  intro hP hD G G' hL hC g M r B e X h_step_10988 hS hB
  obtain ⟨c, hc, hcs⟩ := hC g M r B e X h_step_10988 hS hB
  obtain ⟨a, ha⟩ := hP X.n (AuxNs2257.aux_sym_262 X)
  refine ⟨a, fun m i t f hf h_step_6366 => ?_⟩
  have hG := hL.1
  have hN1 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 g)
  have hd : c ^ (m + i) ≠ 0 := pow_ne_zero _ hc
  have hli : LinearIndependent ℚ (fun l => c ^ (m + i) * f l) :=
    hf.map' (LinearMap.mulLeft ℚ (c ^ (m + i)))
      (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hd))
  have h1 := ha (G g * (m + i)) t (fun l => c ^ (m + i) * f l) hli
    (fun l => hcs m i (f l) (h_step_6366 l))
  have h2 := hD g M X hS
  have hM : M + 1 ≤ g + 1 := by have := h_step_10988.1; omega
  have hn : X.n ≤ g + 1 := (AuxNs2257.aux_sym_9024 X).trans hM
  have h_step_26496 : g ≤ G g := AuxNs2257.aux_lem_22474 hG g
  have h3 : G g * (m + i) + a ≤ G g * (m + i + a) := by nlinarith
  have h4 : g ^ (M + 1) ≤ G g ^ (g + 1) :=
    (Nat.pow_le_pow_left h_step_26496 _).trans (Nat.pow_le_pow_right hN1 hM)
  have h5 : G g ^ X.n ≤ G g ^ (g + 1) := Nat.pow_le_pow_right hN1 hn
  have aux_sym_10106 : G g ^ (g + 1) * G g ^ (g + 1) ≤ G' g := by
    rw [← pow_add, show g + 1 + (g + 1) = 2 * g + 2 by ring]
    exact (AuxNs2257.aux_sym_32 hG g).trans (hL.2 g)
  calc t ≤ _ := h1
    _ ≤ g ^ (M + 1) * (G g * (m + i + a)) ^ X.n :=
        Nat.mul_le_mul h2 (Nat.pow_le_pow_left h3 _)
    _ = g ^ (M + 1) * G g ^ X.n * (m + i + a) ^ X.n := by rw [mul_pow, mul_assoc]
    _ ≤ G g ^ (g + 1) * G g ^ (g + 1) * (m + i + a) ^ X.n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h4 h5)
    _ ≤ G' g * (m + i + a) ^ X.n := Nat.mul_le_mul_right _ aux_sym_10106

end aux_sym_5167.AuxNs3700
