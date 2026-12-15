import Proofs.ArtinGalois.BrodyClosedSchemeExists

noncomputable section

namespace Arithmetic2.Brody

open MvPolynomial NumberField Module Height V V.EffectiveForm HeightTransfer Hyperbolic MilnorWood.Cone MilnorWood.PolynomialRingsNs966

namespace MatrixLinearNs890

def polynomial_rings_eq_lem_74 {M : ℕ} (X : ConvexMeasureIncNs M) : MilnorWood.Cone.CoreArithmeticNs2252 X.n where
  K := X.K
  τ := X.x ∘ X.T
  D := X.D
  basis := X.basis
  dual := X.dual
  fg := by
    classical
    exact ⟨Finset.univ.image X.x, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact X.top⟩

theorem inj_le_lem_42 {M : ℕ} (X : ConvexMeasureIncNs M) : X.n ≤ M + 1 := by
  have h : Function.Injective (X.x ∘ X.T) := X.basis.1.injective
  simpa using Fintype.card_le_of_injective _ h.of_comp

theorem convex_measure_eq_lem_5070 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem core_arithmetic_le_lem_262 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (convex_measure_eq_lem_5070 hG _)

theorem artin_galois_le_of_nat_deg_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) : G g ^ (2 * g + 2) ≤ G^[99] g := by
  have h0 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h1 : 2 * g ≤ G g := by
    have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h2 : G g ^ (2 * g + 2) ≤ (G g + 2) ^ (G g + 2) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : G^[2] g ≤ G^[99] g := by
    rw [show 99 = 2 + 97 from rfl, Function.iterate_add_apply]
    exact (hG.1.iterate 2) (core_arithmetic_le_lem_262 hG 97 g)
  calc G g ^ (2 * g + 2) ≤ (G g + 2) ^ (G g + 2) := h2
    _ ≤ G (G g) := hG.2 _
    _ = G^[2] g := rfl
    _ ≤ G^[99] g := h3

end MatrixLinearNs890

theorem MatrixLinearNs890 : IsArtinGaloisEqPred332 := by
  intro hP hD G G' hL hC g M r B e X h_step_hyp_12456 hS hB
  obtain ⟨c, hc, hcs⟩ := hC g M r B e X h_step_hyp_12456 hS hB
  obtain ⟨a, ha⟩ := hP X.n (MatrixLinearNs890.polynomial_rings_eq_lem_74 X)
  refine ⟨a, fun m i t f hf h_step_hyp_7254 => ?_⟩
  have hG := hL.1
  have hN1 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 g)
  have hd : c ^ (m + i) ≠ 0 := pow_ne_zero _ hc
  have hli : LinearIndependent ℚ (fun l => c ^ (m + i) * f l) :=
    hf.map' (LinearMap.mulLeft ℚ (c ^ (m + i)))
      (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hd))
  have h1 := ha (G g * (m + i)) t (fun l => c ^ (m + i) * f l) hli
    (fun l => hcs m i (f l) (h_step_hyp_7254 l))
  have h2 := hD g M X hS
  have hM : M + 1 ≤ g + 1 := by have := h_step_hyp_12456.1; omega
  have hn : X.n ≤ g + 1 := (MatrixLinearNs890.inj_le_lem_42 X).trans hM
  have h_le_hyp_7400 : g ≤ G g := MatrixLinearNs890.convex_measure_eq_lem_5070 hG g
  have h3 : G g * (m + i) + a ≤ G g * (m + i + a) := by nlinarith
  have h4 : g ^ (M + 1) ≤ G g ^ (g + 1) :=
    (Nat.pow_le_pow_left h_le_hyp_7400 _).trans (Nat.pow_le_pow_right hN1 hM)
  have h5 : G g ^ X.n ≤ G g ^ (g + 1) := Nat.pow_le_pow_right hN1 hn
  have core_arithmetic_eq_lem_23628 : G g ^ (g + 1) * G g ^ (g + 1) ≤ G' g := by
    rw [← pow_add, show g + 1 + (g + 1) = 2 * g + 2 by ring]
    exact (MatrixLinearNs890.artin_galois_le_of_nat_deg_lem hG g).trans (hL.2 g)
  calc t ≤ _ := h1
    _ ≤ g ^ (M + 1) * (G g * (m + i + a)) ^ X.n :=
        Nat.mul_le_mul h2 (Nat.pow_le_pow_left h3 _)
    _ = g ^ (M + 1) * G g ^ X.n * (m + i + a) ^ X.n := by rw [mul_pow, mul_assoc]
    _ ≤ G g ^ (g + 1) * G g ^ (g + 1) * (m + i + a) ^ X.n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h4 h5)
    _ ≤ G' g * (m + i + a) ^ X.n := Nat.mul_le_mul_right _ core_arithmetic_eq_lem_23628

end Arithmetic2.Brody
