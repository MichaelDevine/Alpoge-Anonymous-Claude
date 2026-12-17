module

public import Proofs.Measure.MeasureIntegrableZmod
public import Proofs.Measure.MeasureMatrixDet32
public import Proofs.Measure.MeasureZmodPrime68

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

theorem nnreal_card_of_zmod_lem_5 (hW : auxDef_5356) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hac : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (t : ℝ≥0) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ aux_decl_165 p, t * a m μ = t * c m μ ∨
      (2 * μ / N.card ≤ ((t * a m μ : ℝ≥0) : ℝ) - (t * c m μ : ℝ≥0) ∧
        ((t * a m μ : ℝ≥0) : ℝ) - (t * c m μ : ℝ≥0) ≤ μ))
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Indep (aux_sym_352 E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, aux_sym_34 Z (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (t • a) (t • c) E₁ E₂ v ⊞₂ y v) s =
      (N.card : ℝ≥0) • zmodNnrealDef_14 S n (t • a - aux_sym_6004 N.card (t • a) (t • c))
          (t • c + aux_sym_6004 N.card (t • a) (t • c)) E₁ E₂ s ⊞₂ aux_sym_312 p N y s := by
  have h_step_51276 : ∀ i, ∀ μ ∈ aux_decl_165 p, (t • c) i μ ≤ (t • a) i μ ∧ (t • a) (i + 1) μ ≤ (t • c) i μ := by
    intro i μ hμ
    obtain ⟨h1, h2⟩ := hac i μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left h1 t.2, mul_le_mul_of_nonneg_left h2 t.2⟩
  exact nnreal_card_of_zmod_lem S hW (ha.smul t) (hc.smul t) h_step_51276 hk hd hE aux_sym_5944 hy s

theorem zmod_of_nnreal_lem_7 {b e : ℕ → ℝ → ℝ≥0} (hb : AuxNs5949 n b) (he : AuxNs5949 n e)
    (hint : ∀ m, ∀ μ ∈ aux_decl_165 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (wi : ℤ)
    (a : ℕ) (ha : (a : ZMod p) ≠ 0) :
    zmodNnrealDef_14 S n b e E₁ E₂ (((wi : ZMod p) + (a : ZMod p)⁻¹ : ZMod p) : OnePoint (ZMod p)) =
      zmodPrimeNnrealDef_6 S n b (fun ω => (a : ZMod (p ^ n)) * (E₁ ω + (wi : ZMod (p ^ n)) * E₂ ω) + E₂ ω) ⊞₂
        zmodPrimeNnrealDef_6 S n e E₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (F : aux_sym_1797 → ZMod (p ^ 0)), zmodPrimeNnrealDef_6 S 0 c F = 0 := by
      intro c F
      simp [zmodPrimeNnrealDef_6, aux_sym_4518]
    simp only [zmodNnrealDef_14, aux_sym_5829, h0]
  have hdvd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  have hc : ∀ x : ZMod (p ^ n), aux_sym_1611 p 0 x = ZMod.castHom hdvd (ZMod p) x := by
    intro x
    rw [aux_sym_9833.Cone.eq_of_zmod_lem_220, ZMod.castHom_apply, ZMod.cast_eq_val]
  apply eq_of_zmod_lem_261 S hb he hint hE
  refine ⟨!![(a : ZMod (p ^ n)), (a : ZMod (p ^ n)) * (wi : ZMod (p ^ n)) + 1; 0, 1], ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    simp only [mul_one, mul_zero, sub_zero]
    apply aux_sym_9833.Cone.of_zmod_lem_232
    rw [hc, map_natCast]
    exact ha
  · funext ω
    simp [aux_sym_378, Fin.sum_univ_two]
    ring
  · funext ω
    simp [aux_sym_378, Fin.sum_univ_two]
  · refine ⟨Units.mk0 (a : ZMod p) ha, fun ω => ?_⟩
    have hai : (a : ZMod p) * (a : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ ha
    simp only [aux_sym_4010, hc, map_add, map_mul, map_natCast, map_intCast, Units.val_mk0, ZMod.natCast_zmod_val]
    linear_combination (-(ZMod.castHom hdvd (ZMod p) (E₂ ω))) * hai

end aux_sym_10207.aux_sym_5838
