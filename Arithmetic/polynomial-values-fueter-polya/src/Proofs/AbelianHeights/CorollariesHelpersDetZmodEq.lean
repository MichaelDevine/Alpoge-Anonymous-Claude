module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNs90Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

private lemma det_zmod_eq_lem_16 {p : ℕ} (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private lemma zmod_ne_zero_lem_64 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, det_zmod_eq_lem_16, one_smul,
    Matrix.one_mulVec, Matrix.mulVec_zero] at this

private lemma abelian_heights_eq_lem_2940 {K : Type} [Field K] {W' : WeierstrassCurve.Affine K}
    {P : W'.Point} (hP : P ≠ 0) : P.xRep 1 = 1 := by
  cases P with
  | zero => exact absurd rfl hP
  | some h => simp [WeierstrassCurve.Affine.Point.xRep_some]

private lemma abelian_heights_eq_lem_3112 {K : Type} [Field K] {W' : WeierstrassCurve.Affine K}
    {P Q : W'.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  refine WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (funext fun i => ?_)
  fin_cases i
  · exact h
  · exact (abelian_heights_eq_lem_2940 hP).trans (abelian_heights_eq_lem_2940 hQ).symm

variable {F : Type} [Field F] [NumberField F]

private lemma val_iff_of_prime_spectrum_lem_10 {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ valPrimeSpectrumDef_6 v x ↔ v.valuation F x ≤ 1 := by
  unfold valPrimeSpectrumDef_6
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma abelian_heights_ne_zero_of_prime_spectrum_lem_2 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0)
    {v : HeightOneSpectrum (𝓞 F)} (core_arithmetic_eq_lem_15176 : 0 < -valPrimeSpectrumDef_6 v (jInv W)) : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0 := by
  constructor
  · intro h
    simp [jInv, h, valPrimeSpectrumDef_6] at core_arithmetic_eq_lem_15176
  · intro h
    have hj : jInv W = ((1728 : ℕ) : F) := by
      have hrel := W.c_relation
      rw [h] at hrel
      rw [jInv, div_eq_iff hΔ]
      push_cast
      linear_combination -hrel
    have h0 := (val_iff_of_prime_spectrum_lem_10 (v := v) ((1728 : ℕ) : F)).2
      (by have h1 := v.valuation_le_one (K := F) ((1728 : ℕ) : 𝓞 F); exact_mod_cast h1)
    rw [hj] at core_arithmetic_eq_lem_15176
    omega

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem abelian_heights_prop_of_prime_spectrum_prime_lem_8 (h_le_hyp_7008 : IsPrimeZmodExistsPred2)
    (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0) (core_arithmetic_eq_lem_15176 : 0 < -valPrimeSpectrumDef_6 v (jInv W)) {Ω : Type} [Field Ω]
    [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((valPrimeSpectrumDef_6 w y : ℝ) : WithTop ℝ))
    (κ : matrixZmodPrimeDef p →+* L) (l : ℝ) :
    ∃ Λ : ℝ, ∀ (x : Ω) (g h : SL(2, ℤ)), ν x = ((l : ℝ) : WithTop ℝ) →
      AbelianHeightsNs90 P.e ν κ x g Λ → AbelianHeightsNs90 P.e ν κ x h Λ →
      ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
        h.1.map ((↑) : ℤ → ZMod p) = ε • g.1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  obtain ⟨d, hd⟩ : ∃ d : (Fin 2 → ZMod p) → (Fin 2 → ZMod p) → L, ∀ a b, d a b =
      (abelianHeightsDef_274 0 p : L) * zmodDef_116 P.e 0 a -
        (abelianHeightsDef_274 0 p : L) * zmodDef_116 P.e 0 b := ⟨_, fun _ _ => rfl⟩
  refine ⟨p * l + 1 + ∑ matrixLinearDef_184 : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), |(valPrimeSpectrumDef_6 w (d matrixLinearDef_184.1 matrixLinearDef_184.2) : ℝ)|,
    fun x g h hx coreArithmeticDef_2634 log_height_discr_finrank_exists_lem => ?_⟩
  set G := g.1.map ((↑) : ℤ → ZMod p) with hG
  set H := h.1.map ((↑) : ℤ → ZMod p) with hH
  have h_det_hyp_70 : IsUnit G.det := by rw [hG, det_zmod_eq_lem_16]; exact isUnit_one
  have h_eq_hyp_696 : ∀ a, G.mulVec (G⁻¹.mulVec (H.mulVec a)) = H.mulVec a := fun a => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h_det_hyp_70, Matrix.one_mulVec]
  have polynomial_rings_eq_lem_496 : ∀ a, a ≠ 0 → G⁻¹.mulVec (H.mulVec a) ≠ 0 := fun a ha h0 =>
    zmod_ne_zero_lem_64 h ha (by rw [← h_eq_hyp_696 a, h0, Matrix.mulVec_zero])
  have zmodDef_48 : ∀ a, a ≠ 0 →
      zmodDef_116 P.e 0 a = zmodDef_116 P.e 0 (G⁻¹.mulVec (H.mulVec a)) := by
    intro a ha
    have h_analytic_hyp_18 : H.mulVec a ≠ 0 := zmod_ne_zero_lem_64 h ha
    obtain ⟨β, h_mem_hyp_1822, hβ⟩ := h_le_hyp_7008 0 p (H.mulVec a) h_analytic_hyp_18
    obtain ⟨D₁, h_le_hyp_11480⟩ := log_height_discr_finrank_exists_lem 0 a (fun n => ⟨β n, h_mem_hyp_1822 n⟩) ha hβ
    obtain ⟨D₂, h_le_hyp_440⟩ := coreArithmeticDef_2634 0 (G⁻¹.mulVec (H.mulVec a)) (fun n => ⟨β n, h_mem_hyp_1822 n⟩) (polynomial_rings_eq_lem_496 a ha)
      (by rw [h_eq_hyp_696 a]; exact hβ)
    have hle := le_trans (le_min (h_le_hyp_11480 (max D₁ D₂) (le_max_left _ _))
      (h_le_hyp_440 (max D₁ D₂) (le_max_right _ _))) (ν.map_sub _ _)
    rw [sub_sub_sub_cancel_right, ← sub_mul, ← map_sub, ← hd] at hle
    by_contra coeff_ne_zero_of_val_lem
    have core_arithmetic_exists_lem_828 : d a (G⁻¹.mulVec (H.mulVec a)) ≠ 0 := by
      intro h0
      apply coeff_ne_zero_of_val_lem
      have hm : (abelianHeightsDef_274 0 p : L) ≠ 0 :=
        Nat.cast_ne_zero.2 (pow_ne_zero _ (mul_ne_zero (by norm_num) hp0))
      rw [hd] at h0
      exact mul_left_cancel₀ hm (sub_eq_zero.1 h0)
    rw [ν.map_mul, ν.map_pow, hν _ core_arithmetic_exists_lem_828, hx, ← WithTop.coe_nsmul, ← WithTop.coe_add,
      WithTop.coe_le_coe, nsmul_eq_mul] at hle
    have hs := Finset.single_le_sum
      (f := fun matrixLinearDef_184 : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => |(valPrimeSpectrumDef_6 w (d matrixLinearDef_184.1 matrixLinearDef_184.2) : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, G⁻¹.mulVec (H.mulVec a)))
    have habs := le_abs_self (valPrimeSpectrumDef_6 w (d a (G⁻¹.mulVec (H.mulVec a))) : ℝ)
    simp only at hs
    linarith
  obtain ⟨hc₄, h_ne_zero_hyp_1800⟩ := abelian_heights_ne_zero_of_prime_spectrum_lem_2 hΔ core_arithmetic_eq_lem_15176
  have h_step_hyp_63322 : ∀ a, a ≠ 0 →
      G⁻¹.mulVec (H.mulVec a) = a ∨ G⁻¹.mulVec (H.mulVec a) = -a := by
    intro a ha
    have heq := zmodDef_48 a ha
    simp only [zmodDef_116] at heq
    have h_witt_ne_zero_hyp : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).2 hΔ
    have hcc : algebraMap F L W.c₄ * algebraMap F L W.c₆ ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 hc₄) ((map_ne_zero _).2 h_ne_zero_hyp_1800)
    have hx0 := add_right_cancel (mul_left_cancel₀ hcc ((div_left_inj' h_witt_ne_zero_hyp).1 heq))
    have coeff_ne_zero_of_val_lem : ∀ c, c ≠ 0 → P.e c ≠ 0 := fun c hc h0 =>
      hc (P.inj_eq_lem_460 (h0.trans (map_zero P.e).symm))
    rcases abelian_heights_eq_lem_3112 (coeff_ne_zero_of_val_lem a ha) (coeff_ne_zero_of_val_lem _ (polynomial_rings_eq_lem_496 a ha)) hx0 with h1 | h1
    · exact Or.inl (P.inj_eq_lem_460 h1).symm
    · rw [← map_neg] at h1
      have h2 := P.inj_eq_lem_460 h1
      exact Or.inr (neg_eq_iff_eq_neg.2 h2).symm
  have matrix_linear_exists_lem_288 : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
      H.mulVec a = U.mulVec (G.mulVec a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    rcases h_step_hyp_63322 a ha with hb | hb
    · exact ⟨1, by simp, (h_eq_hyp_696 a).symm.trans (by rw [hb, Matrix.one_mulVec])⟩
    · exact ⟨-1, by simp, (h_eq_hyp_696 a).symm.trans
        (by rw [hb, Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.one_mulVec])⟩
  obtain ⟨U, hU, h_le_hyp_1604⟩ := h_step_hyp_9506 p _ H G (by omega) (Finset.card_le_two.trans (by norm_num)) matrix_linear_exists_lem_288
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, Or.inl rfl, by rw [h_le_hyp_1604, one_mul, one_smul]⟩
  · rw [Finset.mem_singleton.1 hU] at h_le_hyp_1604
    exact ⟨-1, Or.inr rfl, by rw [h_le_hyp_1604, neg_one_mul, neg_one_smul]⟩

end Corollaries
