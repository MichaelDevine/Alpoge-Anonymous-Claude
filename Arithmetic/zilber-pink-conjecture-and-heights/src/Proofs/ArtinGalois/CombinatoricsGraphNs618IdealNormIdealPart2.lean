module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616
public import Proofs.ArtinGalois.CombinatoricsGraphNs618IdealNormIdeal
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisGaloisPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2858
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem IdealNormIdealInjStruct (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 ∧
      Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C ∧ 2 ≤ Fintype.card C ∧
      (Fintype.card C : ℝ) ≤ sc.T ∧ Function.Injective (fun v => p.1.ι (σ • ul v)) ∧
      (∀ v (n : ℤ), n < 0 → σ • ul v ≠ (n : 𝓞 L)) ∧ ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
  have hb := CoreArithmeticNs134.artin_galois_prop_of_galois_lem_18 w.val_fld_6436 1
  obtain ⟨C, hC, c₀, ul, h0, hinj, -, hcard, h2, h_step_hyp_7268, hneg⟩ := PolynomialRingsNs2332.IdealNormIdealInjStruct _ hb p
  obtain ⟨hnorm, hf1, hfd⟩ := ideal_norm_ideal_finrank_le_lem_8 p
  have hd : Module.finrank ℚ L = Fintype.card w.D := Module.finrank_eq_card_basis w.b
  have h_le_hyp_15374 : (1 : ℝ) ≤ val_fld_3224 := le_trans (by norm_num) K.prop_fld_1224
  have hP1 : (1 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast p.1.P.2.one_lt.le
  have h_eq_hyp_4996 : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ val_fld_3224 := K.abs_eq_zero_lem_264
  have h_card_le_hyp_260 : (Fintype.card C : ℝ) ≤ val_fld_3224 := by
    have e : (Fintype.card C : ℝ) = ((p.1.P : ℕ) : ℝ) ^ idealNormIdealIdealDef L p.1.P p.1.prime_eventually_lem := by
      rw [hcard, hnorm]; push_cast; rfl
    rw [e]
    calc ((p.1.P : ℕ) : ℝ) ^ idealNormIdealIdealDef L p.1.P p.1.prime_eventually_lem ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D :=
          pow_le_pow_right₀ hP1 (hd ▸ hfd)
      _ ≤ val_fld_3224 := h_eq_hyp_4996
  have h_le_hyp_6890 : val_fld_3224 ≤ sc.T := by
    rw [K.T_eq]
    calc val_fld_3224 = val_fld_3224 ^ 1 := (pow_one _).symm
      _ ≤ val_fld_3224 ^ 30 := pow_le_pow_right₀ h_le_hyp_15374 (by norm_num)
  have h_lt_hyp_842 : 1 ≤ Fintype.card w.D := by
    rw [← hd]; exact Module.finrank_pos
  have h_abs_le_hyp_186 : ((p.1.P : ℕ) : ℝ) ≤ val_fld_3224 := by
    calc ((p.1.P : ℕ) : ℝ) = ((p.1.P : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 h_lt_hyp_842
      _ ≤ val_fld_3224 := h_eq_hyp_4996
  have hc1 : 1 ≤ w.artinGaloisDef_1328 := hb.one_le
  have h_eq_hyp_3754 : w.artinGaloisDef_1328 ^ 5 ≤ val_fld_3224 :=
    le_trans (pow_le_pow_right₀ hc1 (by norm_num)) K.artin_galois_le_lem_1856
  refine ⟨C, hC, Classical.decEq C, c₀, ul, h0, ?_, h2, le_trans h_card_le_hyp_260 h_le_hyp_6890, inj_eq_lem_204 p K.frob hinj,
    ?_, ?_⟩
  · rw [hcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  · intro v n hn h
    have h_step_hyp_12912 : σ • ((n : ℤ) : 𝓞 L) = (n : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ _ σ) n
    have core_arithmetic_eq_lem_15176 : ul v = (n : 𝓞 L) := by
      rw [← h_step_hyp_12912] at h
      exact MulAction.injective σ h
    have := hneg v n core_arithmetic_eq_lem_15176
    omega
  · intro v
    have val_fld_2864 : (0 : ℝ) ≤ val_fld_3224 := le_trans zero_le_one h_le_hyp_15374
    calc NumberField.house (ul v : L) ≤ w.artinGaloisDef_1328 ^ 5 * ((p.1.P : ℕ) : ℝ) := h_step_hyp_7268 v
      _ ≤ val_fld_3224 * val_fld_3224 := mul_le_mul h_eq_hyp_3754 h_abs_le_hyp_186 (by positivity) val_fld_2864
      _ = val_fld_3224 ^ 2 := by ring
      _ ≤ val_fld_3224 ^ (30 * 62) := pow_le_pow_right₀ h_le_hyp_15374 (by norm_num)
      _ = sc.T ^ 62 := by rw [K.T_eq, pow_mul]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2858
