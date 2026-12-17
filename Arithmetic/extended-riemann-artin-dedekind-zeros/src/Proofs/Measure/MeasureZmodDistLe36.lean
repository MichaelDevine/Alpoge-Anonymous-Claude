module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureIntegrableZmodLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}

theorem dist_le_of_zmod_lem_6 (J : w.AuxNs3805 sc q a) (J' : w.AuxNs3805 sc q b) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) :
    dist (J.Y X) (J'.Y X) ≤ √(nnrealDef_188 sc.n a b) + 20 * √(sc.e * sc.T) := by
  have h1 := J.le_of_nnreal_lem_24 w hX
  have h2 := J'.le_of_nnreal_lem_24 w hX
  have h3 := J.aux_le_lem_3977 w J' hX
  have hd := dist_lem (J.Y X) (J'.Y X)
  have he : 0 ≤ sc.e * sc.T := by have := sc.aux_sym_1729; have := sc.aux_sym_5686; positivity
  unfold nnrealDef_188
  set D := integralNnrealFinsetDef sc.n a a + integralNnrealFinsetDef sc.n b b - 2 * integralNnrealFinsetDef sc.n a b with hD
  have hsq : dist (J.Y X) (J'.Y X) ^ 2 ≤ D + 400 * (sc.e * sc.T) := by
    rw [hd, hD]
    have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
    nlinarith
  have hs1 := Real.sqrt_nonneg D
  have aux_sym_4074 := Real.sqrt_nonneg (sc.e * sc.T)
  have h_step_49251 := Real.sq_sqrt he
  have h_step_19628 : D ≤ √D ^ 2 := by
    rcases le_or_gt 0 D with h0 | h0
    · rw [Real.sq_sqrt h0]
    · nlinarith [sq_nonneg (√D)]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  nlinarith

theorem dist_le_of_zmod_log_lem_15 {Q : ℕ} [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : auxDef_12108 sc)
    (aux_sym_2264 : w.AuxNs3805 sc Q a) (aux_sym_10635 : w.AuxNs3805 sc Q b)
    (aux_sym_5531 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • (a + b))) {h_step_49150 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • (a + b))} (h_step_6966 : ZmodNnrealStruct h_step_49150)
    {ζ : ZmodDistLogStruct2 w sc q a} {ζ' : ZmodDistLogStruct2 w sc q b} (hζ : ZmodNnrealStruct ζ)
    (hζ' : ZmodNnrealStruct ζ') {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) :
    dist (ζ.Y X) (ζ'.Y X) ≤ √(nnrealDef_188 sc.n a b) + √(2 / sc.T + aux_decl_302 sc 2 ^ 2 / 50) := by
  have h1 := hζ.aux_sym_9005 X hX
  have h2 := hζ'.aux_sym_9005 X hX
  have h3 := le_of_zmod_log_lem_10 hQ h_step_49029 hT aux_sym_2264 aux_sym_10635 aux_sym_5531 h_step_6966 hζ hζ' hX
  have hd := dist_lem (ζ.Y X) (ζ'.Y X)
  have hT : 0 < sc.T := by have := sc.aux_sym_5686; linarith
  have hc : 0 ≤ aux_decl_302 sc 1 := by unfold aux_decl_302; positivity
  have he : 0 ≤ 2 / sc.T + aux_decl_302 sc 2 ^ 2 / 50 := by positivity
  unfold nnrealDef_188
  set D := integralNnrealFinsetDef sc.n a a + integralNnrealFinsetDef sc.n b b - 2 * integralNnrealFinsetDef sc.n a b with hD
  set E := 2 / sc.T + aux_decl_302 sc 2 ^ 2 / 50 with hE
  have hsq : dist (ζ.Y X) (ζ'.Y X) ^ 2 ≤ D + E := by
    rw [hd, hD, hE]
    have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
    have : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    nlinarith
  have hs1 := Real.sqrt_nonneg D
  have aux_sym_4074 := Real.sqrt_nonneg E
  have h_step_49251 := Real.sq_sqrt he
  have h_step_19628 : D ≤ √D ^ 2 := by
    rcases le_or_gt 0 D with h0 | h0
    · rw [Real.sq_sqrt h0]
    · nlinarith [sq_nonneg (√D)]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  nlinarith

end aux_sym_10207.aux_sym_7357
