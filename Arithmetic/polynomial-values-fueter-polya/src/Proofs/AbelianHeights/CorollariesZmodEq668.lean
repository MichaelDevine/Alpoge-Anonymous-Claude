module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPred18
public import Proofs.CoreArithmetic.CorollariesHelpersZmodEq270
import Proofs.AbelianHeights.CorollariesZmodNeZeroPart3
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart21

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma zmod_eq_lem_668 {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma matrix_det_eq_of_prime_lem (c : ℕ) : ∃ (l : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ),
    l.Prime ∧ A.det = l ∧ CoreArithmeticNs3616 A (abelianHeightsDef_154 c) (abelianHeightsDef_154 c) := by
  by_cases hc : c = 0
  · refine ⟨3, !![1, -1; 1, 2], Nat.prime_three, by simp [Matrix.det_fin_two_of],
      by simp [Matrix.det_fin_two_of], ?_⟩
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [abelianHeightsDef_154, hc, ↓reduceIte, UpperHalfPlane.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    apply Complex.ext <;> simp <;> nlinarith [h3]
  · refine ⟨2, !![1, -1; 1, 1], Nat.prime_two, by simp [Matrix.det_fin_two_of],
      by simp [Matrix.det_fin_two_of], ?_⟩
    simp only [abelianHeightsDef_154, hc, ↓reduceIte, UpperHalfPlane.coe_I, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    apply Complex.ext <;> simp

private lemma abelian_heights_prop_of_prime_lem_52 {p : ℕ} [Fact p.Prime] {y : ℂ}
    (hy : y ∈ matrixZmodPrimeDef p) : IsIntegral ℤ y := by
  have hle : matrixZmodPrimeDef p ≤ (integralClosure ℤ ℂ).toSubring := by
    unfold matrixZmodPrimeDef
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have deriv_coeff_nat_deg_le_lem_6 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    show IsIntegral ℤ _
    refine ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [deriv_coeff_nat_deg_le_lem_6]
  exact hle hy

private lemma val_eq_of_prime_spectrum_ideal_lem_2 {M : Type} [Field M] [NumberField M] {p : ℕ}
    {w' : HeightOneSpectrum (𝓞 M)} (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) {n : ℕ}
    (hn : n ∣ 6 * p) : w'.valuation M (n : M) = 1 := by
  obtain ⟨k, hk⟩ := hn
  rw [← map_natCast (algebraMap (𝓞 M) M), HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro h
  exact hw' (by rw [hk, Nat.cast_mul]; exact w'.asIdeal.mul_mem_right _ h)

theorem abelian_heights_prop_of_prime_spectrum_ideal_lem_8 (hT : AbelianHeightsStruct128) {M : Type} [Field M]
    [NumberField M] (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) (c : ℕ)
    (g : SL(2, ℤ)) (Ξ : (Fin 2 → ZMod p) → M)
    (h_step_hyp_60028 : ∀ v, v ≠ 0 → ιM (Ξ v) = abelianHeightsDef_274 (IsPrimeSpectrumEqZeroPred c) p *
      absZmodDef_24 (IsPrimeSpectrumEqZeroPred c) p v (g • abelianHeightsDef_154 c))
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U : SL(2, ℤ), U • (g • abelianHeightsDef_154 c) = g • abelianHeightsDef_154 c →
      b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    w'.valuation M (Ξ a - Ξ b) = 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set k := IsPrimeSpectrumEqZeroPred c with hk
  set τ := abelianHeightsDef_154 c with hτ
  have hpre : ∀ v : Fin 2 → ZMod p, ∃ v', (g.1.map ((↑) : ℤ → ZMod p)).mulVec v' = v := fun v =>
    ⟨(g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec v, by rw [← zmod_eq_lem_668, mul_inv_cancel]; simp⟩
  obtain ⟨a', rfl⟩ := hpre a
  obtain ⟨b', rfl⟩ := hpre b
  have ha' : a' ≠ 0 := fun h => ha (by rw [h, Matrix.mulVec_zero])
  have hb' : b' ≠ 0 := fun h => hb (by rw [h, Matrix.mulVec_zero])
  have hab' : ∀ U ∈ combinatoricsGraphDef_220 c, b' ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a' := by
    intro U hU h_subset_hyp_30
    have hfix : (g * U * g⁻¹) • (g • τ) = g • τ := by
      rw [mul_smul, mul_smul, inv_smul_smul, (combinatorics_graph_iff_lem_502 c U).2 hU]
    apply hab _ hfix
    rw [h_subset_hyp_30]
    simp only [← zmod_eq_lem_668, inv_mul_cancel_right]
  obtain ⟨coeff_ne_zero_of_val_lem, m, hm⟩ :=
    core_arithmetic_prop_of_prime_zmod_lem_24 core_arithmetic_eq_lem_788 ha' hb' hab'
  have h_step_hyp_58148 : ιM (Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a')) =
      abelianHeightsDef_274 k p * absZmodDef_24 k p a' τ := by
    rw [h_step_hyp_60028 _ ha, hT.val_fld_6510]
  have h_step_hyp_59442 : ιM (Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b')) =
      abelianHeightsDef_274 k p * absZmodDef_24 k p b' τ := by
    rw [h_step_hyp_60028 _ hb, hT.val_fld_6510]
  obtain ⟨l, A, hl, hA, h_mem_hyp_3518⟩ := matrix_det_eq_of_prime_lem c
  have h_mem_hyp_3048 : IsIntegral ℤ (discrMatrixDef (g • τ)) := by
    rw [(hT.card_prod_le_lem_2.2 τ (g • τ)).2 ⟨g, rfl⟩ |>.symm]
    exact combinatorics_graph_prop_of_matrix_det_lem_2 hT hl hA h_mem_hyp_3518
  have hint : ∀ v, v ≠ 0 → w'.valuation M (Ξ v) ≤ 1 := by
    intro v core_arithmetic_eq_lem_15176
    have hC : IsIntegral ℤ (ιM.toIntAlgHom (Ξ v)) := by
      rw [RingHom.toIntAlgHom_apply, h_step_hyp_60028 v core_arithmetic_eq_lem_15176]
      exact abelian_heights_prop_of_prime_zmod_lem_6 hT k p h_mem_hyp_3048 core_arithmetic_eq_lem_15176
    exact w'.valuation_le_one (K := M)
      (⟨Ξ v, (isIntegral_algHom_iff _ ιM.injective).1 hC⟩ : 𝓞 M)
  have h_val_hyp_164 : w'.valuation M ((6 * p : ℕ) : M) = 1 := val_eq_of_prime_spectrum_ideal_lem_2 hw' dvd_rfl
  have h_step_hyp_63228 : w'.valuation M (abelianHeightsDef_274 k p : M) = 1 := by
    rw [abelianHeightsDef_274, Nat.cast_pow, map_pow, show 12 * p = 2 * (6 * p) by ring, Nat.cast_mul,
      map_mul, val_eq_of_prime_spectrum_ideal_lem_2 hw' (Dvd.dvd.mul_right (by norm_num) p), h_val_hyp_164,
      one_mul, one_pow]
  set d : M := Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b') -
    Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a') with hd
  have hμ0 : ((abelianHeightsDef_274 k p : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (by positivity))
  have h_prod_ne_zero_hyp_6 : absZmodDef_24 k p b' τ - absZmodDef_24 k p a' τ ≠ 0 := sub_ne_zero.2 coeff_ne_zero_of_val_lem
  have h_step_hyp_47624 : ιM d = abelianHeightsDef_274 k p * (absZmodDef_24 k p b' τ - absZmodDef_24 k p a' τ) := by
    rw [hd, map_sub, h_step_hyp_58148, h_step_hyp_59442]
    ring
  have core_arithmetic_exists_lem_828 : d ≠ 0 := fun h => by
    have h' := h_step_hyp_47624
    rw [h, map_zero] at h'
    exact mul_ne_zero hμ0 h_prod_ne_zero_hyp_6 h'.symm
  set y : M := (abelianHeightsDef_274 k p : M) * ((6 * p : ℕ) : M) ^ m / d with hy
  have h_step_hyp_61502 : ιM y = (6 * p : ℂ) ^ m / (absZmodDef_24 k p b' τ - absZmodDef_24 k p a' τ) := by
    rw [hy, map_div₀, map_mul, map_pow, map_natCast, map_natCast, h_step_hyp_47624]
    push_cast
    field_simp
  have h_step_hyp_7018 : IsIntegral ℤ (ιM y) := by
    have : Algebra.IsIntegral ℤ (matrixZmodPrimeDef p) := ⟨fun z =>
      (isIntegral_algHom_iff (matrixZmodPrimeDef p).subtype.toIntAlgHom Subtype.val_injective).1
        (abelian_heights_prop_of_prime_lem_52 z.2)⟩
    rw [h_step_hyp_61502]
    exact isIntegral_trans _ hm
  have hy1 : w'.valuation M y ≤ 1 :=
    w'.valuation_le_one (K := M) (⟨y, (isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective).1 h_step_hyp_7018⟩ : 𝓞 M)
  have hdy : d * y = (abelianHeightsDef_274 k p : M) * ((6 * p : ℕ) : M) ^ m := by
    rw [hy, mul_div_cancel₀ _ core_arithmetic_exists_lem_828]
  have IsSumExistsPred28 : 1 ≤ w'.valuation M d := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w'.valuation M) hdy
    rw [map_mul, map_mul, map_pow, h_step_hyp_63228, h_val_hyp_164, one_pow, one_mul] at h
    exact (mul_lt_one_of_lt_of_le hlt hy1).ne h
  have hle : w'.valuation M d ≤ 1 :=
    ((w'.valuation M).map_sub _ _).trans (max_le (hint _ hb) (hint _ ha))
  rw [Valuation.map_sub_swap]
  exact le_antisymm hle IsSumExistsPred28

end Corollaries
