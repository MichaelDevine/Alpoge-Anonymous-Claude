module
public import Proofs.MatrixLinear.ConvexMeasureNs62LinearMvpolyPoly812
public import Proofs.AbelianHeights.CorollariesZmodEq778
public import Proofs.CoreArithmetic.CorollariesHelpersZmodEq270
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraph220
import Proofs.AbelianHeights.CorollariesAbelianHeights82
import Proofs.CoreArithmetic.CorollariesCoreArithmetic1850
import Proofs.CoreArithmetic.CorollariesCoreArithmetic576
import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart2
import Proofs.CoreArithmetic.CorollariesMatrixCardZmod
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart21
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart26
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart17
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart51
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section ConvexMeasureNs1966

private theorem abelian_heights_eq_lem_1302 : IsMvpolyPolySumExistsPred4 :=
  matrix_linear_eq_lem_8756 core_arithmetic_eq_lem_788

private theorem zmod_eq_lem_478 : IsAbelianHeightsEqPred250 := core_arithmetic_eq_lem_15306.2.2.2

private lemma matrix_linear_eq_of_matrix_lem_248 {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

private lemma zmod_eq_lem_1190 {p : ℕ} (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
  rw [← matrix_linear_eq_of_matrix_lem_248, mul_inv_cancel]
  simp

private lemma zmod_eq_lem_534 {p : ℕ} (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
  rw [← matrix_linear_eq_of_matrix_lem_248, inv_mul_cancel]
  simp

private lemma zmod_ne_zero_lem_92 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    g.1.map ((↑) : ℤ → ZMod p) *ᵥ b ≠ 0 := by
  intro h
  apply hb
  have := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simpa only [mulVec_mulVec, zmod_eq_lem_534, one_mulVec, mulVec_zero] using this

private lemma zmod_eq_of_prime_lem_8 (k : Fin 3) {p : ℕ} [Fact p.Prime] (g : SL(2, ℤ))
    (b : Fin 2 → ZMod p) (τ : ℍ) :
    absZmodDef_24 k p b (g • τ) = absZmodDef_24 k p ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ b) τ := by
  have h := abelian_heights_eq_lem_1520 k p g ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ b) τ
  rwa [mulVec_mulVec, zmod_eq_lem_1190, one_mulVec] at h

end ConvexMeasureNs1966

section h_step_hyp_43856

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma val_iff_lem_412 (x : L) : 0 ≤ valPrimeSpectrumDef_6 w x ↔ w.valuation L x ≤ 1 := by
  unfold valPrimeSpectrumDef_6
  by_cases hx : w.valuation L x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma val_iff_lem_368 {x : L} (hx : x ≠ 0) : 0 < valPrimeSpectrumDef_6 w x ↔ w.valuation L x < 1 := by
  have coeff_ne_zero_of_val_lem : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold valPrimeSpectrumDef_6
  rw [neg_pos, WithZero.log_lt_iff_lt_exp coeff_ne_zero_of_val_lem, WithZero.exp_zero]

private lemma artin_galois_eq_lem_7778 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma val_le_lem_128 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (n : 𝓞 L)

theorem val_eq_lem_50 {p : ℕ} (hp : p ≠ 0) (h_le_hyp_9434 : valPrimeSpectrumDef_6 w (6 * p : L) = 0) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 ∧ w.valuation L (p : L) = 1 := by
  have coeff_ne_zero_of_val_lem : w.valuation L (6 * p : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp))
  have core_arithmetic_eq_lem_23628 : w.valuation L (6 * p : L) = 1 := by
    unfold valPrimeSpectrumDef_6 at h_le_hyp_9434
    rw [← WithZero.exp_log coeff_ne_zero_of_val_lem, neg_eq_zero.1 h_le_hyp_9434, WithZero.exp_zero]
  have h2 : w.valuation L (2 : L) ≤ 1 := by exact_mod_cast val_le_lem_128 w 2
  have h3 : w.valuation L (3 : L) ≤ 1 := by exact_mod_cast val_le_lem_128 w 3
  have h_le_hyp_6996 : w.valuation L (3 * p : L) ≤ 1 := by exact_mod_cast val_le_lem_128 w (3 * p)
  have h2' : w.valuation L (2 : L) = 1 :=
    artin_galois_eq_lem_7778 h2 h_le_hyp_6996 (by rw [← map_mul, show (2 : L) * (3 * p) = 6 * p by ring, core_arithmetic_eq_lem_23628])
  have h_val_hyp_238 : w.valuation L (3 * p : L) = 1 :=
    artin_galois_eq_lem_7778 h_le_hyp_6996 h2 (by rw [← map_mul, show (3 * p : L) * 2 = 6 * p by ring, core_arithmetic_eq_lem_23628])
  rw [map_mul] at h_val_hyp_238
  exact ⟨h2', artin_galois_eq_lem_7778 h3 (val_le_lem_128 w p) h_val_hyp_238,
    artin_galois_eq_lem_7778 (val_le_lem_128 w p) h3 (by rw [mul_comm]; exact h_val_hyp_238)⟩

end h_step_hyp_43856

theorem val_le_of_prime_spectrum_prime_lem_4 {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ}
    {w : HeightOneSpectrum (𝓞 L)} {p : ℕ} [Fact p.Prime] {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    matrixZmodPrimeDef p ≤ (w.valuation L).integer.map ι := by
  unfold matrixZmodPrimeDef
  refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
  have hι := hζ.map_of_injective ι.injective
  have deriv_coeff_nat_deg_le_lem_6 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one deriv_coeff_nat_deg_le_lem_6
  refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
  change w.valuation L (ζ ^ i) ≤ 1
  rw [map_pow]
  refine pow_le_one' (not_lt.1 fun h => ?_) _
  have h1 := one_lt_pow' h (Fact.out : p.Prime).ne_zero
  rw [← map_pow, hζ.pow_eq_one, map_one] at h1
  exact lt_irrefl _ h1

section SchemesCurvesNs66

variable {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ} {w : HeightOneSpectrum (𝓞 L)}
  {K : Subfield ℂ} {hK : ∀ x : L, ι x ∈ K} {v' : Valuation K ℝ≥0}

private lemma val_iff_lem_206 (schemes_curves_eq_lem_3492 : IsPrimeSpectrumPropPred2 ι w K hK v') (x : L) :
    v' ⟨ι x, hK x⟩ ≤ 1 ↔ w.valuation L x ≤ 1 := by
  by_cases hx : x = 0
  · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx])
    rw [e]
    simp [hx]
  · rw [schemes_curves_eq_lem_3492 x hx, zpow_le_one_iff_right₀ one_lt_two, neg_nonpos, val_iff_lem_412]

private lemma val_iff_lem_238 (schemes_curves_eq_lem_3492 : IsPrimeSpectrumPropPred2 ι w K hK v') (x : L) :
    v' ⟨ι x, hK x⟩ < 1 ↔ w.valuation L x < 1 := by
  by_cases hx : x = 0
  · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx])
    rw [e]
    simp [hx]
  · rw [schemes_curves_eq_lem_3492 x hx, zpow_lt_one_iff_right₀ one_lt_two, neg_neg_iff_pos, val_iff_lem_368 w hx]

private lemma abelian_heights_eq_of_val_lem_12 (schemes_curves_eq_lem_3492 : IsPrimeSpectrumPropPred2 ι w K hK v') {x : L} (hx : w.valuation L x = 1) :
    v' ⟨ι x, hK x⟩ = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  rw [schemes_curves_eq_lem_3492 x hx0]
  simp [valPrimeSpectrumDef_6, hx]

private lemma abelian_heights_le_of_prime_lem_4 (schemes_curves_eq_lem_3492 : IsPrimeSpectrumPropPred2 ι w K hK v') {p : ℕ} [Fact p.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) : ∀ z ∈ matrixZmodPrimeDef p, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 (val_le_of_prime_spectrum_prime_lem_4 (ι := ι) (w := w) hζ hz)
  exact ⟨hK y, (val_iff_lem_206 schemes_curves_eq_lem_3492 y).2 hy⟩

private lemma abelian_heights_eq_of_prime_lem_22 (schemes_curves_eq_lem_3492 : IsPrimeSpectrumPropPred2 ι w K hK v') {p : ℕ} [Fact p.Prime]
    (h_le_hyp_9434 : valPrimeSpectrumDef_6 w (6 * p : L) = 0) (k : Fin 3) : v' (abelianHeightsDef_274 k p : K) = 1 := by
  obtain ⟨h2, h3, hp⟩ := val_eq_lem_50 w (Fact.out : p.Prime).ne_zero h_le_hyp_9434
  have h12 : w.valuation L (12 : L) = 1 := by
    rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, h2, h3]
    simp
  have hm : w.valuation L (abelianHeightsDef_274 k p : L) = 1 := by
    simp [abelianHeightsDef_274, h12, hp]
  have e : (abelianHeightsDef_274 k p : K) = ⟨ι (abelianHeightsDef_274 k p : L), hK _⟩ :=
    Subtype.ext (by simp)
  rw [e]
  exact abelian_heights_eq_of_val_lem_12 schemes_curves_eq_lem_3492 hm

end SchemesCurvesNs66

variable {L : Type} [Field L] [NumberField L]

theorem abelian_heights_eq_zero_of_prime_spectrum_prime_lem_4 (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) [Fact p.Prime] :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), IsPrimeSpectrumPropPred2 ι w K hK v' ∧
      ∀ c : ℕ, (c = 0 ∨ c = 1728) → IsPrimeSpectrumZmodMemPred K p c := by
  have h_step_hyp_20798 := core_arithmetic_eq_lem_23338 abelian_heights_eq_lem_1302 core_arithmetic_eq_lem_5572
  obtain ⟨S₀, h_eq_hyp_2056, h_step_hyp_34272, h_step_hyp_640⟩ := zmod_mem_of_prime_lem abelian_heights_eq_lem_1520
    core_arithmetic_lt_lem_806 h_step_hyp_20798 abelian_heights_eq_lem_1302 core_arithmetic_eq_lem_25612 zmod_eq_lem_478 p (c := 0) (Or.inl rfl)
  obtain ⟨S₁, hS₁, h_step_hyp_36756, h_measurable_hyp_104⟩ := zmod_mem_of_prime_lem abelian_heights_eq_lem_1520
    core_arithmetic_lt_lem_806 h_step_hyp_20798 abelian_heights_eq_lem_1302 core_arithmetic_eq_lem_25612 zmod_eq_lem_478 p (c := 1728)
    (Or.inr rfl)
  have h_sum_hyp_320 : ∀ s ∈ S₀ ∪ S₁, IsAlgebraic ℚ s := by
    rintro s (hs | hs)
    exacts [h_step_hyp_34272 s hs, h_step_hyp_36756 s hs]
  obtain ⟨K, hK, v', hSK, schemes_curves_eq_lem_3492⟩ := abelian_heights_exists_of_prime_spectrum_lem_4 ι w (S₀ ∪ S₁) (h_eq_hyp_2056.union hS₁) h_sum_hyp_320
  refine ⟨K, hK, v', schemes_curves_eq_lem_3492, fun c hc γ k a b => ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨hSK (Set.mem_union_left _ (h_step_hyp_640 γ k a b).1), hSK (Set.mem_union_left _ (h_step_hyp_640 γ k a b).2)⟩
  · exact ⟨hSK (Set.mem_union_right _ (h_measurable_hyp_104 γ k a b).1),
      hSK (Set.mem_union_right _ (h_measurable_hyp_104 γ k a b).2)⟩

variable {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} {w : HeightOneSpectrum (𝓞 L)} {τ : ℍ} {combinatoricsGraphDef_230 : L}
  {ξ : Fin 3 → (Fin 2 → ZMod p) → L}

theorem val_le_of_zmod_lem (hζ : IsPrimitiveRoot ζ p) (h_le_hyp_9434 : valPrimeSpectrumDef_6 w (6 * p : L) = 0)
    (h_step_hyp_38926 : ι combinatoricsGraphDef_230 = discrMatrixDef τ) (h_step_hyp_29518 : w.valuation L combinatoricsGraphDef_230 ≤ 1) (hξ : ∀ k b, ι (ξ k b) = absZmodDef_24 k p b τ)
    (k : Fin 3) {b : Fin 2 → ZMod p} (hb : b ≠ 0) : w.valuation L (ξ k b) ≤ 1 := by
  obtain ⟨K, hK, v', schemes_curves_eq_lem_3492, -⟩ := abelian_heights_eq_zero_of_prime_spectrum_prime_lem_4 ι w p
  have h₁ : ∀ b, absZmodDef_24 k p b τ ∈ K := fun b => by
    rw [← hξ]
    exact hK _
  have h₀ : ∀ (g : SL(2, ℤ)) b, absZmodDef_24 k p b (g • τ) ∈ K := fun g b => by
    rw [zmod_eq_of_prime_lem_8]
    exact h₁ _
  have hj : discrMatrixDef τ ∈ K := by
    rw [← h_step_hyp_38926]
    exact hK _
  have core_arithmetic_eq_lem_15176 : v' ⟨_, hj⟩ ≤ 1 := by
    have e : (⟨_, hj⟩ : K) = ⟨ι combinatoricsGraphDef_230, hK combinatoricsGraphDef_230⟩ := Subtype.ext h_step_hyp_38926.symm
    rw [e]
    exact (val_iff_lem_206 schemes_curves_eq_lem_3492 combinatoricsGraphDef_230).2 h_step_hyp_29518
  obtain ⟨g, hg⟩ := matrix_linear_exists_of_prime_lem_4 abelian_heights_eq_lem_1520 core_arithmetic_lt_lem_806 abelian_heights_eq_lem_1302 k K v'
    (abelian_heights_le_of_prime_lem_4 schemes_curves_eq_lem_3492 hζ) (abelian_heights_eq_of_prime_lem_22 schemes_curves_eq_lem_3492 h_le_hyp_9434 k) h₁ h₀ hj hj core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_15176 (by simp)
  have h := (hg _ (zmod_ne_zero_lem_92 g hb)).1
  have e : (⟨_, h₀ g _⟩ : K) = ⟨ι (ξ k b), hK _⟩ :=
    Subtype.ext (by
      change absZmodDef_24 k p _ (g • τ) = ι (ξ k b)
      rw [hξ]
      exact abelian_heights_eq_lem_1520 k p g b τ)
  rw [e] at h
  exact (val_iff_lem_206 schemes_curves_eq_lem_3492 _).1 h

private lemma abs_eq_lem_1528 {c : ℕ} (hc : c = 0 ∨ c = 1728) : discrMatrixDef (abelianHeightsDef_154 c) = c := by
  rcases hc with rfl | rfl
  · rw [combinatorics_graph_iff_lem_172, core_arithmetic_eq_zero_lem_18, Nat.cast_zero]
  · have e : abelianHeightsDef_154 1728 = UpperHalfPlane.I := by simp [abelianHeightsDef_154]
    rw [e, matrix_linear_eq_lem_4524, Nat.cast_ofNat]

private lemma val_le_of_prime_spectrum_lem_26 {K : Subfield ℂ} (v' : Valuation K ℝ≥0) {A : Subring ℂ}
    (hA : ∀ z ∈ A, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1) {y : ℂ} (hy : y ∈ K) (hint : IsIntegral A y) :
    v' ⟨y, hy⟩ ≤ 1 := by
  let f : A →+* v'.integer :=
    { toFun := fun z => ⟨⟨z, (hA z z.2).1⟩, (hA z z.2).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨Q, h_eq_hyp_5318, hQ⟩ := hint
  have hint' : IsIntegral v'.integer (⟨y, hy⟩ : K) := by
    refine ⟨Q.map f, h_eq_hyp_5318.map f, Subtype.val_injective ?_⟩
    change K.subtype (Polynomial.eval₂ (algebraMap v'.integer K) ⟨y, hy⟩ (Q.map f)) = K.subtype 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero]
    exact hQ
  exact (Valuation.integer.integers v').mem_of_integral hint'

theorem abelian_heights_prop_of_matrix_val_lem (hp : 7 ≤ p) (hζ : IsPrimitiveRoot ζ p)
    (h_le_hyp_9434 : valPrimeSpectrumDef_6 w (6 * p : L) = 0) (h_step_hyp_38926 : ι combinatoricsGraphDef_230 = discrMatrixDef τ) (hξ : ∀ k b, ι (ξ k b) = absZmodDef_24 k p b τ)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : w.valuation L (combinatoricsGraphDef_230 - c) < 1) {σ : L →+* L}
    (hσ : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (h_eq_hyp_7724 : ∀ k b, σ (ξ k b) = ξ k (M *ᵥ b))
    (hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0) :
    ∃ g U : SL(2, ℤ), U ∈ combinatoricsGraphDef_220 c ∧ M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨K, hK, v', schemes_curves_eq_lem_3492, h_step_hyp_12114⟩ := abelian_heights_eq_zero_of_prime_spectrum_prime_lem_4 ι w p
  have h_step_hyp_998 := h_step_hyp_12114 c hc
  set k := IsPrimeSpectrumEqZeroPred c with hk
  set τ₀ := abelianHeightsDef_154 c with h_step_hyp_15398
  have h_step_hyp_55666 : discrMatrixDef τ₀ = c := abs_eq_lem_1528 hc
  have h₁ : ∀ b, absZmodDef_24 k p b τ ∈ K := fun b => by
    rw [← hξ]
    exact hK _
  have h₀ : ∀ (g : SL(2, ℤ)) b, absZmodDef_24 k p b (g • τ₀) ∈ K := fun g b => (h_step_hyp_998 g k b b).1
  have hj₁ : discrMatrixDef τ ∈ K := by
    rw [← h_step_hyp_38926]
    exact hK _
  have prop_fld_236 : discrMatrixDef τ₀ ∈ K := by
    rw [h_step_hyp_55666, ← map_natCast ι c]
    exact hK _
  have h_step_hyp_22396 : w.valuation L (c : L) ≤ 1 := val_le_lem_128 w c
  have h_step_hyp_29518 : w.valuation L combinatoricsGraphDef_230 ≤ 1 := by
    have e : combinatoricsGraphDef_230 = (combinatoricsGraphDef_230 - c) + c := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hjc.le h_step_hyp_22396)
  have hv₁ : v' ⟨_, hj₁⟩ ≤ 1 := by
    have e : (⟨_, hj₁⟩ : K) = ⟨ι combinatoricsGraphDef_230, hK combinatoricsGraphDef_230⟩ := Subtype.ext h_step_hyp_38926.symm
    rw [e]
    exact (val_iff_lem_206 schemes_curves_eq_lem_3492 _).2 h_step_hyp_29518
  have hv₀ : v' ⟨_, prop_fld_236⟩ ≤ 1 := by
    have e : (⟨_, prop_fld_236⟩ : K) = ⟨ι (c : L), hK _⟩ := Subtype.ext (by simp [h_step_hyp_55666])
    rw [e]
    exact (val_iff_lem_206 schemes_curves_eq_lem_3492 _).2 h_step_hyp_22396
  have hd : v' (⟨_, hj₁⟩ - ⟨_, prop_fld_236⟩) < 1 := by
    have e : (⟨_, hj₁⟩ - ⟨_, prop_fld_236⟩ : K) = ⟨ι (combinatoricsGraphDef_230 - c), hK _⟩ :=
      Subtype.ext (by simp [h_step_hyp_38926, h_step_hyp_55666])
    rw [e]
    exact (val_iff_lem_238 schemes_curves_eq_lem_3492 _).2 hjc
  obtain ⟨g, hg⟩ := matrix_linear_exists_of_prime_lem_4 abelian_heights_eq_lem_1520 core_arithmetic_lt_lem_806 abelian_heights_eq_lem_1302 k K v'
    (abelian_heights_le_of_prime_lem_4 schemes_curves_eq_lem_3492 hζ) (abelian_heights_eq_of_prime_lem_22 schemes_curves_eq_lem_3492 h_le_hyp_9434 k) h₁ h₀ hj₁ prop_fld_236 hv₁ hv₀ hd
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := g.1.map ((↑) : ℤ → ZMod p) with hG
  set ArtinGaloisNs1534 : Matrix (Fin 2) (Fin 2) (ZMod p) := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with h_step_hyp_31806
  have h_step_hyp_8310 : G * ArtinGaloisNs1534 = 1 := zmod_eq_lem_1190 g
  have h_ne_zero_hyp_952 : ∀ b, b ≠ 0 → ArtinGaloisNs1534 *ᵥ b ≠ 0 := fun b hb => zmod_ne_zero_lem_92 g⁻¹ hb
  have h_step_hyp_28838 : ∀ b, absZmodDef_24 k p b (g • τ₀) = absZmodDef_24 k p (ArtinGaloisNs1534 *ᵥ b) τ₀ :=
    fun b => zmod_eq_of_prime_lem_8 k g b τ₀
  have hint : ∀ b, b ≠ 0 → w.valuation L (ξ k b) ≤ 1 := by
    intro b hb
    obtain ⟨hle, hlt⟩ := hg b hb
    have e : (⟨ι (ξ k b), hK _⟩ : K) = (⟨_, h₁ b⟩ - ⟨_, h₀ g b⟩) + ⟨_, h₀ g b⟩ := by
      rw [sub_add_cancel]
      exact Subtype.ext (hξ k b)
    have h1 : v' ⟨ι (ξ k b), hK _⟩ ≤ 1 := by
      rw [e]
      exact (v'.map_add _ _).trans (max_le hlt.le hle)
    exact (val_iff_lem_206 schemes_curves_eq_lem_3492 _).1 h1
  have h_eq_hyp_3334 : ∀ a, a ≠ 0 → v' (⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩) < 1 := by
    intro a ha
    have e : (⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩ : K) = ⟨ι (ξ k (M *ᵥ a) - ξ k a), hK _⟩ :=
      Subtype.ext (by simp [hξ])
    rw [e, val_iff_lem_238 schemes_curves_eq_lem_3492]
    have := hσ _ (hint a ha)
    rwa [h_eq_hyp_7724] at this
  have h_step_hyp_16442 : v' ((6 * p : ℕ) : K) = 1 := by
    obtain ⟨h2, h3, h_eq_hyp_6708⟩ := val_eq_lem_50 w hp0 h_le_hyp_9434
    have hw : w.valuation L ((6 * p : ℕ) : L) = 1 := by
      push_cast
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, map_mul, h2, h3, h_eq_hyp_6708]
      simp
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ :=
      Subtype.ext (by
        show _ = ι _
        rw [map_natCast]
        norm_cast)
    rw [e]
    exact abelian_heights_eq_of_val_lem_12 schemes_curves_eq_lem_3492 hw
  have hsep : ∀ a, a ≠ 0 → ∃ U ∈ combinatoricsGraphDef_220 c,
      ArtinGaloisNs1534 *ᵥ (M *ᵥ a) = (U.1.map ((↑) : ℤ → ZMod p)) *ᵥ (ArtinGaloisNs1534 *ᵥ a) := by
    intro a ha
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    obtain ⟨hne', m, hy⟩ := core_arithmetic_prop_of_prime_zmod_lem_24 core_arithmetic_eq_lem_788
      (h_ne_zero_hyp_952 a ha) (h_ne_zero_hyp_952 _ (hM a ha)) coeff_ne_zero_of_val_lem
    obtain ⟨-, h_step_hyp_8078⟩ := hg a ha
    obtain ⟨-, h_step_hyp_30262⟩ := hg (M *ᵥ a) (hM a ha)
    rw [← h_step_hyp_28838, ← h_step_hyp_28838] at hne' hy
    set D : K := ⟨_, h₀ g (M *ᵥ a)⟩ - ⟨_, h₀ g a⟩ with hD
    have hD0 : D ≠ 0 := fun h => hne' (by simpa [hD, sub_eq_zero] using congrArg Subtype.val h)
    have h_step_hyp_54958 : v' D < 1 := by
      have e : D = (⟨_, h₀ g (M *ᵥ a)⟩ - ⟨_, h₁ (M *ᵥ a)⟩) +
          ((⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩) + (⟨_, h₁ a⟩ - ⟨_, h₀ g a⟩)) := by
        rw [hD]
        ring
      rw [e]
      refine v'.map_add_lt ?_ (v'.map_add_lt (h_eq_hyp_3334 a ha) h_step_hyp_8078)
      rw [Valuation.map_sub_swap]
      exact h_step_hyp_30262
    set Y : K := ((6 * p : ℕ) : K) ^ m / D with hY
    have h_exists_hyp_348 : (Y : ℂ) = (6 * p : ℂ) ^ m /
        (absZmodDef_24 k p (M *ᵥ a) (g • τ₀) - absZmodDef_24 k p a (g • τ₀)) := by
      rw [hY, hD]
      push_cast
      rfl
    have h_step_hyp_41574 : v' Y ≤ 1 :=
      val_le_of_prime_spectrum_lem_26 v' (abelian_heights_le_of_prime_lem_4 schemes_curves_eq_lem_3492 hζ) Y.2 (by rw [h_exists_hyp_348]; exact hy)
    have h_eq_hyp_2202 : Y * D = ((6 * p : ℕ) : K) ^ m := div_mul_cancel₀ _ hD0
    have zmodDef_48 := congrArg v' h_eq_hyp_2202
    rw [map_mul, map_pow, h_step_hyp_16442, one_pow] at zmodDef_48
    have hlt : v' Y * v' D < 1 :=
      calc v' Y * v' D ≤ 1 * v' D := mul_le_mul_left h_step_hyp_41574 _
        _ < 1 := by rwa [one_mul]
    exact hlt.ne zmodDef_48
  have hconj : ∀ U : SL(2, ℤ),
      (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) = G * U.1.map (↑) * ArtinGaloisNs1534 := by
    intro U
    rw [matrix_linear_eq_of_matrix_lem_248, matrix_linear_eq_of_matrix_lem_248]
  set μ := (combinatoricsGraphDef_220 c).image
    (fun U : SL(2, ℤ) => (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)) with hμ
  have hcard : μ.card ≤ 6 := Finset.card_image_le.trans (card_le_lem_674 c)
  obtain ⟨U', h_step_hyp_5290, hMU⟩ := matrix_card_zmod_eq_lem p μ M 1 hp hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨_, Finset.mem_image_of_mem _ (combinatorics_graph_lt_lem_298 c), by simp [ha]⟩
    · obtain ⟨U, hU, h_step_hyp_40784⟩ := hsep a ha
      refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
      rw [one_mulVec, hconj, ← mulVec_mulVec, ← mulVec_mulVec, ← h_step_hyp_40784, mulVec_mulVec, h_step_hyp_8310,
        one_mulVec])
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 h_step_hyp_5290
  exact ⟨g, U, hU, by rw [hMU, Matrix.mul_one]⟩

end Corollaries.ConvexMeasureNs62
