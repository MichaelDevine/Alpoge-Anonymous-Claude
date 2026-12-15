module
public import Proofs.ArtinGalois.CorollariesValuationIff402
public import Proofs.ArtinGalois.CorollariesHelpersArtinGaloisLe
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart14
public import Proofs.CombinatoricsGraph.CorollariesHelpersSumLt100


@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section h_step_hyp_17172

variable {Ω : Type} [Field Ω] (N : Ω → ℝ) (c : ℝ)

private noncomputable def artinGaloisDef_1508 (hc : 1 < c) (h1 : N 1 = 1)
    (hpos : ∀ z, z ≠ 0 → 0 < N z) (hmul : ∀ x y, N (x * y) = N x * N y)
    (matrix_linear_le_lem_250 : ∀ x y, N (x + y) ≤ max (N x) (N y)) : AddValuation Ω (WithTop ℝ) :=
  AddValuation.of (fun z => if z = 0 then ⊤ else ((-Real.logb c (N z) : ℝ) : WithTop ℝ))
    (by simp) (by simp [h1])
    (by
      intro x y
      by_cases hxy : x + y = 0
      · simp [hxy]
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp only [hx, hy, hxy, ↓reduceIte]
      rw [← WithTop.coe_min, WithTop.coe_le_coe, min_le_iff]
      rcases le_total (N x) (N y) with h | h
      · right
        have := matrix_linear_le_lem_250 x y
        rw [max_eq_right h] at this
        exact neg_le_neg (Real.logb_le_logb_of_le hc (hpos _ hxy) this)
      · left
        have := matrix_linear_le_lem_250 x y
        rw [max_eq_left h] at this
        exact neg_le_neg (Real.logb_le_logb_of_le hc (hpos _ hxy) this))
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp only [hx, hy, mul_eq_zero, or_self, ↓reduceIte, hmul]
      rw [Real.logb_mul (hpos x hx).ne' (hpos y hy).ne', neg_add, WithTop.coe_add])

private lemma log_eq_zero_lem_32 {hc : 1 < c} {h1 : N 1 = 1}
    {hpos : ∀ z, z ≠ 0 → 0 < N z} {hmul : ∀ x y, N (x * y) = N x * N y}
    {matrix_linear_le_lem_250 : ∀ x y, N (x + y) ≤ max (N x) (N y)} (z : Ω) :
    artinGaloisDef_1508 N c hc h1 hpos hmul matrix_linear_le_lem_250 z =
      if z = 0 then ⊤ else ((-Real.logb c (N z) : ℝ) : WithTop ℝ) :=
  rfl

private lemma log_eq_lem_188 {hc : 1 < c} {h1 : N 1 = 1}
    {hpos : ∀ z, z ≠ 0 → 0 < N z} {hmul : ∀ x y, N (x * y) = N x * N y}
    {matrix_linear_le_lem_250 : ∀ x y, N (x + y) ≤ max (N x) (N y)} {z : Ω} (hz : z ≠ 0) :
    artinGaloisDef_1508 N c hc h1 hpos hmul matrix_linear_le_lem_250 z = ((-Real.logb c (N z) : ℝ) : WithTop ℝ) := by
  simp only [log_eq_zero_lem_32, hz, ↓reduceIte]

private lemma artin_galois_lt_lem_350 {hc : 1 < c} {h1 : N 1 = 1}
    {hpos : ∀ z, z ≠ 0 → 0 < N z} {hmul : ∀ x y, N (x * y) = N x * N y}
    {matrix_linear_le_lem_250 : ∀ x y, N (x + y) ≤ max (N x) (N y)} {z : Ω} (hz : N z < 1) :
    0 < artinGaloisDef_1508 N c hc h1 hpos hmul matrix_linear_le_lem_250 z := by
  by_cases h : z = 0
  · simp only [log_eq_zero_lem_32, h, ↓reduceIte]
    exact WithTop.coe_lt_top 0
  rw [log_eq_lem_188 N c h, ← WithTop.coe_zero, WithTop.coe_lt_coe, neg_pos]
  exact Real.logb_neg hc (hpos z h) hz

private lemma artin_galois_le_lem_624 {hc : 1 < c} {h1 : N 1 = 1}
    {hpos : ∀ z, z ≠ 0 → 0 < N z} {hmul : ∀ x y, N (x * y) = N x * N y}
    {matrix_linear_le_lem_250 : ∀ x y, N (x + y) ≤ max (N x) (N y)} (h0 : N 0 = 0) {z : Ω}
    (hz : 0 ≤ artinGaloisDef_1508 N c hc h1 hpos hmul matrix_linear_le_lem_250 z) : N z ≤ 1 := by
  by_cases h : z = 0
  · rw [h, h0]
    exact zero_le_one
  rw [log_eq_lem_188 N c h, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg] at hz
  exact (Real.logb_nonpos_iff hc (hpos z h)).1 hz

end h_step_hyp_17172

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem PrimeSpectrumStruct34 {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : IsInertiaAt w σ) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra L Ω)
      (ν : AddValuation Ω (WithTop ℝ)) (σ' : Ω ≃+* Ω),
      (∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((valPrimeSpectrumDef_6 w y : ℝ) : WithTop ℝ)) ∧
      (∀ y : L, σ' (algebraMap L Ω y) = algebraMap L Ω (σ y)) ∧
      (∀ z, ν (σ' z) = ν z) ∧ ∀ z, 0 ≤ ν z → 0 < ν (σ' z - z) := by
  obtain ⟨K, _, _, _, _, c, q, h_step_hyp_17352, hc, hnorm, h_eq_hyp_7896, hiso, core_arithmetic_prop_lem_2620, ⟨n, hn, hper⟩, hq, h_coeff_sum_eq_hyp_2⟩ :=
    NormPrimeSpectrumStruct hσ
  obtain ⟨σ', hσ', hfix⟩ := norm_eq_lem_398 hiso core_arithmetic_prop_lem_2620 hn hper
  let _ : Algebra L (AlgebraicClosure K) :=
    ((algebraMap K (AlgebraicClosure K)).comp (algebraMap L K)).toAlgebra
  have h0 : spectralNorm K (AlgebraicClosure K) 0 = 0 := spectralNorm_zero
  have h1 : spectralNorm K (AlgebraicClosure K) 1 = 1 := spectralNorm_one
  have hpos : ∀ z : AlgebraicClosure K, z ≠ 0 → 0 < spectralNorm K (AlgebraicClosure K) z :=
    fun z hz => spectralNorm_zero_lt hz (Algebra.IsAlgebraic.isAlgebraic z)
  have hmul : ∀ x y : AlgebraicClosure K, spectralNorm K (AlgebraicClosure K) (x * y) =
      spectralNorm K (AlgebraicClosure K) x * spectralNorm K (AlgebraicClosure K) y :=
    fun x y => spectralAlgNorm_mul x y
  have matrix_linear_le_lem_250 : ∀ x y : AlgebraicClosure K, spectralNorm K (AlgebraicClosure K) (x + y) ≤
      max (spectralNorm K (AlgebraicClosure K) x) (spectralNorm K (AlgebraicClosure K) y) :=
    isNonarchimedean_spectralNorm
  have hsub : ∀ x y : AlgebraicClosure K, spectralNorm K (AlgebraicClosure K) (x - y) ≤
      max (spectralNorm K (AlgebraicClosure K) x) (spectralNorm K (AlgebraicClosure K) y) := by
    intro x y
    rw [sub_eq_add_neg, ← spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic y)]
    exact matrix_linear_le_lem_250 x (-y)
  have h_mem_hyp_574 : ∀ z, spectralNorm K (AlgebraicClosure K) (σ' z) = spectralNorm K (AlgebraicClosure K) z :=
    core_arithmetic_eq_of_norm_lem_2 hiso σ' hσ'
  refine ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance,
    artinGaloisDef_1508 (spectralNorm K (AlgebraicClosure K)) c hc h1 hpos hmul matrix_linear_le_lem_250, σ', ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [log_eq_lem_188 _ c ((map_ne_zero _).2 hy)]
    have hy' : spectralNorm K (AlgebraicClosure K) (algebraMap L (AlgebraicClosure K) y) =
        c ^ (-valPrimeSpectrumDef_6 w y) := by
      change spectralNorm K (AlgebraicClosure K)
        (algebraMap K (AlgebraicClosure K) (algebraMap L K y)) = _
      rw [spectralNorm_extends, hnorm y hy]
    rw [hy', ← Real.rpow_intCast, Real.logb_rpow (by linarith) hc.ne', Int.cast_neg, neg_neg]
  · intro y
    change σ' (algebraMap K (AlgebraicClosure K) (algebraMap L K y)) =
      algebraMap K (AlgebraicClosure K) (algebraMap L K (σ y))
    rw [hσ', h_eq_hyp_7896]
  · intro z
    by_cases hz : z = 0
    · rw [hz, map_zero]
    rw [log_eq_lem_188 _ c hz, log_eq_lem_188 _ c ((map_ne_zero σ').2 hz), h_mem_hyp_574]
  · intro z hz
    have matrix_linear_eq_lem_13028 := artin_galois_le_lem_624 _ c h0 hz
    apply artin_galois_lt_lem_350
    rcases norm_exists_lem_144 hq h_coeff_sum_eq_hyp_2 matrix_linear_eq_lem_13028 with h | ⟨m, ζ, hm, hζ, h_step_hyp_47996⟩
    · calc spectralNorm K (AlgebraicClosure K) (σ' z - z)
          ≤ max (spectralNorm K (AlgebraicClosure K) (σ' z)) (spectralNorm K (AlgebraicClosure K) z) :=
            hsub _ _
        _ < 1 := by rw [h_mem_hyp_574, max_self]; exact h
    · have h_step_hyp_20962 : σ' z - z = σ' (z - ζ) - (z - ζ) := by
        rw [map_sub, hfix m ζ hm hζ]
        ring
      rw [h_step_hyp_20962]
      calc spectralNorm K (AlgebraicClosure K) (σ' (z - ζ) - (z - ζ))
          ≤ max (spectralNorm K (AlgebraicClosure K) (σ' (z - ζ)))
              (spectralNorm K (AlgebraicClosure K) (z - ζ)) := hsub _ _
        _ < 1 := by rw [h_mem_hyp_574, max_self]; exact h_step_hyp_47996

end Corollaries
