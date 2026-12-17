module
public import Proofs.Galois.GaloisNumberFieldValuationIff
public import Proofs.IntermediateField.IntermediateFieldPolyRingHomLe
public import Proofs.Polynomial.PolyRingHomAlgHomEq6
public import Proofs.Polynomial.PolyIdealRingHomLt


@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section h_step_15157

variable {Ω : Type} [Field Ω] (N : Ω → ℝ) (c : ℝ)

private noncomputable def auxDef_13045 (hc : 1 < c) (h1 : N 1 = 1)
    (hpos : ∀ z, z ≠ 0 → 0 < N z) (hmul : ∀ x y, N (x * y) = N x * N y)
    (aux_sym_1264 : ∀ x y, N (x + y) ≤ max (N x) (N y)) : AddValuation Ω (WithTop ℝ) :=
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
        have := aux_sym_1264 x y
        rw [max_eq_right h] at this
        exact neg_le_neg (Real.logb_le_logb_of_le hc (hpos _ hxy) this)
      · left
        have := aux_sym_1264 x y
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

private lemma aux_eq_zero_lem_1347 {hc : 1 < c} {h1 : N 1 = 1}
    {hpos : ∀ z, z ≠ 0 → 0 < N z} {hmul : ∀ x y, N (x * y) = N x * N y}
    {aux_sym_1264 : ∀ x y, N (x + y) ≤ max (N x) (N y)} (z : Ω) :
    auxDef_13045 N c hc h1 hpos hmul aux_sym_1264 z =
      if z = 0 then ⊤ else ((-Real.logb c (N z) : ℝ) : WithTop ℝ) :=
  rfl

private lemma aux_eq_lem_12599 {hc : 1 < c} {h1 : N 1 = 1}
    {hpos : ∀ z, z ≠ 0 → 0 < N z} {hmul : ∀ x y, N (x * y) = N x * N y}
    {aux_sym_1264 : ∀ x y, N (x + y) ≤ max (N x) (N y)} {z : Ω} (hz : z ≠ 0) :
    auxDef_13045 N c hc h1 hpos hmul aux_sym_1264 z = ((-Real.logb c (N z) : ℝ) : WithTop ℝ) := by
  simp only [aux_eq_zero_lem_1347, hz, ↓reduceIte]

private lemma aux_lt_lem_541 {hc : 1 < c} {h1 : N 1 = 1}
    {hpos : ∀ z, z ≠ 0 → 0 < N z} {hmul : ∀ x y, N (x * y) = N x * N y}
    {aux_sym_1264 : ∀ x y, N (x + y) ≤ max (N x) (N y)} {z : Ω} (hz : N z < 1) :
    0 < auxDef_13045 N c hc h1 hpos hmul aux_sym_1264 z := by
  by_cases h : z = 0
  · simp only [aux_eq_zero_lem_1347, h, ↓reduceIte]
    exact WithTop.coe_lt_top 0
  rw [aux_eq_lem_12599 N c h, ← WithTop.coe_zero, WithTop.coe_lt_coe, neg_pos]
  exact Real.logb_neg hc (hpos z h) hz

private lemma aux_le_lem_1944 {hc : 1 < c} {h1 : N 1 = 1}
    {hpos : ∀ z, z ≠ 0 → 0 < N z} {hmul : ∀ x y, N (x * y) = N x * N y}
    {aux_sym_1264 : ∀ x y, N (x + y) ≤ max (N x) (N y)} (h0 : N 0 = 0) {z : Ω}
    (hz : 0 ≤ auxDef_13045 N c hc h1 hpos hmul aux_sym_1264 z) : N z ≤ 1 := by
  by_cases h : z = 0
  · rw [h, h0]
    exact zero_le_one
  rw [aux_eq_lem_12599 N c h, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg] at hz
  exact (Real.logb_nonpos_iff hc (hpos z h)).1 hz

end h_step_15157

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem ring_hom_alg_hom_ne_zero_lem_5 {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : AuxNs3302 w σ) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra L Ω)
      (ν : AddValuation Ω (WithTop ℝ)) (σ' : Ω ≃+* Ω),
      (∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((aux_sym_7900 w y : ℝ) : WithTop ℝ)) ∧
      (∀ y : L, σ' (algebraMap L Ω y) = algebraMap L Ω (σ y)) ∧
      (∀ z, ν (σ' z) = ν z) ∧ ∀ z, 0 ≤ ν z → 0 < ν (σ' z - z) := by
  obtain ⟨K, _, _, _, _, c, q, h_step_15318, hc, hnorm, h_step_45491, hiso, aux_sym_7472, ⟨n, hn, hper⟩, hq, h_step_34589⟩ :=
    ring_hom_alg_hom_ne_zero_lem_3 hσ
  obtain ⟨σ', hσ', hfix⟩ := ring_hom_alg_hom_eq_lem_43 hiso aux_sym_7472 hn hper
  let _ : Algebra L (AlgebraicClosure K) :=
    ((algebraMap K (AlgebraicClosure K)).comp (algebraMap L K)).toAlgebra
  have h0 : spectralNorm K (AlgebraicClosure K) 0 = 0 := spectralNorm_zero
  have h1 : spectralNorm K (AlgebraicClosure K) 1 = 1 := spectralNorm_one
  have hpos : ∀ z : AlgebraicClosure K, z ≠ 0 → 0 < spectralNorm K (AlgebraicClosure K) z :=
    fun z hz => spectralNorm_zero_lt hz (Algebra.IsAlgebraic.isAlgebraic z)
  have hmul : ∀ x y : AlgebraicClosure K, spectralNorm K (AlgebraicClosure K) (x * y) =
      spectralNorm K (AlgebraicClosure K) x * spectralNorm K (AlgebraicClosure K) y :=
    fun x y => spectralAlgNorm_mul x y
  have aux_sym_1264 : ∀ x y : AlgebraicClosure K, spectralNorm K (AlgebraicClosure K) (x + y) ≤
      max (spectralNorm K (AlgebraicClosure K) x) (spectralNorm K (AlgebraicClosure K) y) :=
    isNonarchimedean_spectralNorm
  have hsub : ∀ x y : AlgebraicClosure K, spectralNorm K (AlgebraicClosure K) (x - y) ≤
      max (spectralNorm K (AlgebraicClosure K) x) (spectralNorm K (AlgebraicClosure K) y) := by
    intro x y
    rw [sub_eq_add_neg, ← spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic y)]
    exact aux_sym_1264 x (-y)
  have h_step_6970 : ∀ z, spectralNorm K (AlgebraicClosure K) (σ' z) = spectralNorm K (AlgebraicClosure K) z :=
    eq_of_ring_hom_alg_hom_lem_5 hiso σ' hσ'
  refine ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance,
    auxDef_13045 (spectralNorm K (AlgebraicClosure K)) c hc h1 hpos hmul aux_sym_1264, σ', ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [aux_eq_lem_12599 _ c ((map_ne_zero _).2 hy)]
    have hy' : spectralNorm K (AlgebraicClosure K) (algebraMap L (AlgebraicClosure K) y) =
        c ^ (-aux_sym_7900 w y) := by
      change spectralNorm K (AlgebraicClosure K)
        (algebraMap K (AlgebraicClosure K) (algebraMap L K y)) = _
      rw [spectralNorm_extends, hnorm y hy]
    rw [hy', ← Real.rpow_intCast, Real.logb_rpow (by linarith) hc.ne', Int.cast_neg, neg_neg]
  · intro y
    change σ' (algebraMap K (AlgebraicClosure K) (algebraMap L K y)) =
      algebraMap K (AlgebraicClosure K) (algebraMap L K (σ y))
    rw [hσ', h_step_45491]
  · intro z
    by_cases hz : z = 0
    · rw [hz, map_zero]
    rw [aux_eq_lem_12599 _ c hz, aux_eq_lem_12599 _ c ((map_ne_zero σ').2 hz), h_step_6970]
  · intro z hz
    have aux_sym_10234 := aux_le_lem_1944 _ c h0 hz
    apply aux_lt_lem_541
    rcases aux_sym_7046 hq h_step_34589 aux_sym_10234 with h | ⟨m, ζ, hm, hζ, h_step_42453⟩
    · calc spectralNorm K (AlgebraicClosure K) (σ' z - z)
          ≤ max (spectralNorm K (AlgebraicClosure K) (σ' z)) (spectralNorm K (AlgebraicClosure K) z) :=
            hsub _ _
        _ < 1 := by rw [h_step_6970, max_self]; exact h
    · have h_step_18543 : σ' z - z = σ' (z - ζ) - (z - ζ) := by
        rw [map_sub, hfix m ζ hm hζ]
        ring
      rw [h_step_18543]
      calc spectralNorm K (AlgebraicClosure K) (σ' (z - ζ) - (z - ζ))
          ≤ max (spectralNorm K (AlgebraicClosure K) (σ' (z - ζ)))
              (spectralNorm K (AlgebraicClosure K) (z - ζ)) := hsub _ _
        _ < 1 := by rw [h_step_6970, max_self]; exact h_step_42453

end AuxNs3019
