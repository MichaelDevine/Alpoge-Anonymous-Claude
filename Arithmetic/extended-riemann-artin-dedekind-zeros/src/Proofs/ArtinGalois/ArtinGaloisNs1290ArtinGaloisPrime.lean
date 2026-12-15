module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ArtinGalois.QuantitativeFamilyConvexMeasureNs2052
public import Proofs.ArtinGalois.QuantitativeConvexMeasureMem
public import Proofs.ArtinGalois.QuantitativeArtinGalois706

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1290

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ArtinGaloisNs38

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_prop_of_prime_card_lem_14 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} (hS : 1 ≤ S) (hω : w.ArtinGaloisNs846 ω) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a) {q : σ → ℕ}
    [∀ α, NeZero (q α)] (h_eq_hyp_1520 : ∀ α, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q α)
    (h_eq_hyp_6070 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)} (hX : MatrixLinearNs1134 fun o α => X α o) :
    w.ArtinGaloisNs2378 ω S n a (zmodZmodDef_186 w X) := by
  obtain ⟨hA, hcard, diff_on_diff_exists_lem_8⟩ := ha
  have hV : ∀ α : σ × (L ≃ₐ[ℚ] L), Loc (zmodZmodDef_186 w X α) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α.1
    exact ⟨I, fun o o' ho => by
      have h' : X α.1 o = X α.1 o' := hI ho
      show α.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X α.1 o) = α.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X α.1 o')
      rw [h']⟩
  refine ⟨hV, hcard, fun P hP => ⟨(hA P hP).1, (hA P hP).2, diff_on_diff_exists_lem_8 P hP, ?_⟩⟩
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hω (Finset.mem_coe.2 hP)
  set Q : ℕ := max ((P : ℕ) ^ n) ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ with h_step_hyp_55996
  have hPQ : (P : ℕ) ^ n ≤ Q := le_max_left _ _
  have hQ : ∀ α, Q ≤ q α := fun α => max_le (h_eq_hyp_1520 α P hP) (Nat.ceil_le.2 (h_eq_hyp_6070 α P hP))
  obtain ⟨E, hE⟩ := w.card_zmod_eq_of_prime_lem_6 hSp n Q hPQ hQ X hX
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by
    have : 0 < (P : ℕ) ^ n := pow_pos P.2.pos n
    exact_mod_cast lt_of_lt_of_le this hPQ
  have hceil : ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ ≤ Q := le_max_right _ _
  have h_le_hyp_2238 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have h_sum_hyp_8 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Q ≤ tau_2 S := by
    rw [div_le_iff₀ h_ne_zero_hyp_604, AnalyticZeroFree.tau_2, inv_pow]
    have h_le_hyp_4048 : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left h_le_hyp_2238 (inv_nonneg.2 h_le_hyp_4048.le)
  refine ⟨E, by convert hE.1, fun α => ?_⟩
  exact (hE.2 α.1 α.2).trans h_sum_hyp_8

open Classical in
theorem artin_galois_prop_of_prime_card_lem_18 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ S) (hca : ConvexMeasureShapesNs ω S n (c • a)) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.ArtinGaloisNs1154 ω S n q)
    (h_eq_hyp_6070 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : ArtinGaloisNs3200 w ω S n a q B e) :
    ArtinGaloisNs3200 w ω S n (c • a) q (c * B) (c * e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have h_eq_hyp_1520 : ∀ α, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q α := fun α P hP => by
    have h_eq_hyp_5914 := (hq α).2 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
    have h_mem_hyp_3346 := pow_pos hP0 n
    have h_le_hyp_4048 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by push_cast; nlinarith
    exact_mod_cast this
  intro X hX
  exact CombinatoricsGraphNs232.ConvexMeasureNs1088.smul hreg (artin_galois_prop_of_prime_card_lem_14 hS hreg.2.1 ha h_eq_hyp_1520 h_eq_hyp_6070 hX) hc (artin_galois_prop_of_prime_card_lem_14 hS hreg.2.1 hca h_eq_hyp_1520 h_eq_hyp_6070 hX)
    hB he hce (h X hX)

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1290
