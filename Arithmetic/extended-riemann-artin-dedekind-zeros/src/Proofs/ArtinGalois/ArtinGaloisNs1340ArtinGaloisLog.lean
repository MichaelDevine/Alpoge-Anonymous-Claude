module

public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmodEventually
public import Proofs.ArtinGalois.ArtinGaloisNs38ConvexMeasure794
public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmod52
import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasureEqPart2
import Proofs.ArtinGalois.ConvexMeasureNs2076SumMem1888

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1340
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs38

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000

open Classical in
theorem artin_galois_prop_of_log_card_lem_2 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {S G : ℝ} (hreg : ConvexMeasureNs2052 sc.ω S G) (hST : S ≤ sc.T)
    (h_lt_hyp_240 : sc.e ≤ S⁻¹ ^ 14) (h_le_hyp_8974 : sc.τ ≤ tau_2 S) {N k M r : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hr : r = 50 * k) (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ} (h_le_hyp_860 : ConvexMeasureNs1968 sc.ω sc.n k f β₀ h η)
    {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (hcard : ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) * 26 ≤ S)
    {q : ℕ} [NeZero q] (hq : Real.log q ≤ S) (h_eq_hyp_6070 : ∀ P ∈ sc.ω.S, 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 ≤ q)
    {c₀ : ℝ≥0} (hc₀ : (c₀ : ℝ) = ((N * k * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
    (sc' : CoreArithmeticNs3364) (h_step_hyp_25444 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hT' : S ≤ sc'.T) (matrix_linear_eq_zero_lem_1192 : sc'.e ≤ S⁻¹ ^ 14)
    (hτ' : sc'.τ ≤ tau_2 S) {R PolynomialRingsStruct336 h_step_hyp_42936 : ℝ} (hR : R ≤ S ^ 7) (hε : 0 ≤ h_step_hyp_42936) (hε₁ : h_step_hyp_42936 ≤ 1) (h_submodule_eq_hyp_14 : 0 ≤ PolynomialRingsStruct336)
    (h_le_hyp_8456 : PolynomialRingsStruct336 ≤ G)
    (hB : ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (c₀ * PolynomialRingsStruct336) + S ^ 30 ≤ G)
    (he : ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (h_step_hyp_42936 + 1 / S) ≤ 1)
    (h_eq_hyp_8388 : ∀ J : ∀ α : Fin N × Fin k × Fin M, w.ConvexMeasureNs1206 sc' q (artinGaloisDef_1354 f h η α), w.CoreArithmeticNs3442 J R PolynomialRingsStruct336 h_step_hyp_42936)
    (coeff_ne_zero_of_val_lem : Nonempty (∀ α : Fin N × Fin k × Fin M, w.ConvexMeasureNs1206 sc' q (artinGaloisDef_1354 f h η α))) :
    w.ConvexMeasureNs74 sc.ω S sc.n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • CoreArithmeticNs1442 (n := k) f h η r ν.1 ν.2.1) (fun _ => q)
      (((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (c₀ * PolynomialRingsStruct336) + S ^ 30)
      (((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (h_step_hyp_42936 + 1 / S) + 1 / S) := by
  classical
  have core_arithmetic_exists_lem_758 : 0 < k := hk
  have hS1 : (1 : ℝ) ≤ S := by have := hreg.1; linarith
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_step_hyp_41072 : 1 ≤ Fintype.card D := Fintype.card_pos
  have h_le_hyp_11844 : 1 ≤ N * k * M := Nat.mul_pos (Nat.mul_pos hN hk) hM
  have hX : ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) ≤ S := by
    have h0 : (0 : ℝ) ≤ ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have h_log_le_hyp_1170 : ∀ m : ℕ, m ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) → (m : ℝ) ≤ S := by
    intro m hm
    have := (Nat.cast_le (α := ℝ)).mpr hm
    push_cast at this hcard ⊢
    linarith
  have h_step_hyp_880 : k * (r + 1) ≤ N * k * M * (r + 1) * Fintype.card D := by
    calc k * (r + 1) = 1 * k * 1 * (r + 1) * 1 := by ring
      _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr
  have h_step_hyp_41162 : (Fintype.card (Fin N × Fin k × Fin M) : ℝ) ≤ S := by
    apply h_log_le_hyp_1170
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc N * (k * M) = N * k * M * 1 * 1 := by ring
      _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr <;> omega
      _ ≤ _ := by omega
  have hσ : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1) × D) : ℝ) ≤ S := by
    apply h_log_le_hyp_1170
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc N * (k * M) * ((r + 1) * Fintype.card D) = N * k * M * (r + 1) * Fintype.card D := by ring
      _ ≤ _ := by omega
  have hrk : ((r + k : ℕ) : ℝ) ≤ S := by
    apply h_log_le_hyp_1170
    have h2 : 2 ≤ r + 1 := by omega
    have : r + k ≤ 26 * (k * (r + 1)) := by nlinarith
    omega
  have h_step_hyp_63368 : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ S := by
    intro P hP
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
    have hpn : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have deriv_coeff_nat_deg_le_lem_6 : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by
      have h4 := h_eq_hyp_6070 P hP
      have h_le_hyp_4048 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      nlinarith
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := by positivity
    calc (sc.n : ℝ) * Real.log P = Real.log (((P : ℕ) : ℝ) ^ sc.n) := by rw [Real.log_pow]
      _ ≤ Real.log q := Real.log_le_log polynomial_rings_eq_lem_1442 deriv_coeff_nat_deg_le_lem_6
      _ ≤ S := hq
  have h_eq_hyp_5914 : ArtinGaloisNs1154 sc.ω S sc.n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × D => q) :=
    fun _ => ⟨hq, h_eq_hyp_6070⟩
  have h_step_hyp_53852 : ArtinGaloisNs1154 sc.ω S sc.n (fun _ : Fin N × Fin k × Fin M => q) := fun _ => ⟨hq, h_eq_hyp_6070⟩
  have matrix_linear_eq_lem_1488 : ∀ (g : ℤ → ℕ) (j : ℕ) (μ : ℝ), AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g) h η j μ ≤ 1 := by
    intro g j μ
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22
    split_ifs <;> simp
  have h_le_hyp_6578 : ∀ (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ), artinGaloisDef_1354 f h η β j μ ≤ 1 :=
    fun β j μ => matrix_linear_eq_lem_1488 _ j μ
  have h_step_hyp_1270 : ∀ (t : Fin N) (j : ℕ) (μ : ℝ), sumDef_150 (n := k) f h η t j μ ≤ k := by
    intro t j μ
    unfold sumDef_150
    simp only [Finset.sum_apply]
    exact (Finset.sum_le_sum fun c _ => matrix_linear_eq_lem_1488 _ j μ).trans (by simp)
  have h_le_hyp_5498 : (c₀ : ℝ) ≤ 1 := by
    rw [hc₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h_le_hyp_11844) (by norm_num)
  have h_step_hyp_52528 : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ),
      ((c₀ • CoreArithmeticNs1442 (n := k) f h η r β i) j μ : ℝ) ≤ S := by
    intro β i j μ
    have e : (c₀ • CoreArithmeticNs1442 (n := k) f h η r β i) j μ =
        c₀ * (((r - (i : ℕ) : ℕ) : ℝ≥0) * artinGaloisDef_1354 f h η β j μ + sumDef_150 (n := k) f h η β.1 j μ) := rfl
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) * artinGaloisDef_1354 f h η β j μ + sumDef_150 (n := k) f h η β.1 j μ ≤
        ((r + k : ℕ) : ℝ≥0) := by
      have h3 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
      calc _ ≤ (r : ℝ≥0) * 1 + k := add_le_add (mul_le_mul' h3 (h_le_hyp_6578 β j μ)) (h_step_hyp_1270 β.1 j μ)
        _ = ((r + k : ℕ) : ℝ≥0) := by push_cast; ring
    rw [e, NNReal.coe_mul]
    have h4 : (((r - (i : ℕ) : ℕ) : ℝ≥0) * artinGaloisDef_1354 f h η β j μ + sumDef_150 (n := k) f h η β.1 j μ : ℝ≥0) ≤
        ((r + k : ℕ) : ℝ) := by exact_mod_cast h1
    calc (c₀ : ℝ) * _ ≤ 1 * ((r + k : ℕ) : ℝ) :=
          mul_le_mul h_le_hyp_5498 h4 (NNReal.coe_nonneg _) zero_le_one
      _ ≤ S := by linarith
  have h_step_hyp_20624 : ConvexMeasureShapesNs sc.ω S sc.n (fun (_ : Nat.Primes) (α : Fin N × Fin k × Fin M) => c₀ • artinGaloisDef_1354 f h η α) := by
    refine ⟨fun P _ => ⟨fun α => ConvexMeasureNs2076.convex_measure_eq_lem_4526 (ConvexMeasureNs2076.artin_galois_prop_lem_1652 h_le_hyp_860 α) c₀,
      fun α m μ => ?_⟩, h_step_hyp_41162, h_step_hyp_63368⟩
    have e : ((c₀ • artinGaloisDef_1354 f h η α) m μ : ℝ) = c₀ * artinGaloisDef_1354 f h η α m μ := rfl
    have h1 : (artinGaloisDef_1354 f h η α m μ : ℝ) ≤ 1 := by exact_mod_cast h_le_hyp_6578 α m μ
    rw [e]
    nlinarith [NNReal.coe_nonneg (artinGaloisDef_1354 f h η α m μ), NNReal.coe_nonneg c₀]
  have h_step_hyp_7538 : ConvexMeasureShapesNs sc.ω S sc.n
      (fun (_ : Nat.Primes) (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • CoreArithmeticNs1442 (n := k) f h η r ν.1 ν.2.1) :=
    ⟨fun P _ => ⟨fun ν => ConvexMeasureNs2076.convex_measure_eq_lem_4526 (ConvexMeasureNs2076.convex_measure_prop_lem_170
      (ConvexMeasureNs2076.artin_galois_prop_lem_1652 h_le_hyp_860 ν.1) (ConvexMeasureNs2076.artin_galois_prop_lem_1358 h_le_hyp_860 ν.1.1) ν.2.1) c₀,
      fun ν m μ => h_step_hyp_52528 ν.1 ν.2.1 m μ⟩, hσ, h_step_hyp_63368⟩
  obtain ⟨J⟩ := coeff_ne_zero_of_val_lem
  haveI : Nonempty (Fin N × Fin k × Fin M) := ⟨(⟨0, hN⟩, ⟨0, hk⟩, ⟨0, hM⟩)⟩
  have h_step_hyp_42924 : (c₀ : ℝ) = (Fintype.card (Fin N × Fin k × Fin M) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hc₀, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      mul_assoc]
  have hst' : ConvexMeasureShapesNs sc'.ω S sc'.n
      (fun (_ : Nat.Primes) (α : Fin N × Fin k × Fin M) => artinGaloisDef_1354 f h η α) := by
    rw [h_step_hyp_25444, hn']
    refine ⟨fun P _ => ⟨fun α => ConvexMeasureNs2076.artin_galois_prop_lem_1652 h_le_hyp_860 α, fun α m μ => ?_⟩, h_step_hyp_41162, h_step_hyp_63368⟩
    have : (artinGaloisDef_1354 f h η α m μ : ℝ) ≤ 1 := by exact_mod_cast h_le_hyp_6578 α m μ
    linarith
  have h_step_hyp_10744 : ArtinGaloisNs1154 sc'.ω S sc'.n (fun _ : Fin N × Fin k × Fin M => q) := by rw [h_step_hyp_25444, hn']; exact h_step_hyp_53852
  have h_step_hyp_34394 : ConvexMeasureNs2052 sc'.ω S G := by rw [h_step_hyp_25444]; exact hreg
  have Hp := artin_galois_prop_lem_2860 (w := w) (sc := sc') h_step_hyp_34394 hT' matrix_linear_eq_zero_lem_1192 hτ' h_step_hyp_10744 hst' J hR h_le_hyp_8456 hε hε₁ (h_eq_hyp_8388 J) h_step_hyp_42924
  rw [h_step_hyp_25444, hn'] at Hp
  set s : Finset (Σ _ : Fin (r + 1) × D, ℕ) :=
    Finset.univ.sigma fun x : Fin (r + 1) × D => Finset.range (r - (x.1 : ℕ) + k) with h_step_hyp_21154
  set emb : (Σ _ : Fin (r + 1) × D, ℕ) → (Fin N × Fin k × Fin M) ↪ (Fin N × Fin k × Fin M) × Fin (r + 1) × D :=
    fun x => ⟨norm_iff_lem x.1.1 x.1.2 x.2 core_arithmetic_exists_lem_758, inj_eq_lem_538 x.1.1 x.1.2 x.2 core_arithmetic_exists_lem_758⟩ with h_eq_hyp_2418
  have hG : ∑ i ∈ Finset.range (r + 1), (r - i) = r * (r + 1) / 2 := by
    have h1 := Finset.sum_range_reflect (fun j => j) (r + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  have h_card_hyp_164 : s.card = Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) := by
    rw [h_step_hyp_21154, Finset.card_sigma]
    simp only [Finset.card_range]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => r - i + k) (r + 1), Finset.sum_add_distrib, hG]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsN : s.card ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) := by
    rw [h_card_hyp_164]
    have h1 : r * (r + 1) / 2 ≤ 25 * k * (r + 1) :=
      Nat.div_le_of_le_mul (by rw [hr]; nlinarith)
    have h2 : r * (r + 1) / 2 + (r + 1) * k ≤ 26 * (k * (r + 1)) := by nlinarith
    calc Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) ≤ Fintype.card D * (26 * (k * (r + 1))) :=
          Nat.mul_le_mul_left _ h2
      _ = 26 * (k * (r + 1) * Fintype.card D) := by ring
      _ ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) := by
          have h3 : k * (r + 1) * Fintype.card D ≤ N * k * M * (r + 1) * Fintype.card D := by
            calc k * (r + 1) * Fintype.card D = 1 * k * 1 * (r + 1) * Fintype.card D := by ring
              _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr
          omega
  have hs : (s.card : ℝ) ≤ S := h_log_le_hyp_1170 _ hsN
  have hcs : (s.card : ℝ) = ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) := by rw [h_card_hyp_164]
  have hc1 : (1 : ℝ) ≤ ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) := by
    have : 0 < (r + 1) * k := Nat.mul_pos (Nat.succ_pos r) hk
    exact_mod_cast Nat.mul_pos h_step_hyp_41072 (Nat.lt_of_lt_of_le this (Nat.le_add_left _ _))
  have hBs : (s.card : ℝ) * (c₀ * PolynomialRingsStruct336) ≤ G := by
    rw [hcs]; linarith [pow_nonneg hS0 30]
  have hS' : (0 : ℝ) ≤ 1 / S := by positivity
  have artin_galois_eq_lem_10008 : h_step_hyp_42936 + 1 / S ≤ 1 := by
    have h0 : (0 : ℝ) ≤ h_step_hyp_42936 + 1 / S := by linarith
    have := mul_le_mul_of_nonneg_right hc1 h0
    linarith
  have key : (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • artinGaloisDef_1354 f h η α) 0) =
      fun (_ : Nat.Primes) (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • CoreArithmeticNs1442 (n := k) f h η r ν.1 ν.2.1 := by
    funext P ν
    have hx : ∀ (y : Fin (r + 1) × D) (c : ℕ),
        Function.extend (norm_iff_lem y.1 y.2 c core_arithmetic_exists_lem_758) (fun α => c₀ • artinGaloisDef_1354 f h η α) 0 ν =
          c₀ • Function.extend (norm_iff_lem y.1 y.2 c core_arithmetic_exists_lem_758) (artinGaloisDef_1354 f h η) 0 ν := by
      intro y c
      simp only [Function.extend_def]
      split_ifs <;> simp
    rw [Finset.sum_apply, h_step_hyp_21154, Finset.sum_sigma]
    simp only [h_eq_hyp_2418, Function.Embedding.coeFn_mk]
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => hx y c]
    have hy : ∀ y : Fin (r + 1) × D, ∑ c ∈ Finset.range (r - (y.1 : ℕ) + k),
        c₀ • Function.extend (norm_iff_lem y.1 y.2 c core_arithmetic_exists_lem_758) (artinGaloisDef_1354 f h η) 0 ν =
          c₀ • (if ν.2 = (y.1, y.2) then CoreArithmeticNs1442 (n := k) f h η r ν.1 y.1 else 0) := by
      intro y
      rw [← Finset.smul_sum, sum_exists_of_inj_lem_2]
    rw [Finset.sum_congr rfl fun y _ => hy y, ← Finset.smul_sum]
    congr 1
    simp only [Prod.mk.eta]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hsum : ConvexMeasureShapesNs sc.ω S sc.n
      (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • artinGaloisDef_1354 f h η α) 0) :=
    by rw [key]; exact h_step_hyp_7538
  have CoreArithmeticNs1650 : w.ConvexMeasureNs74 sc.ω S sc.n
      (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • artinGaloisDef_1354 f h η α) 0)
      (fun _ => q) (s.card * (c₀ * PolynomialRingsStruct336) + S ^ 30) (s.card * (h_step_hyp_42936 + 1 / S) + 1 / S) :=
    ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs74.convexMeasureDef_794 (q₀ := fun _ => q) (q := fun _ => q) hreg s hs emb (fun _ _ _ => rfl) h_eq_hyp_5914 h_step_hyp_20624
      hsum hBs artin_galois_eq_lem_10008 Hp
  rw [← hcs]
  rw [key] at CoreArithmeticNs1650
  exact CoreArithmeticNs1650

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1340
