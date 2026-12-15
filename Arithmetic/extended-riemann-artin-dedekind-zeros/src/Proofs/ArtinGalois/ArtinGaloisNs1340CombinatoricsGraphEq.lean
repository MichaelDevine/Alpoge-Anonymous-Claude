module

public import Proofs.ArtinGalois.ArtinGaloisNs38ArtinGaloisCard
public import Proofs.ArtinGalois.ArtinGaloisNs38Exit
public import Proofs.ArtinGalois.ArtinGaloisNs38Slice
public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmod52
public import Proofs.ConvexMeasure.ConvexMeasureNs712MeasurableEq32
public import Proofs.ArtinGalois.QuantitativeMono
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1340
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs38

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs792

theorem combinatorics_graph_eq_lem_3096 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (c : ℝ≥0) : ConvexMeasureNs1910 n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hanti m μ) (by positivity)
  · simp [hz m hm']

theorem artin_galois_eq_lem_1054 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ}
    {n : ℕ} (hS : 100 ≤ S) {q Q : ℕ} [NeZero q] (h_step_hyp_4534 : q ≤ Q) (h_eq_hyp_6070 : ContainsSpecialLinear ω S n q)
    (diff_on_diff_exists_lem_8 : (Fintype.card w.D : ℝ) * Real.log Q ≤ S) (σ : Type) [Fintype σ] [DecidableEq σ] :
    w.ArtinGaloisNs1154 ω S n (fun _ : σ => q) ∧ w.ArtinGaloisNs1154 ω S n (fun _ : σ => Q) := by
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_le_hyp_12102 : (q : ℝ) ≤ Q := by exact_mod_cast h_step_hyp_4534
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_le_hyp_11598 : 4 * S ^ 20 ≤ S ^ 80 := by
    have h1 : (1 : ℝ) ≤ S ^ 60 := one_le_pow₀ (by linarith)
    have h2 : (4 : ℝ) ≤ S ^ 60 := by
      have : (100 : ℝ) ≤ S ^ 60 := le_trans hS (le_self_pow₀ (by linarith) (by norm_num))
      linarith
    have : S ^ 80 = S ^ 20 * S ^ 60 := by ring
    rw [this]
    nlinarith [pow_nonneg hS0 20]
  have hP : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := fun P hP => by
    have hb := h_eq_hyp_6070 P hP
    have h_mem_hyp_3346 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    calc 4 * (P : ℝ) ^ n * S ^ 20 = (P : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ n * S ^ 80 := mul_le_mul_of_nonneg_left h_le_hyp_11598 h_mem_hyp_3346
      _ ≤ q := by exact_mod_cast hb
  have hlq : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log polynomial_rings_eq_lem_1442 h_le_hyp_12102) hd) diff_on_diff_exists_lem_8
  exact ⟨fun _ => ⟨hlq, hP⟩, fun _ => ⟨diff_on_diff_exists_lem_8, fun P hP' => (hP P hP').trans h_le_hyp_12102⟩⟩

end ArtinGaloisNs792

set_option maxHeartbeats 800000

open Classical in
theorem core_arithmetic_eq_zero_lem_8 {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 sc.ω S G) (prop_fld_2202 : w.artinGaloisDef_1328 ≤ sc.T)
    (hST : S ≤ sc.T) (h_lt_hyp_240 : sc.e ≤ S⁻¹ ^ 14) (h_le_hyp_8974 : sc.τ ≤ tau_2 S) {N k M r g : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hr : r = 50 * k) (h_step_hyp_2866 : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4))
    (hcard : ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) ≤ S)
    (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ} (h_le_hyp_860 : ConvexMeasureNs1968 sc.ω sc.n k f β₀ h η)
    {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_le_hyp_5606 : c₀ ≤ 1) (h_step_hyp_29188 : (c₀ : ℝ)⁻¹ ≤ S)
    {q : ℕ} [NeZero q] [NeZero (q * ⌈S ^ 20⌉₊ ^ (2 * g))] (h_eq_hyp_6070 : ContainsSpecialLinear sc.ω S sc.n q)
    (diff_on_diff_exists_lem_8 : (Fintype.card w.D : ℝ) * Real.log (q * ⌈S ^ 20⌉₊ ^ (2 * g)) ≤ S)
    {B e : ℝ} (he₀ : 0 ≤ e) (he : (2 : ℝ) ^ g * (e + 3 * g / S) ≤ 1) (hB : B + g * S ^ 46 ≤ G)
    (hB' : (2 : ℝ) ^ g / (64 * k) * (B + g * S ^ 46) ≤ G) (τ : L ≃ₐ[ℚ] L)
    (hL : ArtinGaloisNs3200 w sc.ω S sc.n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • artinGaloisDef_1022 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q * ⌈S ^ 20⌉₊ ^ (2 * g)) B e)
    {σ : Type} [Fintype σ] [DecidableEq σ] (h_step_hyp_6698 : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g) ≃ σ)
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ ν, w.PolynomialRingsNs1196 sc q (a ν)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hd : ∀ P ∈ sc.ω.S, ∑ i : σ × (L ≃ₐ[ℚ] L), AnalyticZeroFree.Cone.finrankSubmoduleLogDef (P : ℕ) sc.n
        (slice (2 ^ g) (64 * k) (artinGaloisDef_1022 (n := k) f h η r h (h_step_hyp_6698.symm i.1).1.1
          (if i.2 = τ then (h_step_hyp_6698.symm i.1).1.2 else Fin.rev (h_step_hyp_6698.symm i.1).1.2)) (h_step_hyp_6698.symm i.1).2)
        (a i.1 i.2) ≤ ρ ^ 2) :
    ∀ X : ∀ ν, towerBound → convexMeasureDef_696 w.D q, MatrixLinearNs1134 (fun o ν => X ν o) →
      w.ConvexMeasureNs14 (w.artinGaloisDef_958 J X) (S ^ 3 / c₀) ((2 : ℝ) ^ g / (64 * k) * (B + g * S ^ 46) / c₀)
        (3 * ((2 : ℝ) ^ g / (64 * k) * (e + 3 * g / S) + 1 / S) / c₀ + ρ + 1) := by
  classical
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_6660 : (0 : ℝ) < 64 * k := by linarith
  have h_step_hyp_61688 : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_card_hyp_130 : Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) = N * k * M * (r + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have h_card_le_hyp_88 : Fintype.card σ = N * k * M * (r + 1) * 2 ^ g := by
    rw [← Fintype.card_congr h_step_hyp_6698, Fintype.card_prod, h_card_hyp_130, Fintype.card_fin]
  have hg1 : (2 : ℝ) ≤ 2 ^ (g + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hK0 : (0 : ℝ) ≤ ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_hyp_52528 : ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) ≤ S :=
    le_trans (le_mul_of_one_le_right hK0 (by linarith)) hcard
  have h_card_hyp_190 : Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) ≤
      N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [Fintype.card_prod, h_card_hyp_130]
    calc N * k * M * (r + 1) * Fintype.card (L ≃ₐ[ℚ] L) =
        N * k * M * (r + 1) * 1 * Fintype.card (L ≃ₐ[ℚ] L) := by ring
      _ ≤ N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
        gcongr
        exact Nat.one_le_two_pow
  have h_card_hyp_98 : Fintype.card (σ × (L ≃ₐ[ℚ] L)) = N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [Fintype.card_prod, h_card_le_hyp_88]
  have h_card_hyp_166 : Fintype.card ((((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) =
      N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [Fintype.card_prod, Fintype.card_prod, h_card_hyp_130, Fintype.card_fin]
  have h_card_le_hyp_244 : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S :=
    le_trans (by exact_mod_cast h_card_hyp_190) h_step_hyp_52528
  have h_log_height_hyp_40 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by rw [h_card_hyp_98]; exact h_step_hyp_52528
  have h_card_hyp_186 : (Fintype.card ((((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    rw [h_card_hyp_166]; exact h_step_hyp_52528
  have h_step_hyp_31686 : (2 : ℝ) ^ (g + 1) * Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) ≤ S := by
    have h1 : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤
        ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by exact_mod_cast h_card_hyp_190
    have h2 : (0 : ℝ) ≤ 2 ^ (g + 1) := by positivity
    calc (2 : ℝ) ^ (g + 1) * Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L))
        ≤ 2 ^ (g + 1) * ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) := by ring
      _ ≤ S := hcard
  have h_step_hyp_19120 : 64 * (k : ℝ) ≤ S := by
    have hpos : 1 ≤ N * M * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN hM) (pow_pos (by norm_num) g)) h_step_hyp_61688
    have h_le_hyp_5810 : k * (r + 1) ≤ N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
      calc k * (r + 1) = k * (r + 1) * 1 := by ring
        _ ≤ k * (r + 1) * (N * M * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L)) := Nat.mul_le_mul_left _ hpos
        _ = N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by ring
    have h_le_hyp_6162 : ((k * (r + 1) : ℕ) : ℝ) * 2 ≤ S := by
      have : ((k * (r + 1) : ℕ) : ℝ) ≤ ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by
        exact_mod_cast h_le_hyp_5810
      nlinarith
    rw [hr] at h_le_hyp_6162
    push_cast at h_le_hyp_6162
    nlinarith
  have h_step_hyp_4534 : q ≤ q * ⌈S ^ 20⌉₊ ^ (2 * g) :=
    le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ (Nat.ceil_pos.2 (pow_pos hS0 20)))
  have h_log_hyp_218 : (Fintype.card w.D : ℝ) * Real.log ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) ≤ S := by
    push_cast
    exact diff_on_diff_exists_lem_8
  have h_eq_hyp_5914 := (ArtinGaloisNs792.artin_galois_eq_lem_1054 (w := w) (ω := sc.ω) (n := sc.n) h_le_hyp_1344 h_step_hyp_4534 h_eq_hyp_6070 h_log_hyp_218
    (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g))).1
  have h_step_hyp_45774 := (ArtinGaloisNs792.artin_galois_eq_lem_1054 (w := w) (ω := sc.ω) (n := sc.n) h_le_hyp_1344 h_step_hyp_4534 h_eq_hyp_6070 h_log_hyp_218
    ((Fin N × Fin k × Fin M) × Fin (r + 1))).2
  have h_eq_hyp_1124 := (ArtinGaloisNs792.artin_galois_eq_lem_1054 (w := w) (ω := sc.ω) (n := sc.n) h_le_hyp_1344 h_step_hyp_4534 h_eq_hyp_6070 h_log_hyp_218 σ).1
  have h_step_hyp_63368 : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ S := fun P hP => by
    have hb := h_eq_hyp_6070 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h_le_hyp_13516 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ (by linarith)
    have h_mem_hyp_3346 : (P : ℝ) ^ sc.n ≤ q := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
      calc (P : ℝ) ^ sc.n ≤ (P : ℝ) ^ sc.n * S ^ 80 := le_mul_of_one_le_right this h_le_hyp_13516
        _ ≤ q := by exact_mod_cast hb
    have hl : (sc.n : ℝ) * Real.log P ≤ Real.log q := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h_mem_hyp_3346
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg polynomial_rings_eq_lem_774
    have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
    have h_diff_hyp_96 : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
      le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log polynomial_rings_eq_lem_1442 (by exact_mod_cast h_step_hyp_4534)) (Nat.cast_nonneg _)) h_log_hyp_218
    nlinarith
  let A : Nat.Primes → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun _ ν => artinGaloisDef_1022 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2)
  have hAst : ∀ P ∈ sc.ω.S, ∀ i, ConvexMeasureNs1910 sc.n (A P i) ∧ ∀ m μ, (A P i m μ : ℝ) ≤ 51 * k :=
    fun P hP i => ConvexMeasureNs712.convex_measure_prop_of_prime_lem_20 w.matrix_linear_mem_lem_64 h_le_hyp_860 hk hr hP i.1.1 _
  have h_step_hyp_146 : ConvexMeasureShapesNs sc.ω S sc.n A :=
    ⟨fun P hP => ⟨fun i => (hAst P hP i).1, fun i m μ => ((hAst P hP i).2 m μ).trans (by linarith)⟩,
      h_card_le_hyp_244, h_step_hyp_63368⟩
  have h_mem_hyp_640 : ∀ P ∈ sc.ω.S, ∀ i m μ, (A P i m μ : ℝ) ≤ 64 * k :=
    fun P hP i m μ => ((hAst P hP i).2 m μ).trans (by linarith)
  have h_step_hyp_25390 : ∀ _α : (Fin N × Fin k × Fin M) × Fin (r + 1), ∀ P ∈ sc.ω.S,
      (Fintype.card w.D : ℝ) * (P : ℝ) ^ sc.n * S ^ 20 ≤ q := fun _ P hP => by
    have hb := h_eq_hyp_6070 P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have h_ne_zero_hyp_1918 : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
    have h_eq_hyp_1940 : (1 : ℝ) ≤ (P : ℝ) ^ sc.n := one_le_pow₀ hP1
    have h_le_hyp_13516 : S ^ 80 ≤ (q : ℝ) :=
      le_trans (le_mul_of_one_le_left (by positivity) h_eq_hyp_1940) hb
    have h_le_hyp_3658 : S ≤ S ^ 80 := by
      calc S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ 80 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hq' : (q : ℝ) ≤ ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) := by exact_mod_cast h_step_hyp_4534
    have matrix_linear_eq_lem_5150 : Real.exp 1 ≤ ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have h_log_hyp_282 : 1 ≤ Real.log ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) matrix_linear_eq_lem_5150
    have h_step_hyp_41072 : (Fintype.card w.D : ℝ) ≤ S :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_log_hyp_282) h_log_hyp_218
    calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ sc.n * S ^ 20 ≤ S * (P : ℝ) ^ sc.n * S ^ 20 := by gcongr
      _ = (P : ℝ) ^ sc.n * S ^ 21 := by ring
      _ ≤ (P : ℝ) ^ sc.n * S ^ 80 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) h_ne_zero_hyp_1918
      _ ≤ q := hb
  have h_finrank_le_hyp_28 := ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs3200.artin_galois_prop_of_card_lem_44 (Θ := 64 * (k : ℝ)) (n := sc.n) (g := g) hreg h_step_hyp_2866 (by linarith) h_step_hyp_19120
    (σ := (Fin N × Fin k × Fin M) × Fin (r + 1)) h_step_hyp_31686 (q := fun _ => q)
    (q₁ := fun _ => q * ⌈S ^ 20⌉₊ ^ (2 * g)) (fun _ => rfl) h_eq_hyp_5914 h_step_hyp_45774 h_step_hyp_25390 (a := A) h_step_hyp_146 h_mem_hyp_640 hc₀ h_le_hyp_5606 hB he hL
  let s : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun P i =>
    slice (2 ^ g) (64 * k) (A P ((h_step_hyp_6698.symm i.1).1, i.2)) (h_step_hyp_6698.symm i.1).2
  have hs : ConvexMeasureShapesNs sc.ω S sc.n s :=
    ⟨fun P hP => ⟨fun i => (ConvexMeasureNs712.convex_measure_le_lem_3228 (hAst P hP ((h_step_hyp_6698.symm i.1).1, i.2)).1 (2 ^ g) h_le_hyp_6660 _).1,
      fun i m μ => by
        have := (ConvexMeasureNs712.convex_measure_le_lem_3228 (hAst P hP ((h_step_hyp_6698.symm i.1).1, i.2)).1 (2 ^ g) h_le_hyp_6660 (h_step_hyp_6698.symm i.1).2).2 m μ
        have h1 : ((s P i m μ : ℝ≥0) : ℝ) ≤ 1 := by simp only [s]; exact_mod_cast this
        linarith⟩, h_log_height_hyp_40, h_step_hyp_63368⟩
  have matrix_linear_eq_zero_lem_1192 : 0 ≤ (2 : ℝ) ^ g / (64 * k) * (e + 3 * g / S) + 1 / S :=
    add_nonneg (mul_nonneg (div_nonneg (by positivity) h_le_hyp_6660.le) (add_nonneg he₀ (div_nonneg (by positivity) hS0.le)))
      (one_div_nonneg.2 hS0.le)
  have hM : ArtinGaloisNs3200 w sc.ω S sc.n (fun P i => c₀ • s P i) (fun _ : σ => q)
      ((2 : ℝ) ^ g / (64 * k) * (B + g * S ^ 46)) ((2 : ℝ) ^ g / (64 * k) * (e + 3 * g / S) + 1 / S) := by
    intro X hX
    have h_step_hyp_40824 : MatrixLinearNs1134 (fun o α => X α o) := by convert hX
    let X' : ∀ i : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g), towerBound → convexMeasureDef_696 w.D q := fun i => X (h_step_hyp_6698 i)
    have hX' : MatrixLinearNs1134 fun o i => X' i o :=
      PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_40824 (Equiv.arrowCongr h_step_hyp_6698.symm (Equiv.refl _))
    have h1 := h_finrank_le_hyp_28 X' (by convert hX')
    have hst : ConvexMeasureShapesNs sc.ω S sc.n (fun P (i : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) ×
        (L ≃ₐ[ℚ] L)) m μ => c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * A P (i.1.1, i.2) m μ / (64 * k) - i.1.2))) := by
      refine ⟨fun P hP => ⟨fun i => ?_, fun i m μ => ?_⟩, h_card_hyp_186, h_step_hyp_63368⟩
      · convert ArtinGaloisNs792.combinatorics_graph_eq_lem_3096 (ConvexMeasureNs712.convex_measure_le_lem_3228 (hAst P hP (i.1.1, i.2)).1 (2 ^ g) h_le_hyp_6660 i.1.2).1 c₀
          using 1
        funext m μ
        simp only [slice, Pi.smul_apply, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      · have h2 : c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * A P (i.1.1, i.2) m μ / (64 * k) - i.1.2)) ≤ 1 :=
          mul_le_one' h_le_hyp_5606 (min_le_left _ _)
        have h3 : ((c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * A P (i.1.1, i.2) m μ / (64 * k) - i.1.2)) : ℝ≥0) : ℝ)
            ≤ 1 := by exact_mod_cast h2
        linarith
    letI : DecidableEq (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) :=
      fun a b => Classical.propDecidable (a = b)
    have h2 := CombinatoricsGraphNs232.ConvexMeasureNs1088.tensor_liouville_eq_of_matrix_lem hst h1 (Equiv.prodCongr h_step_hyp_6698 (Equiv.refl (L ≃ₐ[ℚ] L)))
    convert h2 using 1
    · funext P i
      obtain ⟨α, τ'⟩ := i
      funext m μ
      simp only [Function.comp, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
        Prod.map, id, s, slice, Pi.smul_apply, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    · funext i o
      obtain ⟨α, τ'⟩ := i
      have hx : X (h_step_hyp_6698 (h_step_hyp_6698.symm α)) = X α := by rw [Equiv.apply_symm_apply]
      show τ' • w.artinGaloisDef_1058 1 (X α) o = τ' • w.artinGaloisDef_1058 1 (X (h_step_hyp_6698 (h_step_hyp_6698.symm α))) o
      rw [hx]
  exact ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs3200.exit hreg prop_fld_2202 hST h_lt_hyp_240 h_le_hyp_8974 (σ := σ) (q := fun _ => q) h_eq_hyp_1124 J hc₀ h_le_hyp_5606 h_step_hyp_29188 h_log_height_hyp_40
    (s := s) hs hB' matrix_linear_eq_zero_lem_1192 hρ hd hM

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1340
