module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodNe16
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

theorem core_arithmetic_ne_zero_of_exp_lem {g : CoreArithmeticNs2422} {n : ℕ} {σ : Type} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ConvexMeasureNs1910 n (a α))
    (h_mem_hyp_1824 : ∀ α, g.CoreArithmeticNs2604 (a α)) (polynomial_rings_lt_lem_106 : ∀ α m μ, a α m μ ≤ 1) {MatrixLinearNs298 h_le_hyp_13120 : ℝ} (h_measurable_hyp_14 : 0 ≤ MatrixLinearNs298)
    (h_le_hyp_2972 : 1 ≤ g.β) (hK : g.β * Real.exp (g.K * g.η) < h_le_hyp_13120) :
    (∀ α, ConvexMeasureNs1910 n ((MatrixLinearNs298.toNNReal • a) α)) ∧ (∀ α m μ, ((MatrixLinearNs298.toNNReal • a) α m μ : ℝ) ≤ MatrixLinearNs298) ∧
      ∀ α m μ, (MatrixLinearNs298.toNNReal • a) α m μ ≠ 0 → 1 < μ ∧ μ < h_le_hyp_13120 := by
  have hc : ((MatrixLinearNs298.toNNReal : ℝ)) = MatrixLinearNs298 := Real.coe_toNNReal _ h_measurable_hyp_14
  refine ⟨fun α => ?_, fun α m μ => ?_, fun α m μ coeff_ne_zero_of_val_lem => ?_⟩
  · obtain ⟨hmeas, ⟨B, hB⟩, hanti, witt_subspace_eq_zero_lem_174⟩ := ha α
    refine ⟨fun m => ?_, ⟨MatrixLinearNs298.toNNReal * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · exact (hmeas m).const_mul _
    · exact mul_le_mul_of_nonneg_left (hB m μ) zero_le
    · exact mul_le_mul_of_nonneg_left (hanti m μ) zero_le
    · funext μ
      show MatrixLinearNs298.toNNReal * a α m μ = 0
      rw [witt_subspace_eq_zero_lem_174 m hm]
      simp
  · show ((MatrixLinearNs298.toNNReal * a α m μ : ℝ≥0) : ℝ) ≤ MatrixLinearNs298
    have h1 : (a α m μ : ℝ) ≤ 1 := by exact_mod_cast polynomial_rings_lt_lem_106 α m μ
    rw [NNReal.coe_mul, hc]
    calc MatrixLinearNs298 * (a α m μ : ℝ) ≤ MatrixLinearNs298 * 1 := mul_le_mul_of_nonneg_left h1 h_measurable_hyp_14
      _ = MatrixLinearNs298 := mul_one MatrixLinearNs298
  · have hne' : a α m μ ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by
      show MatrixLinearNs298.toNNReal * a α m μ = 0
      rw [h, mul_zero])
    have hex : ∃ i < g.K, μ ∈ g.absDef_114 i := by
      by_contra h
      push Not at h
      exact hne' ((h_mem_hyp_1824 α).2 m μ h)
    obtain ⟨i, hi, hμ⟩ := hex
    obtain ⟨hμ1, h_le_hyp_15306⟩ := hμ
    have hη := g.val_fld_6058
    have hβ := g.val_fld_5168
    have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ (i : ℝ) * g.η := by positivity
    have h_exp_le_hyp_80 : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp matrix_linear_eq_zero_lem_1390
    have h_step_hyp_53404 : ((i : ℝ) + 1) * g.η ≤ (g.K : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right this hη.le
    have h_log_le_hyp_678 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((g.K : ℝ) * g.η) := Real.exp_le_exp.mpr h_step_hyp_53404
    constructor
    · calc (1 : ℝ) ≤ g.β := h_le_hyp_2972
        _ ≤ g.β * Real.exp ((i : ℝ) * g.η) := le_mul_of_one_le_right hβ.le h_exp_le_hyp_80
        _ < μ := hμ1
    · calc μ ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) := h_le_hyp_15306
        _ ≤ g.β * Real.exp ((g.K : ℝ) * g.η) := mul_le_mul_of_nonneg_left h_log_le_hyp_678 hβ.le
        _ < h_le_hyp_13120 := hK

theorem core_arithmetic_le_lem_4982 {n : ℕ} {σ : Type} {i j : σ} {a : σ → ℕ → ℝ → ℝ≥0} {β T MatrixLinearNs298 lo hi MatrixLinearNs540 : ℝ} {k : ℕ}
    (h_measurable_hyp_14 : 0 < MatrixLinearNs298) (h_le_hyp_13780 : hi ≤ MatrixLinearNs540) (hk : 0 < k) (core_arithmetic_eq_lem_1694 : 2 * hi / k ≤ β / T ^ 2)
    (hint : ∀ m μ, a j m μ ≤ a i m μ ∧ a i (m + 1) μ ≤ a j m μ)
    (val_fld_2332 : ∀ m μ, (a i m μ : ℝ) - a j m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ β / T ^ 2 ≤ MatrixLinearNs298 * ((a i m μ : ℝ) - a j m μ) ∧
      MatrixLinearNs298 * ((a i m μ : ℝ) - a j m μ) ≤ μ) :
    (∀ m μ, (MatrixLinearNs298.toNNReal • a) j m μ ≤ (MatrixLinearNs298.toNNReal • a) i m μ ∧
      (MatrixLinearNs298.toNNReal • a) i (m + 1) μ ≤ (MatrixLinearNs298.toNNReal • a) j m μ) ∧
    (∀ m μ, ((MatrixLinearNs298.toNNReal • a) i m μ : ℝ) - (MatrixLinearNs298.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((MatrixLinearNs298.toNNReal • a) i m μ : ℝ) - (MatrixLinearNs298.toNNReal • a) j m μ ∧
        ((MatrixLinearNs298.toNNReal • a) i m μ : ℝ) - (MatrixLinearNs298.toNNReal • a) j m μ ≤ μ) ∧
    (∀ m μ, ((MatrixLinearNs298.toNNReal • a) i m μ : ℝ) - (MatrixLinearNs298.toNNReal • a) j m μ ≠ 0 →
      μ ≤ MatrixLinearNs540 ∧ 2 * μ / k ≤ ((MatrixLinearNs298.toNNReal • a) i m μ : ℝ) - (MatrixLinearNs298.toNNReal • a) j m μ ∧
        ((MatrixLinearNs298.toNNReal • a) i m μ : ℝ) - (MatrixLinearNs298.toNNReal • a) j m μ ≤ μ) := by
  have hc : ((MatrixLinearNs298.toNNReal : ℝ)) = MatrixLinearNs298 := Real.coe_toNNReal _ h_measurable_hyp_14.le
  have hdiff : ∀ m μ, ((MatrixLinearNs298.toNNReal • a) i m μ : ℝ) - (MatrixLinearNs298.toNNReal • a) j m μ =
      MatrixLinearNs298 * ((a i m μ : ℝ) - a j m μ) := by
    intro m μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hc]
    ring
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_eq_hyp_322 : ∀ m μ, ((MatrixLinearNs298.toNNReal • a) i m μ : ℝ) - (MatrixLinearNs298.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((MatrixLinearNs298.toNNReal • a) i m μ : ℝ) - (MatrixLinearNs298.toNNReal • a) j m μ ∧
        ((MatrixLinearNs298.toNNReal • a) i m μ : ℝ) - (MatrixLinearNs298.toNNReal • a) j m μ ≤ μ := by
    intro m μ coeff_ne_zero_of_val_lem
    rw [hdiff] at coeff_ne_zero_of_val_lem ⊢
    have hne' : (a i m μ : ℝ) - a j m μ ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by rw [h, mul_zero])
    obtain ⟨⟨hlo, hhi⟩, h1, h2⟩ := val_fld_2332 m μ hne'
    refine ⟨⟨hlo, hhi⟩, ?_, h2⟩
    calc 2 * μ / k ≤ 2 * hi / k := by gcongr
      _ ≤ β / T ^ 2 := core_arithmetic_eq_lem_1694
      _ ≤ _ := h1
  refine ⟨fun m μ => ⟨?_, ?_⟩, h_eq_hyp_322, fun m μ coeff_ne_zero_of_val_lem => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hint m μ).1 zero_le
  · exact mul_le_mul_of_nonneg_left (hint m μ).2 zero_le
  · obtain ⟨⟨-, hhi⟩, h1, h2⟩ := h_eq_hyp_322 m μ coeff_ne_zero_of_val_lem
    exact ⟨hhi.trans h_le_hyp_13780, h1, h2⟩

theorem zmod_prop_lem_12 (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, ConvexMeasureNs1910 sc.n (a α)) {V : σ → towerBound → ℤ} {x : w.A.M.F} (hx : w.ArtinGaloisNs2986 sc a V x) {MatrixLinearNs298 : ℝ}
    (h_measurable_hyp_14 : 0 ≤ MatrixLinearNs298) :
    (MatrixLinearNs298.toNNReal • x).integrable_integral_eq_of_tendsto_lem = 0 ∧ w.ConvexMeasureNs14 (MatrixLinearNs298.toNNReal • x) (MatrixLinearNs298 * sc.G) (MatrixLinearNs298 * sc.G) (MatrixLinearNs298 * sc.e) ∧
      sc.ω.ConvexMeasureNs2124 (1 / 10) fun P => ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), CombinatoricsGraphNs150 sc.τ E V →
        dist (w.A.primeDef_126 P (MatrixLinearNs298.toNNReal • x)) (w.ideal_mem_of_mvpoly_poly_lem P sc.n (MatrixLinearNs298.toNNReal • a) E) ≤ MatrixLinearNs298 * sc.e := by
  obtain ⟨h_eq_hyp_8354, ⟨y, hy, hdy⟩, h_step_hyp_56812⟩ := hx
  have hc : ((MatrixLinearNs298.toNNReal : ℝ)) = MatrixLinearNs298 := Real.coe_toNNReal _ h_measurable_hyp_14
  refine ⟨?_, ⟨MatrixLinearNs298.toNNReal • y, ?_, ?_⟩, ?_⟩
  · rw [FilteredRingGrading.integral_le_lem_12, h_eq_hyp_8354, mul_zero]
  · have h := IsRat.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 hy MatrixLinearNs298.toNNReal
    rwa [hc] at h
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, hc]
    exact mul_le_mul_of_nonneg_left hdy h_measurable_hyp_14
  · unfold ConvexMeasureNs10.ConvexMeasureNs2124 at h_step_hyp_56812 ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) h_step_hyp_56812
    intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP.1
    rw [CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_190 w P h7 ha MatrixLinearNs298.toNNReal hE.1, MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, hc]
    exact mul_le_mul_of_nonneg_left (hQ E hE.1 hE.2) h_measurable_hyp_14

theorem convex_measure_eq_of_abs_zmod_lem {c : ℕ} (hc : 2 ≤ c) {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (h_card_lt_hyp : ConvexMeasureNs326 c sc g) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) {N : ℕ} [NeZero N] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426]
    [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {X : towerBound → ZMod N} {T₀ : towerBound → h_step_hyp_47426} {T₁ : towerBound → h_step_hyp_44734}
    (h_le_hyp_470 : MatrixLinearNs1134 fun ω => (X ω, T₀ ω, T₁ ω)) {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (AlgebraicNumbers β)] {U : ∀ β, towerBound → ZMod (AlgebraicNumbers β)}
    (hU₀ : ∀ a, IsConvexMeasureEqPred184 (U (.inl a)) T₀) (hU₁ : ∀ b, IsConvexMeasureEqPred184 (U (.inr b)) T₁)
    (hQb : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ AlgebraicNumbers β ∧ (AlgebraicNumbers β : ℝ) ≤ Real.exp sc.T)
    (h_exists_hyp_6 : ∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun ω β => E β ω) ∧
      ∀ β, card_abs_prod_le_lem (fun ω => E β ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (U β)) ω) ≤ sc.τ / 4)
    (h_eq_hyp_3440 : (AlgebraicNumbers (.inr j) : ℝ) * sc.T ^ c ≤ N) :
    ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ sc.n),
      CombinatoricsGraphNs150 (sc.τ / 4) E (fun α => α.elim (core_arithmetic_iff_lem_206 X) fun β => core_arithmetic_iff_lem_206 (U β)) := by
  intro P hP
  obtain ⟨E, h_step_hyp_57612, h_le_hyp_11748⟩ := h_exists_hyp_6 P hP
  have h_step_hyp_19532 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X (mvpoly_poly_eq_lem_28 T₀ T₁)) := h_le_hyp_470
  have IsConvexMeasureExistsPred82 : Loc (mvpoly_poly_eq_lem_28 T₀ T₁) := (MatrixLinearNs1134.snd h_step_hyp_19532).1
  have hX : MatrixLinearNs1134 X := MatrixLinearNs1134.computable_eq_lem_10 h_step_hyp_19532
  have hXZ : Indep X (mvpoly_poly_eq_lem_28 T₀ T₁) := MatrixLinearNs1134.mvpoly_poly_val_le_lem h_step_hyp_19532
  have hV : ∀ β, IsConvexMeasureEqPred184 (core_arithmetic_iff_lem_206 (U β)) (mvpoly_poly_eq_lem_28 T₀ T₁) := by
    intro β ω ω' h
    obtain ⟨h0, h1⟩ : T₀ ω = T₀ ω' ∧ T₁ ω = T₁ ω' := Prod.ext_iff.mp h
    rcases β with a | b
    · show ((U (.inl a) ω).val : ℤ) = ((U (.inl a) ω').val : ℤ)
      rw [hU₀ a ω ω' h0]
    · show ((U (.inr b) ω).val : ℤ) = ((U (.inr b) ω').val : ℤ)
      rw [hU₁ b ω ω' h1]
  obtain ⟨⟨-, h_mem_hyp_2884⟩, -, -, h_step_hyp_55652, -⟩ := h_card_lt_hyp
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hc1 : 1 ≤ c := by omega
  have h_mem_hyp_1064 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
  have h_le_hyp_4194 : sc.T ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := by linarith
  have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_le_hyp_728 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_mem_hyp_3552 hc
  have h_le_hyp_8892 : 4 * g.β ≤ (g.β * sc.T) ^ c := by nlinarith
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_step_hyp_49020 _
  have h_ne_zero_hyp_1918 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  obtain ⟨hQ, -⟩ := hQb (.inr j)
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ (AlgebraicNumbers (.inr j) : ℝ) := by positivity
  have h_le_hyp_4876 : (AlgebraicNumbers (.inr j) : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_ne_zero_hyp_604 h_mem_hyp_1064) h_eq_hyp_3440
  have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ N := by
    calc ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c := by gcongr
      _ ≤ AlgebraicNumbers (.inr j) := hQ
      _ ≤ N := h_le_hyp_4876
  have hm : (P : ℕ) ^ sc.n ≤ N := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr; exact one_le_pow₀ h_mem_hyp_3552
        _ ≤ N := hPQ
    exact_mod_cast this
  obtain ⟨E', h_step_hyp_49948, h_step_hyp_11658, h_step_hyp_26978⟩ := zmod_ne_lem_16 IsConvexMeasureExistsPred82 hm hX hXZ hV h_step_hyp_57612
  refine ⟨E', h_step_hyp_49948, ?_⟩
  rintro (_ | β)
  · refine h_step_hyp_26978.trans ?_
    have h_le_hyp_1950 : (0 : ℝ) < N := by
      have : (0 : ℝ) < (N : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      exact this
    have h_lt_hyp_2036 : (0 : ℝ) < g.β := g.val_fld_5168
    have h4 : 4 * g.β * ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc 4 * g.β * ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * (4 * g.β) := by ring
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr
        _ ≤ N := hPQ
    push_cast
    rw [div_le_iff₀ h_le_hyp_1950]
    have heq : g.β⁻¹ / 4 * (4 * g.β * ((P : ℕ) : ℝ) ^ sc.n) = ((P : ℕ) : ℝ) ^ sc.n := by
      field_simp
    calc ((P : ℕ) : ℝ) ^ sc.n = g.β⁻¹ / 4 * (4 * g.β * ((P : ℕ) : ℝ) ^ sc.n) := heq.symm
      _ ≤ sc.τ / 4 * N :=
        mul_le_mul (by linarith) h4 (mul_nonneg (by linarith) h_ne_zero_hyp_1918) (by linarith [sc.core_arithmetic_lt_lem_244])
  · exact (h_step_hyp_11658 β).trans (h_le_hyp_11748 β)

end AnalyticZeroFree
