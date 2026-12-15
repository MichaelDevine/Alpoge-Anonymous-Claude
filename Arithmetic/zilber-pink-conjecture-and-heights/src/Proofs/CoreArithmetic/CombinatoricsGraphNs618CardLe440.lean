module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodNe16
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEqPart5
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogLe1304
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Mono
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Add
public import Proofs.PolynomialRings.CombinatoricsGraphNs618AlgebraCoreArithmeticEq
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

theorem card_le_lem_440 (hH : IsExpGaloisExistsPred) : ∃ c' : ℕ, 1 ≤ c' ∧ ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c' sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0), (∀ α, ConvexMeasureNs1910 sc.n (a α)) → (∀ α, g.CoreArithmeticNs2604 (a α)) →
      (∀ α m μ, a α m μ ≤ 1) →
    ∀ (MatrixLinearNs298 : ℝ), g.β ≤ MatrixLinearNs298 → MatrixLinearNs298 ≤ g.β * sc.T ^ 2 →
    ∀ (N : ℕ) [NeZero N] (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
      (X : towerBound → ZMod N) (T₀ : towerBound → h_step_hyp_47426) (T₁ : towerBound → h_step_hyp_44734), MatrixLinearNs1134 (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (AlgebraicNumbers β)] (U : ∀ β, towerBound → ZMod (AlgebraicNumbers β)),
      (∀ β, MatrixLinearNs1134 (U β)) → (∀ a, IsConvexMeasureEqPred184 (U (.inl a)) T₀) → (∀ b, IsConvexMeasureEqPred184 (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ AlgebraicNumbers β ∧ (AlgebraicNumbers β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun ω β => E β ω) ∧
        ∀ β, card_abs_prod_le_lem (fun ω => E β ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (U β)) ω) ≤ sc.τ / 4) →
      (AlgebraicNumbers (.inr j) : ℝ) * sc.T ^ c' ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (k : ℕ), (k : ℝ) ≤ sc.T ^ 61 →
    ∀ v : ℤ, 0 ≤ v → v ≤ k + 2 →
    ∃ z : w.A.M.F, w.A.ConvexMeasureReductionNs2 z ∧ ConvexMeasureNs836 z (⌈2 * MatrixLinearNs298 * sc.T ^ 4⌉₊ + 4) ∧ w.d.D z ≤ (g.β * sc.T) ^ c' ∧
      sc.ω.ConvexMeasureNs2124 (sc.T ^ 190)⁻¹ fun P =>
        ∀ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ sc.n),
          CombinatoricsGraphNs150 (sc.τ / 4) E (fun α => α.elim (core_arithmetic_iff_lem_206 X) fun β => core_arithmetic_iff_lem_206 (U β)) →
          dist (w.A.primeDef_126 P z) (w.ideal_mem_of_mvpoly_poly_lem P sc.n (fun α m μ => MatrixLinearNs298.toNNReal * a α m μ)
            (zmodZmodDef_24 E none (some (.inr j)) (v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹ := by
  obtain ⟨cH, h_le_hyp_11060⟩ := hH 200
  refine ⟨3 * cH + 1000, by omega, ?_⟩
  intro w sc g h_step_hyp_6722 σ₀ σ₁ _ _ _ _ j hcard a hst h_eq_hyp_7156 hle MatrixLinearNs298 h_step_hyp_18100 h_eq_hyp_6572 N _ h_step_hyp_47426 h_step_hyp_44734 _ _ _ _ X T₀ T₁ h_le_hyp_470
    AlgebraicNumbers _ U hU h_le_hyp_6554 val_fld_4958 hQb h_step_hyp_10822 h_le_hyp_4876 h_finrank_exp_le_hyp k hk v abs_sum_le_lem_246 h_step_hyp_11634
  have h_step_hyp_17082 : ArtinGaloisNs1314 cH sc g sc.T := (ConvexMeasureNs326.mono (by omega) h_step_hyp_6722).2
  obtain ⟨⟨he, -⟩, -, -, h_step_hyp_55652, hlo, hΛ, -, -, -⟩ := h_step_hyp_6722
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have h_step_hyp_23530 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ val_fld_5822 (by omega)) h_step_hyp_55652
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_23530
  have h_mem_hyp_3552 : 100 ≤ g.β * sc.T := by nlinarith
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := by linarith
  have h_le_hyp_13260 : 0 ≤ MatrixLinearNs298 := by linarith
  have h_eq_hyp_7952 : ((MatrixLinearNs298.toNNReal : ℝ)) = MatrixLinearNs298 := Real.coe_toNNReal _ h_le_hyp_13260
  have val_fld_2938 : 1 ≤ (g.β * sc.T) ^ (3 * cH + 1000) := one_le_pow₀ h_le_hyp_5008
  have h_le_hyp_8238 : 1000 ≤ 3 * cH + 1000 := by omega
  have hN1 : 1 ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
  have h_le_hyp_9868 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast hN1
  have hinv : (sc.T ^ 1000)⁻¹ ≤ (sc.T ^ (4 * 200 + 4))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  have h_le_hyp_1822 : sc.τ ≤ (sc.T ^ 1000)⁻¹ := core_arithmetic_le_lem_6088 hT h_le_hyp_8238 sc.polynomial_rings_lt_lem_40 he sc.prop_fld_2020
  have h_le_hyp_10768 : sc.τ / 4 ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
    have := sc.core_arithmetic_lt_lem_244
    linarith
  have h_step_hyp_49020 : ∀ P ∈ sc.ω.S, (P : ℝ) ≤ sc.Y := fun P hP => (sc.computable_exists_lem_38 P hP).2
  have h_step_hyp_8564 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := (sc.computable_exists_lem_38 P hP).1
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ (3 * cH + 1000) := by
      calc g.β * sc.T = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ h_le_hyp_5008 (by omega)
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith
    exact_mod_cast this
  have h_mono_hyp_24 : ∀ x : ℝ, sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1000) ≤ x → 0 ≤ x →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ x := by
    intro x hx hx0
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_5008 (by omega : cH ≤ 3 * cH + 1000)) h.le
      linarith
  let V : towerBound → ℤ := fun ω => v * core_arithmetic_iff_lem_206 (U (.inr j)) ω
  let X' : towerBound → ZMod N := mvpolyPolyDef_12 X V
  let q : Option (σ₀ ⊕ σ₁) → ℕ := fun α => α.elim N AlgebraicNumbers
  have hq : ∀ α, NeZero (q α) := fun α => by
    cases α with
    | none => exact (inferInstance : NeZero N)
    | some β => exact (inferInstance : NeZero (AlgebraicNumbers β))
  let Z : ∀ α, towerBound → ZMod (q α) := fun α =>
    Option.rec (motive := fun α => towerBound → ZMod (q α)) X' (fun β => U β) α
  obtain ⟨h_det_hyp_82, h_step_hyp_26376, h_step_hyp_24612⟩ := (convex_measure_iff_lem_102 (E := X) (E' := mvpoly_poly_eq_lem_28 T₀ T₁)).mp h_le_hyp_470
  have h_step_hyp_13050 : IsConvexMeasureEqPred184 V (mvpoly_poly_eq_lem_28 T₀ T₁) := fun ω ω' h => by
    have := val_fld_4958 j ω ω' (congrArg Prod.snd h)
    simp only [V, core_arithmetic_iff_lem_206, this]
  have h_step_hyp_5732 : Indep X V := Indep.mono h_step_hyp_24612 (fun _ _ h => h) h_step_hyp_13050
  have hX' : MatrixLinearNs1134 X' ∧ Indep X' (mvpoly_poly_eq_lem_28 T₀ T₁) := by
    have h_step_hyp_16092 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 T₀ T₁) (U (.inr j))) (mvpoly_poly_eq_lem_28 T₀ T₁) :=
      fun ω ω' h => Prod.ext h (val_fld_4958 j ω ω' (congrArg Prod.snd h))
    have h1 : Indep X (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 T₀ T₁) (U (.inr j))) := Indep.mono h_step_hyp_24612 (fun _ _ h => h) h_step_hyp_16092
    have h2 := Indep.wittSubspaceDef_454 h_det_hyp_82 h1 (fun z => Equiv.addRight (((v * ((z.2).val : ℤ) : ℤ)) : ZMod N))
    exact ⟨h2.1, Indep.mono h2.2 (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)⟩
  have h_step_hyp_21332 : ∀ α, MatrixLinearNs1134 (Z α) := fun α => by
    cases α with
    | none => exact hX'.1
    | some β => exact hU β
  have h_le_hyp_13630 : (AlgebraicNumbers (.inr j) : ℝ) ≤ N := by
    have : (AlgebraicNumbers (.inr j) : ℝ) ≤ AlgebraicNumbers (.inr j) * sc.T ^ (3 * cH + 1000) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ val_fld_5822)
    linarith
  have h_step_hyp_52320 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ (q α : ℝ) := fun α => by
    cases α with
    | none => exact h_mono_hyp_24 _ (((hQb _).1).trans h_le_hyp_13630) (by positivity)
    | some β => exact h_mono_hyp_24 _ (hQb β).1 (by positivity)
  have h_step_hyp_50322 : ∀ α, (q α : ℝ) ≤ Real.exp sc.T := fun α => by
    cases α with
    | none => exact h_finrank_exp_le_hyp
    | some β => exact (hQb β).2
  have J : ∀ α, w.ArtinGaloisNs814 sc.ω (q α) sc.n (a α) (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ 200)⁻¹
      (sc.T ^ (4 * 200 + 4))⁻¹ (sc.T ^ 200)⁻¹ := fun α =>
    Classical.choice (h_le_hyp_11060 w sc g h_step_hyp_17082 (a α) (q α) (hst α) (h_eq_hyp_7156 α) (hle α) (h_step_hyp_52320 α) (h_step_hyp_50322 α))
  have h_ne_zero_hyp_1696 := g.val_fld_5168
  obtain ⟨-, ⟨y, hyR, -, h_step_hyp_46142⟩, -⟩ := w.combinatorics_graph_prop_of_card_zmod_lem_6 (δ := (sc.T ^ 200)⁻¹) J hst Z h_step_hyp_21332 (fun _ => 1)
    (fun _ => le_rfl) (N := Fintype.card (Option (σ₀ ⊕ σ₁))) le_rfl hN1 (one_le_pow₀ val_fld_5822) (by positivity)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)) (by positivity) (by positivity)
    (core_arithmetic_le_of_sum_lem_34 hT h_le_hyp_2972 h_le_hyp_9868 hcard (one_le_pow₀ val_fld_5822) (core_arithmetic_le_lem_1404 hT h_le_hyp_2972 hΛ))
  simp only [one_mul] at h_step_hyp_46142
  have h_eq_hyp_1724 := CombinatoricsGraphNs232.SchemesCurvesNs116.smul w hst h_step_hyp_46142 MatrixLinearNs298.toNNReal
  have hy1 := IsRat.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 hyR MatrixLinearNs298.toNNReal
  have hb : ∀ α, ConvexMeasureNs1910 sc.n (fun m μ => MatrixLinearNs298.toNNReal * a α m μ) := fun α => ConvexMeasureNs1910.smul (hst α) MatrixLinearNs298.toNNReal
  have h_step_hyp_59466 : ∀ β, IsConvexMeasureEqPred184 (core_arithmetic_iff_lem_206 (U β)) (mvpoly_poly_eq_lem_28 T₀ T₁) := fun β ω ω' h => by
    cases β with
    | inl b =>
      have := h_le_hyp_6554 b ω ω' (congrArg Prod.fst h)
      simp only [core_arithmetic_iff_lem_206, this]
    | inr b =>
      have := val_fld_4958 b ω ω' (congrArg Prod.snd h)
      simp only [core_arithmetic_iff_lem_206, this]
  have h_step_hyp_4898 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun o α => E α o) ∧
      ∀ α, card_abs_prod_le_lem (fun o => E α o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (Z α)) o) ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
    intro P hP
    obtain ⟨E, h_step_hyp_57612, h_le_hyp_11748⟩ := h_step_hyp_10822 P hP
    have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    have h_mem_hyp_3346 : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 (h_step_hyp_49020 P hP) _
    have h_mem_hyp_2608 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_mem_hyp_3346
    have hm : (P : ℕ) ^ sc.n ≤ N := by
      have h1 : sc.Y ^ sc.n ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1000) := le_mul_of_one_le_right h_mem_hyp_2608 val_fld_2938
      have : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ N := by linarith [(hQb (.inr j)).1]
      exact_mod_cast this
    obtain ⟨E', h_step_hyp_49948, h_mem_hyp_1804, h_norm_hyp_170⟩ := zmod_ne_lem_16 (Z := mvpoly_poly_eq_lem_28 T₀ T₁) h_step_hyp_26376.1 hm hX'.1 hX'.2
      (V := fun β => core_arithmetic_iff_lem_206 (U β)) h_step_hyp_59466 h_step_hyp_57612
    refine ⟨E', h_step_hyp_49948, fun α => ?_⟩
    cases α with
    | none =>
      exact h_norm_hyp_170.trans ((core_arithmetic_le_lem_4184 hT h_le_hyp_8238 (by positivity) h_mem_hyp_3346 val_fld_2938 (hQb (.inr j)).1 h_le_hyp_4876).trans hinv)
    | some β => exact (h_mem_hyp_1804 β).trans ((h_le_hyp_11748 β).trans h_le_hyp_10768)
  have h_step_hyp_16176 : ∀ P ∈ sc.ω.S, ∀ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun o α => E α o) →
      norm_integral_eq_of_measurable_lem (w.ideal_mem_of_mvpoly_poly_lem P sc.n (fun α m μ => MatrixLinearNs298.toNNReal * a α m μ) E) ≤ MatrixLinearNs298 * sc.T := by
    intro P hP E hE
    refine (w.log_card_le_lem_150 P (h_step_hyp_8564 P hP) hb (ϱ := MatrixLinearNs298.toNNReal) (fun α μ _ => ?_) hE).trans ?_
    · exact mul_le_of_le_one_right (by positivity) (hle α 0 μ)
    · rw [h_eq_hyp_7952]
      apply mul_le_mul_of_nonneg_left _ h_le_hyp_13260
      have hP1 : (1 : ℝ) ≤ (P : ℕ) := by
        have := h_step_hyp_8564 P hP
        exact_mod_cast (by omega : 1 ≤ (P : ℕ))
      have h_log_le_hyp_12 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (h_step_hyp_49020 P hP)
      have h_ne_zero_hyp_608 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have hnl : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T :=
        le_trans (mul_le_mul_of_nonneg_left h_log_le_hyp_12 (Nat.cast_nonneg _)) sc.log_le_fld_60
      have key := mul_le_mul hcard hnl (mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_608) val_fld_2864.le
      calc Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁)) * sc.n * Real.log ((P : ℕ) : ℝ))
          ≤ Real.sqrt (sc.T * sc.T) := Real.sqrt_le_sqrt (by rw [mul_assoc]; exact key)
        _ = sc.T := Real.sqrt_mul_self val_fld_2864.le
  obtain ⟨h_coeff_eq_hyp_48, h_step_hyp_27450⟩ := core_arithmetic_le_lem_6046 hT hcard
  obtain ⟨he1, hfin⟩ := core_arithmetic_le_lem_896 hT (Nat.cast_nonneg _) hcard h_step_hyp_23530 h_eq_hyp_6572
  obtain ⟨z, h_step_hyp_51068, h_step_hyp_41922, h_step_hyp_12788, -, hzy⟩ := w.core_arithmetic_prop_of_zmod_lem_56 (ζ := sc.T) hb hy1 h_eq_hyp_1724 (lt_of_le_of_lt h_coeff_eq_hyp_48 h_step_hyp_27450) h_step_hyp_4898
    h_step_hyp_16176 (le_trans h_le_hyp_2972 h_step_hyp_18100) hT val_fld_2864.le le_rfl (by positivity) (by rw [h_eq_hyp_7952]; exact mul_le_of_le_one_right h_le_hyp_13260 he1)
  refine ⟨z, h_step_hyp_51068, h_step_hyp_41922, ?_, ?_⟩
  · refine h_step_hyp_12788.trans (hy1.ht.trans ?_)
    rw [h_eq_hyp_7952]
    refine le_trans (mul_le_mul_of_nonneg_left (log_le_lem_1304 hT h_le_hyp_2972 h_le_hyp_9868 hcard (one_le_pow₀ val_fld_5822)) h_le_hyp_13260) ?_
    exact core_arithmetic_le_lem_992 hT h_le_hyp_2972 h_le_hyp_13260 h_eq_hyp_6572
  ·
    have h_step_hyp_15584 : ∀ o, |((V o : ℤ) : ℝ)| ≤ ((k : ℝ) + 2) * AlgebraicNumbers (.inr j) := fun o => by
      have h1 : ((U (.inr j) o).val : ℝ) ≤ AlgebraicNumbers (.inr j) := by exact_mod_cast (ZMod.val_lt _).le
      have hv' : (v : ℝ) ≤ k + 2 := by exact_mod_cast h_step_hyp_11634
      have h_ne_zero_hyp_1958 : (0 : ℝ) ≤ v := by exact_mod_cast abs_sum_le_lem_246
      have h0 : (0 : ℝ) ≤ v * ((U (.inr j) o).val : ℝ) := mul_nonneg h_ne_zero_hyp_1958 (Nat.cast_nonneg _)
      simp only [V, core_arithmetic_iff_lem_206]
      push_cast
      rw [abs_of_nonneg h0]
      exact mul_le_mul hv' h1 (Nat.cast_nonneg _) (by positivity)
    have hw := convex_measure_ne_lem_50 h_det_hyp_82 h_step_hyp_5732 h_step_hyp_15584
    have hw' := core_arithmetic_le_lem_916 hT h_le_hyp_8238 hk (by exact_mod_cast (NeZero.pos (AlgebraicNumbers (.inr j)))) h_le_hyp_4876
    have hsum := core_arithmetic_le_lem_274 hT sc.core_arithmetic_lt_lem_244.le h_le_hyp_1822 (le_trans hw hw')
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h_eq_hyp_1724 h_coeff_eq_hyp_48 (fun P _ hQ E hE => ?_)
    let E'' := zmodZmodDef_24 E none (some (.inr j)) (v : ZMod ((P : ℕ) ^ sc.n))
    have h_step_hyp_17916 : MatrixLinearNs1134 (fun o α => E'' α o) := by
      have h := PlacedTensorLiouville.Heights.CombinatoricsGraphNs638.core_arithmetic_eq_lem_11714 hE.1 (α := none) (γ := some (.inr j)) (by simp) isUnit_one
        (v : ZMod ((P : ℕ) ^ sc.n))
      have e : E'' = Function.update E none
          (fun o => 1 * E none o + (v : ZMod ((P : ℕ) ^ sc.n)) * E (some (.inr j)) o) := by
        simp only [E'', zmodZmodDef_24, one_mul]
      rw [e]
      exact h
    have h_step_hyp_32462 : ∀ α, card_abs_prod_le_lem (fun o => E'' α o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (Z α)) o) ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
      intro α
      cases α with
      | none =>
        have s2 := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_le_lem_1206
          (A := fun o => E (some (.inr j)) o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (U (.inr j))) o ∨ core_arithmetic_iff_lem_206 X' o ≠ core_arithmetic_iff_lem_206 X o + V o)
          (B := fun o => E (some (.inr j)) o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (U (.inr j))) o)
          (C := fun o => core_arithmetic_iff_lem_206 X' o ≠ core_arithmetic_iff_lem_206 X o + V o) (fun o h1 h2 h3 => h3.elim h1 h2)
        have s1 := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_le_lem_1206
          (A := fun o => E'' none o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X') o)
          (B := fun o => E none o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) o)
          (C := fun o => E (some (.inr j)) o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (U (.inr j))) o ∨ core_arithmetic_iff_lem_206 X' o ≠ core_arithmetic_iff_lem_206 X o + V o)
          (fun o hB hC hA => by
            push Not at hB hC
            apply hA
            simp only [E'', zmodZmodDef_24, Function.update_self, matrixLinearDef_666] at hB hC ⊢
            rw [hB, hC.1, hC.2]
            simp only [V]
            push_cast
            ring)
        have mvpoly_poly_eq_lem_1986 : card_abs_prod_le_lem (fun o => E none o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X) o) ≤ sc.τ / 4 := hE.2 none
        have polynomial_rings_eq_lem_4406 : card_abs_prod_le_lem (fun o => E (some (.inr j)) o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (U (.inr j))) o) ≤ sc.τ / 4 := hE.2 (some (.inr j))
        show card_abs_prod_le_lem (fun o => E'' none o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X') o) ≤ _
        exact le_trans s1 (le_trans (add_le_add mvpoly_poly_eq_lem_1986 (le_trans s2 (add_le_add polynomial_rings_eq_lem_4406 le_rfl))) hsum)
      | some β =>
        have e : E'' (some β) = E (some β) := by
          simp only [E'', zmodZmodDef_24]
          exact Function.update_of_ne (Option.some_ne_none β) _ _
        show card_abs_prod_le_lem (fun o => E'' (some β) o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (U β)) o) ≤ _
        rw [e]
        exact (hE.2 (some β)).trans h_le_hyp_10768
    have hd := hQ E'' h_step_hyp_17916 h_step_hyp_32462
    have hz' := hzy
    rw [h_eq_hyp_7952] at hd hz'
    calc dist (w.A.primeDef_126 P z) (w.ideal_mem_of_mvpoly_poly_lem P sc.n (fun α m μ => MatrixLinearNs298.toNNReal * a α m μ) E'')
        ≤ dist (w.A.primeDef_126 P z) (w.A.primeDef_126 P (MatrixLinearNs298.toNNReal • y)) +
          dist (w.A.primeDef_126 P (MatrixLinearNs298.toNNReal • y)) (w.ideal_mem_of_mvpoly_poly_lem P sc.n (fun α m μ => MatrixLinearNs298.toNNReal * a α m μ) E'') :=
          dist_triangle _ _ _
      _ ≤ dist z (MatrixLinearNs298.toNNReal • y) + MatrixLinearNs298 * (41 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * (sc.T ^ 200)⁻¹ +
          (sc.T ^ 200)⁻¹) := add_le_add (convex_measure_le_lem_2554 P z _) hd
      _ ≤ g.β * (sc.T ^ 190)⁻¹ := by linarith

end AnalyticZeroFree
