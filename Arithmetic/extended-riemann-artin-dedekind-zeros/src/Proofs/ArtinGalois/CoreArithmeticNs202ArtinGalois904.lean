module

public import Proofs.ArtinGalois.CoreArithmeticNs202ArtinGaloisNs2992
public import Proofs.ArtinGalois.CoreArithmeticNs202ArtinGalois2490
public import Proofs.ArtinGalois.ArtinGaloisFieldNs6FieldArtinGalois920

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs202

open AnalyticZeroFree AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.CoreArithmeticNs202.ArtinGaloisFieldNs6

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def artinGaloisDef_904 (D : ArtinGaloisNs2992 F) (h_step_hyp_10282 : ℕ) (η : ℝ) (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) : (L ≃ₐ[ℚ] L) → ℝ → ℝ :=
  supp_subset_lem_56 η (coreArithmeticDef_276 (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ) convexMeasureDef_462 num start

structure InjLogStruct (D : ArtinGaloisNs2992 F) (h_step_hyp_10282 K0 : ℕ) (η β₀ : ℝ) : Prop where
  val_fld_6058 : 0 < η
  core_arithmetic_le_lem_1050 : ∀ n t k, D.g n t k ≤ n
  prop_fld_248 : ∀ n t b k, D.g' n t b k ≤ n
  g_supp : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282
  prop_fld_130 : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282
  contNormDef : (h_step_hyp_10282 : ℝ) * η ≤ β₀
  prop_fld_6 : β₀ ≤ Real.log 2
  prop_fld_562 : β₀ ≤ 1

theorem card_sum_eq_of_inj_lem_2 (D : ArtinGaloisNs2992 F) (e : ι → F) (he : Function.Injective e)
    (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {h_step_hyp_10282 K0 : ℕ} {η β₀ T : ℝ}
    (h_step_hyp_7150 : InjLogStruct D h_step_hyp_10282 K0 η β₀) (sh : (L ≃ₐ[ℚ] L) → ℕ → ℝ) :
    ∑ b, IsLogPrimeSumLtPred2 sh K0 T (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) b) =
      (Fintype.card F : ℝ) ^ 2 * IsLogPrimeSumLtPred2 sh K0 T (artinGaloisDef_904 L D h_step_hyp_10282 η convexMeasureDef_462 num start) := by
  classical
  rw [Fintype.sum_sum_type]
  have hball : ∀ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.MatrixLinearNs2072 (num k))),
      IsLogPrimeSumLtPred2 sh K0 T (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282)
        (.inr x)) = 0 := by
    rintro ⟨k, a, r, t⟩
    rw [artin_galois_eq_lem_2436, convex_measure_eq_lem_5676]
    have hz := fun τ : L ≃ₐ[ℚ] L => measurable_abs_ne_zero_lem h_step_hyp_7150.val_fld_6058 h_step_hyp_7150.contNormDef
      (h_step_hyp_7150.prop_fld_130 (num k) t (decide (τ = convexMeasureDef_462 k))) (h_step_hyp_7150.prop_fld_248 (num k) t (decide (τ = convexMeasureDef_462 k)))
      (start k)
    exact convex_measure_eq_zero_of_log_lem sh T h_step_hyp_7150.prop_fld_6 (fun τ u hu => (hz τ).2.2.2 u hu)
      (fun τ u hu => (hz τ).2.2.2 u hu)
  rw [Finset.sum_eq_zero (fun x _ => hball x), add_zero]
  have key := core_arithmetic_eq_of_log_inj_lem sh K0 T h_step_hyp_7150.val_fld_6058 h_step_hyp_7150.prop_fld_6 (fun n => Fin (D.MatrixLinearNs650 n))
    (injDef_18 D h_step_hyp_10282) D.ρ (fun n t j hj => artin_galois_eq_zero_lem_944 h_step_hyp_7150.val_fld_6058 h_step_hyp_7150.contNormDef (h_step_hyp_7150.g_supp n t) j hj)
    (fun n t j => by
      show |(matrixLinearDef_60 h_step_hyp_10282 (D.g n t) j : ℝ)| ≤ n
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h_step_hyp_7150.core_arithmetic_le_lem_1050 n t ((h_step_hyp_10282 : ℤ) - 1 - j)) convexMeasureDef_462 num start e he
  calc ∑ matrixLinearDef_184 : F × F, IsLogPrimeSumLtPred2 sh K0 T
        (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) (.inl matrixLinearDef_184))
      = ∑ matrixLinearDef_184 : F × F, IsLogPrimeSumLtPred2 sh K0 T (sumDef_280 e
          (absDef_236 η (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ convexMeasureDef_462 num start) matrixLinearDef_184) := by
        refine Finset.sum_congr rfl fun matrixLinearDef_184 _ => ?_
        obtain ⟨a, b⟩ := matrixLinearDef_184
        rw [artin_galois_eq_of_inj_lem_46 L D e he convexMeasureDef_462 num start h_step_hyp_10282 η a b]
    _ = _ := by rw [card_sum_eq_lem_6, key]; rfl

theorem exp_card_le_of_inj_lem (D : ArtinGaloisNs2992 F) (e : ι → F) (he : Function.Injective e)
    (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {h_step_hyp_10282 K0 : ℕ} {η β₀ T : ℝ}
    (h_step_hyp_7150 : InjLogStruct D h_step_hyp_10282 K0 η β₀) (hT : 0 ≤ T) :
    ∃ E : ℝ, 0 ≤ E ∧
      E ≤ ∑ k, (Fintype.card F * D.Q (num k) * D.MatrixLinearNs2072 (num k) : ℕ) * (num k : ℝ) * β₀ *
        Real.exp (-((start k : ℝ) * η)) * Fintype.card (L ≃ₐ[ℚ] L) ∧
      ∑ b, sumIntegralDef_10 T (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) b) =
        (Fintype.card F : ℝ) ^ 2 * sumIntegralDef_10 T (artinGaloisDef_904 L D h_step_hyp_10282 η convexMeasureDef_462 num start) + E := by
  classical
  have hL := fun i => artin_galois_le_lem_3042 L D h_step_hyp_7150.val_fld_6058 h_step_hyp_7150.contNormDef h_step_hyp_7150.core_arithmetic_le_lem_1050 h_step_hyp_7150.g_supp convexMeasureDef_462 num start T i
  have hB := abs_le_lem_214 L D e convexMeasureDef_462 num start h_step_hyp_7150.val_fld_6058 h_step_hyp_7150.contNormDef h_step_hyp_7150.prop_fld_248 h_step_hyp_7150.prop_fld_130 T
  refine ⟨∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.MatrixLinearNs2072 (num k))),
      sumIntegralDef_10 T (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) (.inr x)),
    Finset.sum_nonneg fun x _ => (hB x).1 hT, ?_, ?_⟩
  · calc _ ≤ ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.MatrixLinearNs2072 (num k))),
          (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (num x.1 * β₀ * Real.exp (-((start x.1 : ℝ) * η))) :=
          Finset.sum_le_sum fun x _ => (le_abs_self _).trans (hB x).2.1
      _ = _ := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  · rw [Fintype.sum_sum_type]
    congr 1
    calc ∑ matrixLinearDef_184 : F × F, sumIntegralDef_10 T
          (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) (.inl matrixLinearDef_184))
        = ∑ matrixLinearDef_184 : F × F, sumIntegralDef_10 T (sumDef_280 e
            (absDef_236 η (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ convexMeasureDef_462 num start) matrixLinearDef_184) := by
          refine Finset.sum_congr rfl fun matrixLinearDef_184 _ => ?_
          obtain ⟨a, b⟩ := matrixLinearDef_184
          rw [artin_galois_eq_of_inj_lem_46 L D e he convexMeasureDef_462 num start h_step_hyp_10282 η a b]
      _ = _ := by
          rw [card_sum_eq_lem_30 T e _ fun i u => (hL i).1 u, sum_eq_lem_1340]
          rfl

theorem card_sum_le_of_inj_lem_2 (D : ArtinGaloisNs2992 F) (e : ι → F) (he : Function.Injective e)
    (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {h_step_hyp_10282 K0 : ℕ} {η β₀ T : ℝ}
    (h_step_hyp_7150 : InjLogStruct D h_step_hyp_10282 K0 η β₀) (hT : 0 ≤ T) :
    ∑ b, sumIntegralDef_10 T (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) b) *
        mass_2 T (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) b) ≤
      (Fintype.card F : ℝ) ^ 2 * (sumIntegralDef_10 T (artinGaloisDef_904 L D h_step_hyp_10282 η convexMeasureDef_462 num start) *
          mass_2 T (artinGaloisDef_904 L D h_step_hyp_10282 η convexMeasureDef_462 num start)) +
        ∑ k, (Fintype.card F * D.Q (num k) *
            (D.MatrixLinearNs650 (num k) + Fintype.card (L ≃ₐ[ℚ] L) ^ 2 * D.MatrixLinearNs2072 (num k)) : ℕ) *
          (num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)) := by
  classical
  have hL := fun i => artin_galois_le_lem_3042 L D h_step_hyp_7150.val_fld_6058 h_step_hyp_7150.contNormDef h_step_hyp_7150.core_arithmetic_le_lem_1050 h_step_hyp_7150.g_supp convexMeasureDef_462 num start T i
  have hB := abs_le_lem_214 L D e convexMeasureDef_462 num start h_step_hyp_7150.val_fld_6058 h_step_hyp_7150.contNormDef h_step_hyp_7150.prop_fld_248 h_step_hyp_7150.prop_fld_130 T
  set cG := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with polyCoeffSumDef_2
  set cF := (Fintype.card F : ℝ) with hcF
  have hc : cF ≠ 0 := by rw [hcF]; exact_mod_cast Fintype.card_ne_zero
  have hw : 0 ≤ β₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) h_step_hyp_7150.val_fld_6058.le) h_step_hyp_7150.contNormDef
  rw [Fintype.sum_sum_type]
  have h_step_hyp_45128 : ∑ matrixLinearDef_184 : F × F, sumIntegralDef_10 T
        (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) (.inl matrixLinearDef_184)) *
        mass_2 T (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) (.inl matrixLinearDef_184)) ≤
      cF ^ 2 * (sumIntegralDef_10 T (artinGaloisDef_904 L D h_step_hyp_10282 η convexMeasureDef_462 num start) * mass_2 T (artinGaloisDef_904 L D h_step_hyp_10282 η convexMeasureDef_462 num start)) +
        ∑ k, cF * ((D.MatrixLinearNs650 (num k) * D.Q (num k) : ℕ) *
          ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    have hm := card_sum_le_of_inj_lem T hT e he
      (absDef_236 η (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ convexMeasureDef_462 num start)
      (fun i u => (hL i).1 u) (fun i u => (hL i).2.1 u)
    rw [sum_eq_lem_1340] at hm
    calc _ = ∑ matrixLinearDef_184 : F × F, sumIntegralDef_10 T (sumDef_280 e
            (absDef_236 η (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ convexMeasureDef_462 num start) matrixLinearDef_184) *
          mass_2 T (sumDef_280 e
            (absDef_236 η (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ convexMeasureDef_462 num start) matrixLinearDef_184) := by
          refine Finset.sum_congr rfl fun matrixLinearDef_184 _ => ?_
          obtain ⟨a, b⟩ := matrixLinearDef_184
          rw [artin_galois_eq_of_inj_lem_46 L D e he convexMeasureDef_462 num start h_step_hyp_10282 η a b]
      _ = cF ^ 2 * IsInjCardSumEqPred (fun matrixLinearDef_184 => sumIntegralDef_10 T (sumDef_280 e
            (absDef_236 η (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ convexMeasureDef_462 num start) matrixLinearDef_184) *
          mass_2 T (sumDef_280 e
            (absDef_236 η (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ convexMeasureDef_462 num start) matrixLinearDef_184)) :=
          card_sum_eq_lem_6 _
      _ ≤ cF ^ 2 * (sumIntegralDef_10 T (artinGaloisDef_904 L D h_step_hyp_10282 η convexMeasureDef_462 num start) *
            mass_2 T (artinGaloisDef_904 L D h_step_hyp_10282 η convexMeasureDef_462 num start) +
          ∑ i, cF⁻¹ * ∑ u, sumIntegralDef_10 T (absDef_236 η (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ
              convexMeasureDef_462 num start i u) * mass_2 T (absDef_236 η (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282)
              D.ρ convexMeasureDef_462 num start i u)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
          rw [mul_add, Finset.mul_sum]
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
          rw [sq, mul_assoc, mul_inv_cancel_left₀ hc]
          exact mul_le_mul_of_nonneg_left (hL i).2.2 (by positivity)
  have hball : ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.MatrixLinearNs2072 (num k))),
        sumIntegralDef_10 T (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) (.inr x)) *
        mass_2 T (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) (.inr x)) ≤
      ∑ k, ((Fintype.card F * D.Q (num k) * D.MatrixLinearNs2072 (num k) : ℕ) : ℝ) *
        (cG ^ 2 * ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    calc _ ≤ ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.MatrixLinearNs2072 (num k))),
          cG ^ 2 * ((num x.1 : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start x.1 : ℝ) * η))) := by
          refine Finset.sum_le_sum fun x _ => ?_
          obtain ⟨-, h1, h2⟩ := hB x
          calc _ ≤ |sumIntegralDef_10 T (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1)
                  (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) (.inr x)) * mass_2 T (artinGaloisDef_1608 L η (absAbsDef_2 D e num)
                  (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) (.inr x))| := le_abs_self _
            _ = _ := abs_mul _ _
            _ ≤ (cG * (num x.1 * β₀ * Real.exp (-((start x.1 : ℝ) * η)))) * (cG * (num x.1 * β₀)) :=
                mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hw) (Real.exp_pos _).le))
            _ = _ := by ring
      _ = _ := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  have heq : ∑ k, ((Fintype.card F * D.Q (num k) *
        (D.MatrixLinearNs650 (num k) + Fintype.card (L ≃ₐ[ℚ] L) ^ 2 * D.MatrixLinearNs2072 (num k)) : ℕ) : ℝ) *
        (num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)) =
      ∑ k, cF * ((D.MatrixLinearNs650 (num k) * D.Q (num k) : ℕ) *
          ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) +
        ∑ k, ((Fintype.card F * D.Q (num k) * D.MatrixLinearNs2072 (num k) : ℕ) : ℝ) *
          (cG ^ 2 * ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcF, polyCoeffSumDef_2]
    push_cast
    ring
  rw [heq]
  linarith

theorem integral_eq_of_sum_lem (D : ArtinGaloisNs2992 F) (e : ι → F) (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) {h_step_hyp_10282 K0 : ℕ} {η β₀ T : ℝ} (h_step_hyp_7150 : InjLogStruct D h_step_hyp_10282 K0 η β₀) :
    ∑ b, sumIntegralDef_10 T (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) b) =
      ∑ k, ∑ a : F, ∑ r : Fin (D.Q (num k)), ∑ ν : Fin (D.MatrixLinearNs650 (num k)) ⊕ Fin (D.MatrixLinearNs2072 (num k)),
        ∑ τ' : L ≃ₐ[ℚ] L, ∫ u in (0 : ℝ)..T,
          coreArithmeticDef_2130 η (fun j => (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 ⟨k, a, r, ν⟩ τ' j : ℝ)) (start k) u *
            Real.exp (-u) := by
  classical
  rw [sum_eq_lem_1896 L T η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282)
    (artin_galois_eq_lem_4272 L D num convexMeasureDef_462 start h_step_hyp_7150.val_fld_6058 h_step_hyp_7150.contNormDef h_step_hyp_7150.core_arithmetic_le_lem_1050 h_step_hyp_7150.prop_fld_248 h_step_hyp_7150.g_supp h_step_hyp_7150.prop_fld_130)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem exp_card_sum_eq_lem (D : ArtinGaloisNs2992 F) (num start : ι → ℕ) (η : ℝ) :
    ∑ n : ArtinGaloisStruct242 D num, (num n.1 : ℝ) ^ 2 * Real.exp (-((start n.1 : ℝ) * η)) =
      ∑ k, (Fintype.card F * D.Q (num k) * (D.MatrixLinearNs650 (num k) + D.MatrixLinearNs2072 (num k)) : ℕ) *
        ((num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η))) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

open Classical in
theorem artin_galois_prop_of_log_sum_lem (D : ArtinGaloisNs2992 F) (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {h_step_hyp_10282 K0 K : ℕ}
    {η β₀ h x : ℝ} (h_step_hyp_7150 : InjLogStruct D h_step_hyp_10282 K0 η β₀) (hx : 0 < x) (hK : (K : ℝ) * η = Real.log x)
    (hs : ∀ k, start k + h_step_hyp_10282 ≤ K) (k : ι) (a : F) (r : Fin (D.Q (num k))) :
    IsExpNeZeroPred4 h η K (start k) h_step_hyp_10282 * ∑ ν : Fin (D.MatrixLinearNs650 (num k)) ⊕ Fin (D.MatrixLinearNs2072 (num k)),
        ∑ τ' : L ≃ₐ[ℚ] L, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsAbsPropPred20 L (D.g (num k)) (D.g' (num k)) (convexMeasureDef_462 k) ν τ'))
          η (num k) 0 h_step_hyp_10282 =
      h * x * ∑ ν : Fin (D.MatrixLinearNs650 (num k)) ⊕ Fin (D.MatrixLinearNs2072 (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
        ∫ u in (0 : ℝ)..Real.log x,
          coreArithmeticDef_2130 η (fun j => (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 ⟨k, a, r, ν⟩ τ' j : ℝ)) (start k) u *
            Real.exp (-u) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  obtain ⟨hle, hsupp⟩ := artin_galois_ne_zero_lem_30 L D h_step_hyp_7150.core_arithmetic_le_lem_1050 h_step_hyp_7150.prop_fld_248 h_step_hyp_7150.g_supp h_step_hyp_7150.prop_fld_130 (num k)
    (convexMeasureDef_462 k) ν τ'
  rw [artin_galois_eq_lem_1298, IsExpNeZeroPred4, mul_assoc, log_exp_integral_eq_lem hx h_step_hyp_7150.val_fld_6058 hK (hs k) _ hsupp hle, mul_assoc]

end ArtinDedekindLSeries.CoreArithmeticNs202

