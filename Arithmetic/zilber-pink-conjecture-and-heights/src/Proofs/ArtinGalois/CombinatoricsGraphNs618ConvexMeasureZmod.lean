module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618GaloisPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart6
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExists22
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureZmodPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure614
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MonoPart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs104ZmodEq496
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field
namespace ConvexMeasureNs1094
open AnalyticZeroFree.ConvexMeasureNs1094 (convexMeasureDef_614 convex_measure_prop_lem_708)
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_prop_of_zmod_lem_250 {σ : Type} [Fintype σ] [DecidableEq σ] {w : CombinatoricsGraphNs232 L} {P : Nat.Primes} {n : ℕ} {τ τ' : ℝ}
    {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} {V : σ → towerBound → 𝓞 L} (h : w.CombinatoricsGraphNs150 P n τ E V) (hτ : τ ≤ τ') :
    w.CombinatoricsGraphNs150 P n τ' E V :=
  ⟨h.1, fun α => (h.2 α).trans hτ⟩

private theorem artin_galois_eq_of_prime_zmod_lem_34 {σ : Type} [Fintype σ] [DecidableEq σ] {w : CombinatoricsGraphNs232 L} {P : Nat.Primes} {n : ℕ}
    {τ : ℝ} {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} {V : σ → towerBound → 𝓞 L} (h : w.CombinatoricsGraphNs150 P n τ E V)
    (hV : ∀ α, Loc (V α)) (g : convexMeasureDef_312) : w.CombinatoricsGraphNs150 P n τ (fun α => convex_measure_eq_lem_1760 g (E α)) (fun α => convex_measure_eq_lem_1760 g (V α)) := by
  refine ⟨?_, fun α => ?_⟩
  · exact h.1.convex_measure_eq_lem_1760 g
  · have hloc : Loc fun o => E α o ≠ w.matrix_linear_exists_lem_470 P n (V α o) :=
      ((h.1.1.comp fun x => x α).mvpoly_poly_eq_lem_28 ((hV α).comp fun v => w.matrix_linear_exists_lem_470 P n v)).comp fun p => p.1 ≠ p.2
    have := convex_measure_eq_lem_3330 g hloc
    calc card_abs_prod_le_lem (fun o => convex_measure_eq_lem_1760 g (E α) o ≠ w.matrix_linear_exists_lem_470 P n (convex_measure_eq_lem_1760 g (V α) o)) =
          card_abs_prod_le_lem (convex_measure_eq_lem_1760 g fun o => E α o ≠ w.matrix_linear_exists_lem_470 P n (V α o)) := rfl
      _ = card_abs_prod_le_lem (fun o => E α o ≠ w.matrix_linear_exists_lem_470 P n (V α o)) := this
      _ ≤ τ := h.2 α

private theorem artin_galois_eq_of_prime_lem_72 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) (t : ℝ≥0) (y : w.W.M.F) :
    w.zmodZmodDef P (t • y) = t • w.zmodZmodDef P y := by
  unfold CombinatoricsGraphNs232.zmodZmodDef
  split_ifs with hP
  · exact AnalyticZeroFree.Field.CoreArithmeticNs2216.convex_measure_eq_lem_6320 _ t y
  · exact (CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 t).symm

theorem convex_measure_prop_of_log_lem_44 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ} {V : Fin 2 → towerBound → 𝓞 L}
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.IsZmodExistsPred4 ω S n V β q) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.IsConvexMeasureLePred88 ω S G n V := by
  obtain ⟨hloc, ⟨U, hU, hV0⟩, ⟨g, hg0, hg1⟩, h_prod_le_hyp_18⟩ := hR
  obtain ⟨h_step_hyp_6936, hω, prop_fld_2202⟩ := id hreg
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, h_step_hyp_57512, h_log_le_hyp_990, hΛ⟩ := id h_step_hyp_6936
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_abs_ne_zero_hyp_2 : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans h_step_hyp_57512
  have hG : (100 : ℝ) ≤ G := hS.trans h_abs_ne_zero_hyp_2
  have h_mem_hyp_1054 : w.artinGaloisDef_1328 ≤ S := by
    rcases le_or_gt w.artinGaloisDef_1328 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1.le (by norm_num : (10 : ℕ) ≠ 0)).trans prop_fld_2202
  have polyCoeffSumDef_2 : w.artinGaloisDef_1328 ≤ G := h_mem_hyp_1054.trans h_abs_ne_zero_hyp_2
  have hab : ∀ α, ConvexMeasureNs1910 n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ α m μ, ((![a, c] α m μ : ℝ≥0) : ℝ) ≤ S := by
    intro α m μ
    fin_cases α
    · exact haS m μ
    · exact (NNReal.coe_le_coe.2 (hca m μ)).trans (haS m μ)
  have hcard : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have hst : ConvexMeasureShapesNs ω S n (fun _ => ![a, c]) := ⟨fun P _ => ⟨hab, supp_coeff_le_of_mvpoly_poly_lem_80⟩, hcard, hn⟩
  have h_step_hyp_10822 : ∀ P ∈ ω.S, ∃ E : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n), w.CombinatoricsGraphNs150 P n (tau_2 S) E V := by
    intro P hP
    obtain ⟨E, hE, -⟩ := h_prod_le_hyp_18 P hP
    exact ⟨E, hE⟩
  choose! E hE using h_step_hyp_10822
  have matrix_linear_mem_of_ideal_lem_42 := CombinatoricsGraphNs232.ConvexMeasureNs1088.move hst hω hloc h g
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, hfy⟩ := h
  obtain ⟨y₂, f₂, hy₂, h_step_hyp_16340, h_step_hyp_59510, h_step_hyp_47518⟩ := matrix_linear_mem_of_ideal_lem_42
  have h_le_hyp_1738 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hyh := hy.smul (1 / 2 : ℝ≥0)
  have h_eq_hyp_6880 := hy₂.smul (1 / 2 : ℝ≥0)
  rw [h_le_hyp_1738] at hyh h_eq_hyp_6880
  have val_fld_3972 : S ^ 3 + 1 ≤ S ^ 4 := by
    have h3 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
    nlinarith [show S ^ 4 = S * S ^ 3 by ring]
  have h_le_hyp_12852 : S ^ 3 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 3 ≤ 50)).trans h_step_hyp_57512
  have h_eq_hyp_8132 : G ^ 10 ≤ ω.Λ :=
    (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ G) (by norm_num : 10 ≤ 1000)).trans hΛ
  obtain ⟨z, hz, -, h_norm_sum_le_hyp_2⟩ := log_exists_lem_22 w ω hω (S := G) (δ := G⁻¹) hG polyCoeffSumDef_2 (by rw [one_div])
    (inv_le_one_of_one_le₀ (by linarith)) (by linarith : 1 / 2 * S ^ 3 ≤ G) (by linarith : 1 / 2 * S ^ 3 ≤ G)
    (by linarith : 1 / 2 * B ≤ G) (by linarith : 1 / 2 * B ≤ G) h_eq_hyp_8132 hyh h_eq_hyp_6880
  have hb : ConvexMeasureNs1910 n (convexMeasureDef_614 a c) := convex_measure_prop_lem_708 ha hc
  have h_le_hyp_6578 : ∀ m μ, ((convexMeasureDef_614 a c m μ : ℝ≥0) : ℝ) ≤ S := by
    intro m μ
    have h1 := haS m μ
    have h2 : ((c m μ : ℝ≥0) : ℝ) ≤ S := (NNReal.coe_le_coe.2 (hca m μ)).trans h1
    simp only [convexMeasureDef_614, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
    linarith
  have h_eq_hyp_1204 : w.ArtinGaloisNs2378 ω S n (fun _ => ![convexMeasureDef_614 a c, convexMeasureDef_614 a c]) V := by
    refine ⟨hloc, hcard, fun P hP => ⟨?_, ?_, hn P hP, E P, hE P hP⟩⟩
    · intro α
      fin_cases α <;> exact hb
    · intro α m μ
      fin_cases α <;> exact h_le_hyp_6578 m μ
  have h_le_hyp_8702 : 0 ≤ tau_2 S := by unfold tau_2; positivity
  have hτ1 : 3 * tau_2 S ≤ 1 := by
    have : tau_2 S ≤ 1 / 100 := by
      unfold tau_2
      have hi : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
      calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
        _ ≤ 1 / 100 := by simpa using hi
    linarith
  have hx0 : (0 : ℝ) ≤ S⁻¹ := by positivity
  have hx1 : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
  have val_fld_5206 : G⁻¹ ≤ S⁻¹ ^ 9 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans h_step_hyp_57512)
  have h_step_hyp_47216 : S⁻¹ ^ 9 + 1 / 2 * S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 := by
    have h_step_hyp_47814 : S⁻¹ ^ 9 ≤ S⁻¹ ^ 4 := pow_le_pow_of_le_one hx0 (by linarith) (by norm_num)
    have h42 : S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 * (1 / 100) ^ 2 := by
      rw [show S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 by ring]
      gcongr
    nlinarith [pow_nonneg hx0 2]
  have key : ∀ P ∈ ω.S,
      dist (w.zmodZmodDef P z) (w.zmodZmodDef P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.zmodZmodDef P ((1 / 2 : ℝ≥0) • y₂)) ≤ G⁻¹ →
      dist (w.zmodZmodDef P z) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![convexMeasureDef_614 a c, convexMeasureDef_614 a c] (E P)) ≤
        (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by
    intro P hP h_step_hyp_8818
    have h_step_hyp_8564 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
    have h_step_hyp_12922 := hE P hP
    set E₀ := E P 0 with h_step_hyp_40588
    set E₁ := E P 1 with h_step_hyp_23638
    have h_step_hyp_62920 : E P = ![E₀, E₁] := AnalyticZeroFree.ConvexMeasureNs1094.zmod_lt_lem_2 _
    have h_step_hyp_57612 : MatrixLinearNs1134 fun o α => ![E₀, E₁] α o := by rw [← h_step_hyp_62920]; exact h_step_hyp_12922.1
    set β : (ZMod ((P : ℕ) ^ n))ˣ := 1 with h_step_hyp_31898
    have hβ : (β : ZMod ((P : ℕ) ^ n)) = 1 := Units.val_one
    set h_step_hyp_24462 : towerBound → ZMod ((P : ℕ) ^ n) := fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + 1 * E₀ o with h_det_hyp_4
    have d1 : dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![a, c] ![E₀, h_step_hyp_24462]) ≤ f P := by
      rw [AnalyticZeroFree.ConvexMeasureNs1094.zmod_eq_lem_1148 w.combinatoricsGraphDef_32 h_step_hyp_8564 ha hc (fun m μ => hca m μ) h_step_hyp_57612 β 1, ← h_step_hyp_62920]
      exact hfy P hP (E P) h_step_hyp_12922
    set G' : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n) := fun α => convex_measure_eq_lem_1760 g (E P α) with hG'
    have h_step_hyp_9788 : w.CombinatoricsGraphNs150 P n (tau_2 S) G' (fun α => convex_measure_eq_lem_1760 g (V α)) := artin_galois_eq_of_prime_zmod_lem_34 h_step_hyp_12922 hloc g
    have h_eq_hyp_9674 := h_step_hyp_47518 P hP G' h_step_hyp_9788
    set F' : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n) := ![h_step_hyp_24462, fun o => -E₁ o] with hF'
    have h_step_hyp_37688 : MatrixLinearNs1134 fun o α => F' α o := by
      have h1 := h_step_hyp_57612.comp (convex_measure_eq_lem_4216 (AnalyticZeroFree.ConvexMeasureNs1094.zmodZmodDef_152 β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have hvm : ∀ o, convex_measure_eq_lem_1760 g (V 0) o = V 0 o + V 1 o := fun o => congrFun hg0 o
    have h_step_hyp_18476 : ∀ o, convex_measure_eq_lem_1760 g (V 1) o = -V 1 o := fun o => congrFun hg1 o
    have hpr : ∀ α, card_abs_prod_le_lem (fun o => G' α o ≠ F' α o) ≤ 3 * tau_2 S := by
      have abs_sum_le_lem_246 := h_step_hyp_9788.2 0
      have hv1 := h_step_hyp_9788.2 1
      have he0 := h_step_hyp_12922.2 0
      have he1 := h_step_hyp_12922.2 1
      intro α
      fin_cases α
      · have hsub := (ConvexMeasureNs1308.convex_measure_le_lem_1206 (A := fun o => G' 0 o ≠ F' 0 o)
          (B := fun o => G' 0 o ≠ w.matrix_linear_exists_lem_470 P n (convex_measure_eq_lem_1760 g (V 0) o))
          (C := fun o => E P 0 o ≠ w.matrix_linear_exists_lem_470 P n (V 0 o) ∨ E P 1 o ≠ w.matrix_linear_exists_lem_470 P n (V 1 o)) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h2, h3⟩ := hno
            apply ho
            rw [h1, hvm o, map_add]
            simp only [hF', h_det_hyp_4, Matrix.cons_val_zero, hβ]
            linear_combination -h2 - h3).trans (add_le_add le_rfl (ConvexMeasureNs1308.convex_measure_le_lem_1206 fun o ho => ho))
        simp only [Fin.zero_eta, Fin.isValue] at hsub ⊢
        linarith
      · have hsub := (ConvexMeasureNs1308.convex_measure_le_lem_1206 (A := fun o => G' 1 o ≠ F' 1 o)
          (B := fun o => G' 1 o ≠ w.matrix_linear_exists_lem_470 P n (convex_measure_eq_lem_1760 g (V 1) o))
          (C := fun o => E P 1 o ≠ w.matrix_linear_exists_lem_470 P n (V 1 o)) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h3⟩ := hno
            apply ho
            rw [h1, h_step_hyp_18476 o, map_neg]
            simp only [hF', Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
            linear_combination h3)
        simp only [Fin.mk_one, Fin.isValue] at hsub ⊢
        linarith
    have h_step_hyp_35114 : dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![a, c] G') (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![a, c] F') ≤ S⁻¹ ^ 4 := by
      have h_log_le_hyp_12 : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have hM := w.combinatoricsGraphDef_32.log_card_le_of_prime_zmod_lem P hab supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_9788.1 h_step_hyp_37688 (τ' := 3 * tau_2 S) (by linarith) hτ1 hpr
      have hk := convex_measure_le_lem_1186 (τ' := 3 * tau_2 S) (h := (n : ℝ) * Real.log P) hS (by linarith)
        (by linarith) h_log_le_hyp_12 (hn P hP)
      have hκ : 0 ≤ artinGaloisDef_72 (3 * tau_2 S) (n * Real.log P) := Real.sqrt_nonneg _
      have hmul : 4 * S * ((Fintype.card (Fin 2) : ℕ) : ℝ) * artinGaloisDef_72 (3 * tau_2 S) (n * Real.log P) ≤
          4 * S * S * artinGaloisDef_72 (3 * tau_2 S) (n * Real.log P) := by
        have h0 : 0 ≤ 4 * S * artinGaloisDef_72 (3 * tau_2 S) (n * Real.log P) := mul_nonneg (by linarith) hκ
        have h_step_hyp_6958 : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by simp; linarith
        nlinarith
      exact hM.trans (hmul.trans hk)
    have h_step_hyp_9460 : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![a, c] F' = w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![c, a] ![E₀, h_step_hyp_24462] := by
      have hs := AnalyticZeroFree.ConvexMeasureNs1094.zmod_eq_lem_1148 w.combinatoricsGraphDef_32 h_step_hyp_8564 ha hc (fun m μ => hca m μ) h_step_hyp_37688 β 1
      have h_eq_hyp_9734 : (fun o => (β : ZMod ((P : ℕ) ^ n)) * (fun o => -E₁ o) o + 1 * h_step_hyp_24462 o) = E₀ := by
        funext o
        simp only [h_det_hyp_4]
        ring
      rw [h_eq_hyp_9734] at hs
      rw [hF', ← hs, AnalyticZeroFree.ConvexMeasureNs1094.convex_measure_eq_of_zmod_lem_228 w.combinatoricsGraphDef_32 h_step_hyp_8564]
    have d2 : dist (w.zmodZmodDef P y₂) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![c, a] ![E₀, h_step_hyp_24462]) ≤ f₂ P + S⁻¹ ^ 4 := by
      rw [← h_step_hyp_9460]
      exact (dist_triangle _ _ _).trans (add_le_add h_eq_hyp_9674 h_step_hyp_35114)
    have h_step_hyp_32250 : MatrixLinearNs1134 fun o α => ![E₀, h_step_hyp_24462] α o := by
      have h1 := h_step_hyp_57612.comp (convex_measure_eq_lem_4216 (AnalyticZeroFree.ConvexMeasureNs1094.zmodZmodDef_204 β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have h_eq_hyp_8354 := AnalyticZeroFree.ConvexMeasureNs1094.convex_measure_eq_of_zmod_lem_360 w.combinatoricsGraphDef_32 h_step_hyp_8564 ha hc h_step_hyp_32250
    have hT : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![convexMeasureDef_614 a c, convexMeasureDef_614 a c] (E P) =
        w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![convexMeasureDef_614 a c, convexMeasureDef_614 a c] ![E₀, h_step_hyp_24462] := by
      rw [h_step_hyp_62920, AnalyticZeroFree.ConvexMeasureNs1094.zmod_eq_lem_1148 w.combinatoricsGraphDef_32 h_step_hyp_8564 hb hb (fun _ _ => le_rfl) h_step_hyp_57612 β 1]
    rw [hT, ← h_eq_hyp_8354]
    calc dist (w.zmodZmodDef P z) ((1 / 2 : ℝ≥0) • w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![a, c] ![E₀, h_step_hyp_24462] ⊞₂
          (1 / 2 : ℝ≥0) • w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![c, a] ![E₀, h_step_hyp_24462])
        ≤ dist (w.zmodZmodDef P z) (w.zmodZmodDef P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.zmodZmodDef P ((1 / 2 : ℝ≥0) • y₂)) +
          dist (w.zmodZmodDef P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.zmodZmodDef P ((1 / 2 : ℝ≥0) • y₂))
            ((1 / 2 : ℝ≥0) • w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![a, c] ![E₀, h_step_hyp_24462] ⊞₂
              (1 / 2 : ℝ≥0) • w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![c, a] ![E₀, h_step_hyp_24462]) :=
          dist_triangle _ _ _
      _ ≤ G⁻¹ + (dist (w.zmodZmodDef P ((1 / 2 : ℝ≥0) • y)) ((1 / 2 : ℝ≥0) • w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![a, c] ![E₀, h_step_hyp_24462]) +
          dist (w.zmodZmodDef P ((1 / 2 : ℝ≥0) • y₂)) ((1 / 2 : ℝ≥0) • w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![c, a] ![E₀, h_step_hyp_24462])) :=
          add_le_add h_step_hyp_8818 (convex_measure_eq_lem_7224 _ _ _ _)
      _ = G⁻¹ + (1 / 2 * dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![a, c] ![E₀, h_step_hyp_24462]) +
          1 / 2 * dist (w.zmodZmodDef P y₂) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![c, a] ![E₀, h_step_hyp_24462])) := by
          rw [artin_galois_eq_of_prime_lem_72, artin_galois_eq_of_prime_lem_72]
          erw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
          rw [h_le_hyp_1738]
      _ ≤ G⁻¹ + (1 / 2 * f P + 1 / 2 * (f₂ P + S⁻¹ ^ 4)) := by gcongr
      _ ≤ (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by linarith
  have h_le_hyp_2878 : ∀ P, 0 ≤ (f P + f₂ P) / 2 := fun P => by
    have := core_arithmetic_eq_zero_lem_46 P
    have := h_step_hyp_16340 P
    positivity
  have IsSumExistsPred28 : ∑ P ∈ ω.S, ω.w P * ((f P + f₂ P) / 2) ≤ e := by
    have h1 : ∑ P ∈ ω.S, ω.w P * ((f P + f₂ P) / 2) =
        (∑ P ∈ ω.S, ω.w P * f P + ∑ P ∈ ω.S, ω.w P * f₂ P) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [h1]
    linarith
  have h_norm_le_hyp_36 : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + G⁻¹ ≤ S ^ 7 := by
    have h1 : G⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_eq_hyp_3334 : ω.ConvexMeasureNs2124 (S⁻¹ ^ 9) fun P =>
      dist (w.zmodZmodDef P z) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ((fun _ => ![convexMeasureDef_614 a c, convexMeasureDef_614 a c]) P) (E P)) ≤
        (f P + f₂ P) / 2 + S⁻¹ ^ 2 :=
    ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h_norm_sum_le_hyp_2 val_fld_5206 fun P hP h_step_hyp_8818 => key P hP h_step_hyp_8818.1
  have h_mem_hyp_630 : ∀ P ∈ ω.S, w.CombinatoricsGraphNs150 P n (4 * tau_2 S) (E P) V := fun P hP => convex_measure_prop_of_zmod_lem_250 (hE P hP) (by linarith)
  have hfin := w.convex_measure_prop_of_prime_sum_lem_2 hreg h_eq_hyp_1204 hz h_norm_le_hyp_36 E h_mem_hyp_630 h_le_hyp_2878 (by linarith) IsSumExistsPred28 h_eq_hyp_3334
  refine hfin.mono ?_ ?_
  · have h_log_le_hyp_998 : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
    have h_ne_zero_hyp_1368 : 0 ≤ 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1 := by positivity
    have hA : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1 ≤ S ^ 4 := by linarith
    have h1 : 10 * w.artinGaloisDef_1328 ≤ S ^ 2 := by nlinarith
    have h2 : 10 * w.artinGaloisDef_1328 * (1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G ≤ S ^ 2 * S ^ 4 * S := by
      calc 10 * w.artinGaloisDef_1328 * (1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G =
            (10 * w.artinGaloisDef_1328) * ((1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G) := by ring
        _ ≤ S ^ 2 * ((1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg h_ne_zero_hyp_1368 h_log_le_hyp_998)
        _ ≤ S ^ 2 * (S ^ 4 * S) := by
            gcongr
        _ = S ^ 2 * S ^ 4 * S := by ring
    have h4 : S ^ 2 * S ^ 4 * S ≤ S ^ 30 := by
      rw [show S ^ 2 * S ^ 4 * S = S ^ 7 by ring]
      exact pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  · have h1 : 0 ≤ 1 / S := by positivity
    have h2 : (2 : ℝ) / S = 2 * (1 / S) := by ring
    linarith

end ConvexMeasureNs1094
end AnalyticZeroFree.Field.Quantitative
