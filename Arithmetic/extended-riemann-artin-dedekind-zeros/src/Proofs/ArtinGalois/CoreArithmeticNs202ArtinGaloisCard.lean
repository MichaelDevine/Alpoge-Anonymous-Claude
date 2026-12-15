module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisNs408
public import Proofs.CoreArithmetic.CoreArithmeticNs3972CoreArithmeticEq
public import Proofs.ArtinGalois.CoreArithmeticNs3972ArtinGalois1080
public import Proofs.CoreArithmetic.CoreArithmeticNs3972LogLe1122
public import Proofs.ArtinGalois.QuantitativeArtinGalois740
public import Proofs.ArtinGalois.QuantitativeSumLeLog
public import Proofs.ArtinGalois.ArtinGaloisNs318AbsMem8
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ArtinGalois.QuantitativeArtinGaloisLePart17

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs202

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open scoped NNReal

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_of_card_lem_10 (w : CombinatoricsGraphNs232 L) {β : Type} [Fintype β] [DecidableEq β] {σ : β → Type}
    [∀ b, Fintype (σ b)] [∀ b, DecidableEq (σ b)] {sc : CoreArithmeticNs3364} {q : ∀ b, σ b → ℕ}
    [∀ b α, NeZero (q b α)] {a : ∀ b, σ b → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ b α, w.PolynomialRingsNs1196 sc (q b α) (a b α)) {R ε : ℝ} (D : β → ℝ) (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hRT : (Fintype.card β : ℝ) * R ≤ sc.T) (hN : (Fintype.card (Σ b, σ b) : ℝ) ≤ sc.T)
    (prop_fld_2202 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T) (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (matrix_eq_zero_lem_168 : ∀ b, ArtinGaloisNs408 w (J b) R (D b) ε) :
    ArtinGaloisNs408 w (fun p : (Σ b, σ b) => J p.1 p.2) (2 * w.artinGaloisDef_1328 * Fintype.card β * R + 1)
      (∑ b, D b + w.artinGaloisDef_1328 * sc.T ^ 3) (4 * w.artinGaloisDef_1328 * (ε + 1 / sc.T)) := by
  classical
  intro X hX
  have h_le_hyp_13692 : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have hc : (100 : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.hundred
  have hc0 : 0 ≤ w.artinGaloisDef_1328 := by linarith
  obtain ⟨h_det_hyp_82, hXI⟩ := (convex_measure_iff_lem_316 (E := X)).mp hX
  let coreArithmeticDef_1410 : (∀ p : (Σ b, σ b), convexMeasureDef_696 w.D (q p.1 p.2)) ≃ (∀ b, ∀ α : σ b, convexMeasureDef_696 w.D (q b α)) :=
    ⟨fun f b α => f ⟨b, α⟩, fun f p => f p.1 p.2, fun _ => rfl, fun _ => rfl⟩
  let MatrixLinearNs2122 : ∀ b, towerBound → ∀ α : σ b, convexMeasureDef_696 w.D (q b α) := fun b o α => X ⟨b, α⟩ o
  have h_step_hyp_39754 : MatrixLinearNs1134 fun o (b : β) => MatrixLinearNs2122 b o := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX coreArithmeticDef_1410
  obtain ⟨h_step_hyp_57612, h_eq_hyp_6382⟩ := (convex_measure_iff_lem_316 (E := MatrixLinearNs2122)).mp h_step_hyp_39754
  have hD0 : ∀ b, 0 ≤ D b := by
    intro b
    obtain ⟨E, -, -, hE, -⟩ := disjoint_exists_lem_62 (∀ α : σ b, convexMeasureDef_696 w.D (q b α)) ∅
    obtain ⟨y, hy, -⟩ := matrix_eq_zero_lem_168 b (fun α ω => E ω α) hE
    exact le_trans (Ext.sum_le_lem_770 _ hy.fin) hy.ht
  let IsAbelianHeightsLtPred32 : ∀ b, (towerBound → ∀ α : σ b, convexMeasureDef_696 w.D (q b α)) → w.W.M.F := fun b E =>
    w.artinGaloisDef_958 (J b) fun α ω => E ω α
  have h_coeff_hyp_82 : ∀ b, Eqv (IsAbelianHeightsLtPred32 b) := by
    intro b g' E hE
    show g' • core_arithmetic_prop_lem_1546 Finset.univ _ = core_arithmetic_prop_lem_1546 Finset.univ _
    rw [abs_eq_lem_178]
    congr 1
    funext α
    show g' • core_arithmetic_prop_lem_1546 Finset.univ _ = core_arithmetic_prop_lem_1546 Finset.univ _
    rw [abs_eq_lem_178]
    congr 1
    funext τ'
    exact (CombinatoricsGraphNs232.ArtinGaloisNs814.convex_measure_eq_lem_1910 w (J b α τ').toArtinGaloisNs814).eqv g' (fun ω => E ω α)
      (((convex_measure_iff_lem_316 (E := fun α ω => E ω α)).mp hE).1 α)
  have h_ne_zero_hyp_1232 : ∀ b E, MatrixLinearNs1134 E → ConvexMeasureConeNs14 (IsAbelianHeightsLtPred32 b E) := fun b E hE =>
    (CombinatoricsGraphNs232.artin_galois_eq_lem_8628 w (J b) (fun α ω => E ω α)
      fun α => ((convex_measure_iff_lem_316 (E := fun α ω => E ω α)).mp hE).1 α).2.2
  have hreg : w.artinGaloisDef_958 (fun p : (Σ b, σ b) => J p.1 p.2) X = core_arithmetic_prop_lem_1546 Finset.univ fun b => IsAbelianHeightsLtPred32 b (MatrixLinearNs2122 b) := by
    haveI : w.W.IsDense := w.toExt.artin_galois_eq_lem_1964
    have prop_fld_860 := CombinatoricsGraphNs232.artin_galois_eq_lem_8628 w (fun p : (Σ b, σ b) => J p.1 p.2) X h_det_hyp_82
    obtain ⟨MatrixLinearNs650, hK, hmem, -⟩ := convex_measure_mem_lem_294 hXI (x := fun p => w.mvpoly_poly_matrix_eq_lem_62 (J p.1 p.2) (X p))
      fun p => ⟨(prop_fld_860.1 p).2, (prop_fld_860.1 p).1⟩
    exact CoreArithmeticNs3972.core_arithmetic_eq_lem_3968 hK _ hmem
  rcases isEmpty_or_nonempty (Σ b, σ b) with h_le_hyp_2016 | hNe
  ·
    have h0 : w.artinGaloisDef_958 (fun p : (Σ b, σ b) => J p.1 p.2) X = 0 := by
      unfold CombinatoricsGraphNs232.artinGaloisDef_958
      rw [Finset.univ_eq_empty, disjoint_eq_zero_lem_2]
    refine ⟨0, (Ext.IsRat.mvpoly_poly_eq_lem_20 (h := w.toExt)).mono (by positivity)
      (add_nonneg (Finset.sum_nonneg fun b _ => hD0 b) (by positivity)), ?_⟩
    rw [h0, dist_self]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hK1 : (1 : ℝ) ≤ Fintype.card (Σ b, σ b) := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty β := ⟨(Classical.arbitrary (Σ b, σ b)).1⟩
  have h_le_hyp_10344 : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos
  have h_le_hyp_5410 : (Fintype.card β : ℝ) ≤ sc.T := by nlinarith
  set δ : ℝ := 1 / sc.T ^ 2 with h_step_hyp_59250
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [h_step_hyp_59250, div_le_one (by positivity)]; nlinarith
  have h_le_hyp_4968 : (Fintype.card β : ℝ) * δ ≤ 1 / 100 := by
    have e : (Fintype.card β : ℝ) * δ = (Fintype.card β : ℝ) / sc.T * (1 / sc.T) := by
      rw [h_step_hyp_59250]; field_simp
    have h1 : (Fintype.card β : ℝ) / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; exact h_le_hyp_5410
    have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_le_hyp_13692
    rw [e]
    calc (Fintype.card β : ℝ) / sc.T * (1 / sc.T) ≤ 1 * (1 / 100) :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 / 100 := one_mul _
  obtain ⟨g, I, hId, hIn⟩ := h_eq_hyp_6382.disjoint_exists_lem_48
  let CombinatoricsGraphNs270 : ∀ b, towerBound → ∀ α : σ b, convexMeasureDef_696 w.D (q b α) := fun b => convex_measure_eq_lem_1760 g (MatrixLinearNs2122 b)
  have h_step_hyp_11036 : ∀ b, MatrixLinearNs1134 (CombinatoricsGraphNs270 b) := fun b => (h_step_hyp_57612 b).convex_measure_eq_lem_1760 g
  have hy₀ : ∀ b, ∃ y₀, w.IsRat y₀ (w.artinGaloisDef_1328 * R) (D b + w.artinGaloisDef_1328 * R * Real.log (2 * R / δ)) ∧
      dist y₀ (IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b)) ≤ (w.artinGaloisDef_1328 + 1) * (ε * √(Fintype.card (σ b))) + δ ∧ norm_integral_eq_of_measurable_lem (absDef_564 y₀) ≤ δ :=
    fun b => ArtinGaloisNs224.log_exists_lem_30 w (h_ne_zero_hyp_1232 b _ (h_step_hyp_11036 b))
      (matrix_eq_zero_lem_168 b (fun α ω => CombinatoricsGraphNs270 b ω α) (h_step_hyp_11036 b)) hR hδ hδ1
  obtain ⟨y, hyR, h_step_hyp_37684⟩ := CoreArithmeticNs3972.artin_galois_prop_lem_1080 w IsAbelianHeightsLtPred32 h_coeff_hyp_82 h_ne_zero_hyp_1232
    (fun b => D b + w.artinGaloisDef_1328 * R * Real.log (2 * R / δ))
    (fun b => (w.artinGaloisDef_1328 + 1) * (ε * √(Fintype.card (σ b))) + δ) CombinatoricsGraphNs270 h_step_hyp_11036 hy₀ I hIn hId
  set CoreArithmeticNs3162 : ℝ := w.artinGaloisDef_1328 * R + 2 * δ - 2 with h_step_hyp_22100
  have h_step_hyp_29856 : 1 ≤ CoreArithmeticNs3162 := by rw [h_step_hyp_22100]; nlinarith
  have key : ∀ b, ∃ artin_galois_exists_lem_488 : w.W.M.F, w.ConvexMeasureReductionNs2 artin_galois_exists_lem_488 ∧ ConvexMeasureNs1194 artin_galois_exists_lem_488 δ (CoreArithmeticNs3162 + 2) ∧
      w.height_2 artin_galois_exists_lem_488 ≤ D b + w.artinGaloisDef_1328 * R * Real.log (2 * R / δ) ∧ dist artin_galois_exists_lem_488 (y b) ≤ 2 * δ ∧ |artin_galois_exists_lem_488.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ := by
    intro b
    obtain ⟨artin_galois_exists_lem_488, h1, h2, h3, h4, h5⟩ := (hyR b).convex_measure_prop_lem hδ (R' := CoreArithmeticNs3162 + 2) (by rw [h_step_hyp_22100]; linarith)
    exact ⟨artin_galois_exists_lem_488, h1, ⟨h2.1, h2.2.1, h2.2.2⟩, h3, h4, h5⟩
  choose qq hq using key
  set S : ℝ := (Fintype.card β : ℝ) * (CoreArithmeticNs3162 + 2) with h_step_hyp_43226
  have h_step_hyp_26984 := log_le_lem_264 w hδ hδ1 h_step_hyp_29856 (N := Fintype.card β) (S := S) rfl
    (Finset.univ.toList.map qq) (by simp) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨(hq i).1, (hq i).2.1⟩)
  have hsum : ∀ f : w.W.M.F → ℝ, ((Finset.univ.toList.map qq).map f).sum = ∑ b, f (qq b) := fun f => by
    rw [List.map_map]
    exact Finset.sum_map_toList _ _
  have hlen : (Finset.univ.toList.map qq).length = Fintype.card β := by simp
  have hne' : Finset.univ.toList.map qq ≠ [] := by
    simpa using (Finset.univ_nonempty (α := β)).ne_empty
  have hbq : (Finset.univ.toList.map qq).foldr (· ⊞₂ ·) 0 = core_arithmetic_prop_lem_1546 Finset.univ qq := rfl
  rw [hbq, hlen] at h_step_hyp_26984
  obtain ⟨hfin, h_log_eq_hyp_4, h_step_hyp_18562⟩ := h_step_hyp_26984
  have hm := h_log_eq_hyp_4 hne'
  have hr : MatrixLinearNs370.ConvexMeasureExactNs (core_arithmetic_prop_lem_1546 Finset.univ qq) S := ⟨hm.2.1, hm.2.2⟩
  have h_eq_hyp_8354 : |(core_arithmetic_prop_lem_1546 Finset.univ qq).integrable_integral_eq_of_tendsto_lem| ≤ 2 * Fintype.card β * δ := by
    rw [show (core_arithmetic_prop_lem_1546 Finset.univ qq).integrable_integral_eq_of_tendsto_lem = ∑ b, (qq b).integrable_integral_eq_of_tendsto_lem from artin_galois_eq_zero_lem_582 (h := w.toConvexMeasureReductionNs) _ _]
    calc |∑ b, (qq b).integrable_integral_eq_of_tendsto_lem| ≤ ∑ b, |(qq b).integrable_integral_eq_of_tendsto_lem| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : β, 2 * δ := Finset.sum_le_sum fun b _ => (hq b).2.2.2.2
      _ = 2 * Fintype.card β * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  let h_step_hyp_23374 : w.ConvexMeasureNs := ⟨∅, fun _ => Chain2.o, fun p => (w.norm_iff_lem p).convex_measure_eq_zero_lem_570⟩
  have h_lt_hyp_968 : ∀ z : w.W.M.F, w.logSumDef_14 h_step_hyp_23374 z = w.height_2 z := fun z => by simp [ConvexMeasureReductionNs.logSumDef_14, h_step_hyp_23374]
  have h_eq_hyp_7622 : w.height_2 (core_arithmetic_prop_lem_1546 Finset.univ qq) ≤ ∑ b, D b +
      Fintype.card β * (w.artinGaloisDef_1328 * R * Real.log (2 * R / δ)) +
      Fintype.card β * (w.artinGaloisDef_1328 * S * Real.log (2 * S / δ)) := by
    have h := h_step_hyp_18562 h_step_hyp_23374
    rw [hsum] at h
    simp only [h_lt_hyp_968] at h
    have h2 : ∑ b, w.height_2 (qq b) ≤ ∑ b, (D b + w.artinGaloisDef_1328 * R * Real.log (2 * R / δ)) :=
      Finset.sum_le_sum fun b _ => (hq b).2.2.1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    linarith
  have hS' : S = Fintype.card β * (w.artinGaloisDef_1328 * R + 2 * δ) := by rw [h_step_hyp_43226, h_step_hyp_22100]; ring
  have h_step_hyp_4630 := CoreArithmeticNs3972.log_le_lem_1122 h_le_hyp_13692 hc prop_fld_2202 hR h_le_hyp_10344 hRT h_step_hyp_59250 hS'
  have core_arithmetic_eq_lem_15176 := Ext.IsRat.matrix_linear_eq_lem_3254 hfin hr
  refine ⟨g⁻¹ • (core_arithmetic_prop_lem_1546 Finset.univ qq).matrix_linear_eq_lem_3254, CombinatoricsGraphNs232.IsRat.g w (core_arithmetic_eq_lem_15176.mono ?_ ?_) g⁻¹, ?_⟩
  ·
    have h1 : S ≤ w.artinGaloisDef_1328 * Fintype.card β * R + 2 * Fintype.card β * δ := by rw [hS']; ring_nf; rfl
    have h2 : 0 ≤ w.artinGaloisDef_1328 * Fintype.card β * R := by positivity
    linarith
  · linarith
  · have hB : g • core_arithmetic_prop_lem_1546 Finset.univ (fun b => IsAbelianHeightsLtPred32 b (MatrixLinearNs2122 b)) = core_arithmetic_prop_lem_1546 Finset.univ fun b => IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b) := by
      rw [abs_eq_lem_178]
      congr 1
      funext b
      exact h_coeff_hyp_82 b g (MatrixLinearNs2122 b) (h_step_hyp_57612 b)
    rw [hreg, ← _root_.dist_smul g, smul_inv_smul, hB]
    have h_step_hyp_36240 : dist (core_arithmetic_prop_lem_1546 Finset.univ qq) (core_arithmetic_prop_lem_1546 Finset.univ y) ≤ 2 * Fintype.card β * δ := by
      calc dist (core_arithmetic_prop_lem_1546 Finset.univ qq) (core_arithmetic_prop_lem_1546 Finset.univ y) ≤ ∑ b, dist (qq b) (y b) := sum_le_lem_206 _ _ _
        _ ≤ ∑ _b : β, 2 * δ := Finset.sum_le_sum fun b _ => (hq b).2.2.2.1
        _ = 2 * Fintype.card β * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have h_mem_hyp_3636 : dist (core_arithmetic_prop_lem_1546 Finset.univ qq).matrix_linear_eq_lem_3254 (core_arithmetic_prop_lem_1546 Finset.univ fun b => IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b)) ≤
        √(∑ b, ((w.artinGaloisDef_1328 + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2) + Fintype.card β * δ +
          4 * Fintype.card β * δ := by
      have h1 := dist_triangle (core_arithmetic_prop_lem_1546 Finset.univ qq).matrix_linear_eq_lem_3254 (core_arithmetic_prop_lem_1546 Finset.univ qq)
        (core_arithmetic_prop_lem_1546 Finset.univ fun b => IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b))
      have h2 := dist_triangle (core_arithmetic_prop_lem_1546 Finset.univ qq) (core_arithmetic_prop_lem_1546 Finset.univ y)
        (core_arithmetic_prop_lem_1546 Finset.univ fun b => IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b))
      have h3 : dist (core_arithmetic_prop_lem_1546 Finset.univ qq).matrix_linear_eq_lem_3254 (core_arithmetic_prop_lem_1546 Finset.univ qq) = |(core_arithmetic_prop_lem_1546 Finset.univ qq).integrable_integral_eq_of_tendsto_lem| :=
        abs_sum_mem_lem_52 (h := w.toConvexMeasureReductionNs) _
      linarith
    have hsq : ∑ b, ((w.artinGaloisDef_1328 + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2 ≤
        2 * (w.artinGaloisDef_1328 + 1) ^ 2 * ε ^ 2 * Fintype.card (Σ b, σ b) + 2 * Fintype.card β * δ ^ 2 := by
      have matrix_linear_le_lem_796 : ∀ b, ((w.artinGaloisDef_1328 + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2 ≤
          2 * (w.artinGaloisDef_1328 + 1) ^ 2 * ε ^ 2 * Fintype.card (σ b) + 2 * δ ^ 2 := by
        intro b
        have hs : √(Fintype.card (σ b) : ℝ) ^ 2 = Fintype.card (σ b) := Real.sq_sqrt (Nat.cast_nonneg _)
        have e : ((w.artinGaloisDef_1328 + 1) * (ε * √(Fintype.card (σ b)))) ^ 2 =
            (w.artinGaloisDef_1328 + 1) ^ 2 * ε ^ 2 * √(Fintype.card (σ b) : ℝ) ^ 2 := by ring
        rw [hs] at e
        nlinarith [sq_nonneg ((w.artinGaloisDef_1328 + 1) * (ε * √(Fintype.card (σ b))) - δ)]
      calc ∑ b, ((w.artinGaloisDef_1328 + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2
          ≤ ∑ b, (2 * (w.artinGaloisDef_1328 + 1) ^ 2 * ε ^ 2 * Fintype.card (σ b) + 2 * δ ^ 2) :=
            Finset.sum_le_sum fun b _ => matrix_linear_le_lem_796 b
        _ = 2 * (w.artinGaloisDef_1328 + 1) ^ 2 * ε ^ 2 * Fintype.card (Σ b, σ b) + 2 * Fintype.card β * δ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.card_sigma, Nat.cast_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    have h_sum_hyp_8 := CoreArithmeticNs3972.core_arithmetic_le_lem_4430 h_le_hyp_13692 hc hε hK1 (Nat.cast_nonneg _) h_le_hyp_5410 h_step_hyp_59250
      (Finset.sum_nonneg fun b _ => sq_nonneg _) hsq
    linarith

end ArtinDedekindLSeries.CoreArithmeticNs202
