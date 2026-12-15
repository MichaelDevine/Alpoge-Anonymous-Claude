module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs2076
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart45
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart26
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ExpMem20
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618


@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs596
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {convexMeasureDef_462 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → WittSubspaceNs8 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.ConvexMeasureNs1206 sc convexMeasureDef_462 (q α) (S α).convex_measure_eq_lem_2594}
  {p : CoreArithmeticNs226 L} {s : σ → ℝ} {cS : ℕ}

theorem combinatorics_graph_le_lem_520 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x y : X) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have h := convex_measure_eq_lem_7224 x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem artin_galois_le_of_card_lem_22 (w : CombinatoricsGraphNs232 L) {x z : ℝ} (hx : 0 ≤ x) (h : (Fintype.card w.D : ℝ) * x ≤ z) :
    x ≤ z := by
  have h1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  nlinarith


theorem log_le_lem_1428 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS) (α : σ) : 1 ≤ Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_26740 : (1 : ℝ) ≤ ST.h := (one_le_pow₀ (by linarith)).trans ST.prop_fld_1688
  have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
  have val_fld_5644 : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
  have h_eq_hyp_2530 : (100 : ℝ) ≤ sc.T ^ 41 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hq : (100 : ℝ) ≤ q α := by
    have := ST.prop_fld_600 α
    have mvpoly_poly_tot_deg_le_lem_206 : (1 : ℝ) * 1 * 1 * 100 ≤ sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by gcongr
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem log_le_lem_680 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS) (hf : ∀ α i, (S α).f i ≤ sc.n)
    (hs0 : ∀ α, 0 ≤ s α) (α : σ) (k : ℕ) :
    sumIntegralDef ST.val_fld_3164.n (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
        (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) + 100 * ST.val_fld_3164.e * ST.val_fld_3164.T ≤
      2 * Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hspec := convex_measure_le_of_prime_lem_16 sc.n g p.1.P (S α) (hi α) (hf α) (hs0 α) le_rfl k
  have hn : ST.val_fld_3164.n = sc.n := ST.val_fld_3396.2.1
  have hg : sumIntegralDef ST.val_fld_3164.n (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
      (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ≤ Real.log (q α) := by
    calc _ ≤ ST.val_fld_3164.n * (g.K * g.η) := convex_measure_le_of_measurable_lem_44 hspec.2.1 hspec.2.2 hspec.1.1
      _ ≤ Real.log (q α) := by rw [hn, ← mul_assoc]; exact ST.log_le_fld_22 α
  have he : 100 * ST.val_fld_3164.e * ST.val_fld_3164.T ≤ 1 := by
    rw [ST.e'', ST.val_fld_3396.2.2.2.2]
    have val_fld_5644 : 200 * sc.T ≤ sc.T ^ 30 := by
      have h3 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 200 ≤ sc.T ^ 2 := by nlinarith
      have h4 : 200 * sc.T ≤ sc.T ^ 2 * sc.T := by nlinarith
      have h5 : sc.T ^ 2 * sc.T = sc.T ^ 3 := by ring
      linarith
    have hpos : 0 < sc.T ^ 30 := by positivity
    rw [show 100 * (sc.T ^ 30)⁻¹ * (2 * sc.T) = 200 * sc.T / sc.T ^ 30 by field_simp; ring,
      div_le_one hpos]
    exact val_fld_5644
  have := log_le_lem_1428 ST α
  linarith

theorem card_le_lem_628 (w : CombinatoricsGraphNs232 L) {sc₁ : CoreArithmeticNs3364} {qq : σ → ℕ} [∀ α, NeZero (qq α)]
    {a : σ → ℕ → ℝ → ℝ≥0} (CombinatoricsGraphNs80 : ∀ α, w.ConvexMeasureNs1206 sc₁ convexMeasureDef_462 (qq α) (a α)) {s' : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s' α ≤ s₀) {z : ℝ} (hg : ∀ α, sumIntegralDef sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T ≤ 2 * z)
    (Y : ∀ α, towerBound → convexMeasureDef_696 w.D (qq α)) (hY : MatrixLinearNs1134 fun ω α => Y α ω) :
    norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 CombinatoricsGraphNs80 s' Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hsq := CombinatoricsGraphNs232.sum_le_of_zmod_lem_24 w CombinatoricsGraphNs80 hs hY
  have hsum : ∑ α, (sumIntegralDef sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ 2 * Fintype.card σ * z := by
    calc ∑ α, (sumIntegralDef sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ ∑ _α : σ, 2 * z :=
          Finset.sum_le_sum fun α _ => hg α
      _ = 2 * Fintype.card σ * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 CombinatoricsGraphNs80 s' Y) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) :=
    hsq.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  calc norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 CombinatoricsGraphNs80 s' Y) = √(norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 CombinatoricsGraphNs80 s' Y) ^ 2) := (Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

theorem card_le_of_log_lem_8 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) {G : towerBound → ST.CoreArithmeticNs2822} (hG : Loc G) :
    norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W G) ≤ 2 * √(Fintype.card σ * z) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hpos : ∀ α, (0 : ℝ) < (ST.val_fld_1148 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) := fun α => by
    have h_le_hyp_6554 : (0 : ℝ) < ST.val_fld_1148 α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have infPlaceFinPlaceDiscrDef : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hD0 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  have hloc : ∀ α, Real.log ((ST.val_fld_1148 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) ≤
      4 * Real.log (q α) := by
    intro α
    have h_lt_hyp_1052 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    have h_eq_hyp_2530 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have val_fld_5644 : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
    have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
    have infPlaceFinPlaceDiscrDef : (0 : ℝ) ≤ ST.h := Nat.cast_nonneg _
    have h_le_hyp_6554 : (0 : ℝ) ≤ ST.val_fld_1148 α := Nat.cast_nonneg _
    have h_mem_hyp_3974 : (ST.val_fld_1148 α : ℝ) ≤ q α := by nlinarith [ST.prop_fld_2316 α]
    have h_diff_hyp_40 : (ST.h : ℝ) * ST.D α ≤ q α := by
      have := ST.prop_fld_600 α
      have hx : 0 ≤ (ST.h : ℝ) * ST.D α := by positivity
      have h1 : (ST.h : ℝ) * ST.D α ≤ sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by
        calc (ST.h : ℝ) * ST.D α = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by ring
          _ ≤ sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
          _ = _ := by ring
      linarith
    have hh : (ST.h : ℝ) ≤ q α := by nlinarith
    have hle : (ST.val_fld_1148 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ (q α : ℝ) ^ 4 := by
      calc (ST.val_fld_1148 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ q α * ((q α : ℝ) ^ 2 * q α) := by
            gcongr
        _ = (q α : ℝ) ^ 4 := by ring
    calc _ ≤ Real.log ((q α : ℝ) ^ 4) := Real.log_le_log (hpos α) hle
      _ = 4 * Real.log (q α) := by rw [Real.log_pow]; norm_num
  have hcard : (Fintype.card ST.CoreArithmeticNs2822 : ℝ) =
      ∏ α, ((ST.val_fld_1148 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) ^ Fintype.card w.D := by
    simp only [ArtinGaloisNs2076.CoreArithmeticNs2822, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, mul_pow, Finset.prod_mul_distrib]
    push_cast
    ring
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hH : H G ≤ 4 * (Fintype.card σ * z) := by
    calc H G ≤ Real.log (Fintype.card ST.CoreArithmeticNs2822) := log_card_sum_le_lem_20 hG
      _ = ∑ α, (Fintype.card w.D : ℝ) * Real.log ((ST.val_fld_1148 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) := by
          rw [hcard, Real.log_prod fun α _ => (pow_pos (hpos α) _).ne']
          simp [Real.log_pow]
      _ ≤ ∑ _α : σ, 4 * z := Finset.sum_le_sum fun α _ => by nlinarith [hq α, hloc α]
      _ = 4 * (Fintype.card σ * z) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W G) ^ 2 ≤ 4 * (Fintype.card σ * z) := by rw [convex_measure_eq_lem_5852 hG]; exact hH
  calc norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W G) = √(norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W G) ^ 2) := (Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)).symm
    _ ≤ √(4 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = 2 * √(Fintype.card σ * z) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem artin_galois_prop_of_log_card_lem_10 (w : CombinatoricsGraphNs232 L) {z : ℝ} {h_eq_hyp_460 : σ → Type} [∀ α, Fintype (h_eq_hyp_460 α)]
    [∀ α, Nonempty (h_eq_hyp_460 α)] [∀ α, DecidableEq (h_eq_hyp_460 α)] (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z)
    (core_arithmetic_eq_lem_15176 : ∀ α, Real.log (Fintype.card (h_eq_hyp_460 α)) ≤ z) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀)
    {Γ : σ → Type} (F : ∀ α, convexMeasureDef_696 w.D (q α) × h_eq_hyp_460 α → Γ α) (X : towerBound → ∀ α, convexMeasureDef_696 w.D (q α))
    (Rx : towerBound → ∀ α, h_eq_hyp_460 α) (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Rx)) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun α => s' α • IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω => F α (X ω α, Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) := by
  let Z : ∀ α, towerBound → convexMeasureDef_696 w.D (q α) × h_eq_hyp_460 α := fun α ω => (X ω α, Rx ω α)
  let e : ((∀ α, convexMeasureDef_696 w.D (q α)) × (∀ α, h_eq_hyp_460 α)) ≃ (∀ α, convexMeasureDef_696 w.D (q α) × h_eq_hyp_460 α) :=
    { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h_step_hyp_21332 : MatrixLinearNs1134 fun ω α => Z α ω := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e
  have hI : CombinatoricsGraphNs454 Z := (convex_measure_iff_lem_316.mp h_step_hyp_21332).2
  have hL : ∀ α, Loc (Z α) := fun α => ((convex_measure_iff_lem_316.mp h_step_hyp_21332).1 α).1
  have h_eq_hyp_9734 : ∀ α, IsConvexMeasureEqPred184 (fun ω => F α (X ω α, Rx ω α)) (Z α) := fun α ω ω' h => by
    simp only [Z] at h
    dsimp only
    rw [h]
  have h_step_hyp_57816 : ∀ α, Loc (fun ω => F α (X ω α, Rx ω α)) := fun α => Loc.convex_measure_eq_lem_7476 (hL α) (h_eq_hyp_9734 α)
  have hC := w.toConvexMeasureReductionNs.toExt.convex_measure_prop_lem_88
  have hc : ∀ α, ConvexMeasureConeNs14 (s' α • IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω => F α (X ω α, Rx ω α))) ∧
      ConvexMeasureConeNs2 (Z α) (s' α • IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω => F α (X ω α, Rx ω α))) := fun α =>
    ⟨hC.2.2 _ _ (convex_measure_eq_lem_3042 (h_step_hyp_57816 α)), (closed_abs_eq_lem_2 _).1.smul _ _ ((convex_measure_eq_lem_6708 (h_step_hyp_57816 α)).mono (h_eq_hyp_9734 α))⟩
  obtain ⟨-, hn, -⟩ := IsMvpolyPolyEqPred34 (h := w.toConvexMeasureReductionNs) hI hc hc
  have hper : ∀ α, norm_integral_eq_of_measurable_lem (s' α • IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * z) := by
    intro α
    have h_le_hyp_1782 : H (fun ω => F α (X ω α, Rx ω α)) ≤ H (Z α) := log_card_sum_le_lem_82 (hL α) (h_eq_hyp_9734 α)
    have h_step_hyp_49376 : H (Z α) ≤ Real.log (Fintype.card (convexMeasureDef_696 w.D (q α) × h_eq_hyp_460 α)) := log_card_sum_le_lem_20 (hL α)
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have abs_sum_le_lem_246 : (0 : ℝ) < Fintype.card (h_eq_hyp_460 α) := by exact_mod_cast Fintype.card_pos
    have norm_le_lem_26 : Real.log (Fintype.card (convexMeasureDef_696 w.D (q α) × h_eq_hyp_460 α)) =
        (Fintype.card w.D : ℝ) * Real.log (q α) + Real.log (Fintype.card (h_eq_hyp_460 α)) := by
      rw [Fintype.card_prod, w.card_le_lem_32, Nat.cast_mul, Nat.cast_pow,
        Real.log_mul (pow_pos polynomial_rings_eq_lem_1442 _).ne' abs_sum_le_lem_246.ne', Real.log_pow]
    have hs1 : (s' α : ℝ) ≤ s₀ := by exact_mod_cast hs α
    have det_eq_lem_132 : (s' α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ (s' α).2 hs1 2
    have h_step_hyp_24646 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ 2 * z := by
      rw [convex_measure_eq_lem_5852 (h_step_hyp_57816 α)]; linarith [hq α, core_arithmetic_eq_lem_15176 α]
    rw [convex_measure_eq_lem_6884, mul_pow]
    have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 := sq_nonneg _
    calc (s' α : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2
        ≤ (s₀ : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 :=
          mul_le_mul_of_nonneg_right det_eq_lem_132 h0
      _ ≤ (s₀ : ℝ) ^ 2 * (2 * z) := mul_le_mul_of_nonneg_left h_step_hyp_24646 (sq_nonneg _)
  have h2 : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun α => s' α • IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤
      (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) := by
    rw [hn]
    calc _ ≤ ∑ _α : σ, (s₀ : ℝ) ^ 2 * (2 * z) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ = √(norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun α => s' α • IsMvpolyPolyIdealEqZeroPred12 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2) :=
        (Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs596
