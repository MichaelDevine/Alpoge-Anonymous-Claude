module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinGaloisNs596

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {convexMeasureDef_462 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → WittSubspaceNs8 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.ConvexMeasureNs1206 sc convexMeasureDef_462 (q α) (S α).convex_measure_eq_lem_2594}
  {p : CoreArithmeticNs226 L} {s : σ → ℝ} {cS : ℕ}

def IsArtinGaloisPropPred10 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS) (V₀ : towerBound → ∀ _ : σ, convexMeasureDef_696 w.D (ST.h ^ 2))
    (H : towerBound → ∀ _ : σ, convexMeasureDef_696 w.D ST.h) (Lt : towerBound → ∀ α, convexMeasureDef_696 w.D (ST.D α)) :
    towerBound → ∀ α, convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2) :=
  fun ω α j => (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α + (Lt ω α j).val : ℕ) :
    ZMod (ST.D α * ST.h ^ 2))

def artinGaloisDef_1214 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS) (s₀ : ℝ≥0) (G : towerBound → ST.CoreArithmeticNs2822) : w.W.M.F :=
  (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂
      w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal)
        (fun α ω => IsArtinGaloisPropPred10 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α)) ⊞₂
    s₀ • IsMvpolyPolyIdealEqZeroPred12 w.W G

def artinGaloisDef_178 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS) : ℝ :=
  coreArithmeticDef_620 (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.val_fld_3164.τ) ST.val_fld_3164.T

private theorem convex_measure_eq_of_zmod_lem_488 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS) {G : towerBound → ST.CoreArithmeticNs2822} (hG : MatrixLinearNs1134 G) :
    (MatrixLinearNs1134 fun ω α => (G ω).1 α) ∧
      MatrixLinearNs1134 fun ω α => IsArtinGaloisPropPred10 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α := by
  let f : ST.CoreArithmeticNs2822 →
      (∀ α, convexMeasureDef_696 w.D (ST.val_fld_1148 α)) × ((∀ α, convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2)) × (∀ _ : σ, convexMeasureDef_696 w.D ST.h)) :=
    fun p => (p.1, fun α j => (((p.2.1 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α +
      (p.2.2.2 α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)), p.2.2.1)
  have hfb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hu, hy, h_step_hyp_32114⟩ := he
      subst hu h_step_hyp_32114
      have key : ∀ α j, v α j = v' α j ∧ l α j = l' α j := by
        intro α j
        have e1 := congrFun (congrFun hy α) j
        have hD : 0 < ST.D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have hlt : ∀ (a : ZMod (ST.h ^ 2)) (b : ZMod (ST.D α)), a.val * ST.D α + b.val < ST.D α * ST.h ^ 2 := by
          intro a b
          have h1 : (a.val + 1) * ST.D α ≤ ST.h ^ 2 * ST.D α := Nat.mul_le_mul_right _ a.val_lt
          have h2 := b.val_lt
          nlinarith
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at e1
        have log_height_le_lem_26 := congrArg (· / ST.D α) e1
        have absDef_164 := congrArg (· % ST.D α) e1
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l α j).val_lt, zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l' α j).val_lt, zero_add] at log_height_le_lem_26
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l α j).val_lt,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l' α j).val_lt] at absDef_164
        have core_arithmetic_eq_lem_15176 := ZMod.val_injective _ log_height_le_lem_26
        exact ⟨add_right_cancel core_arithmetic_eq_lem_15176, ZMod.val_injective _ absDef_164⟩
      exact Prod.ext rfl (Prod.ext (funext fun α => funext fun j => (key α j).1)
        (Prod.ext rfl (funext fun α => funext fun j => (key α j).2)))
    · simp only [ArtinGaloisNs2076.CoreArithmeticNs2822, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
        Finset.card_univ, mul_pow, Finset.prod_mul_distrib]
      ring
  have hf := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hG (Equiv.ofBijective f hfb)
  exact ⟨CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hf, CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hf)⟩

theorem artin_galois_prop_lem_1414 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS) (s₀ : ℝ≥0) :
    Eqv (artinGaloisDef_1214 ST s₀) ∧ ∀ G : towerBound → ST.CoreArithmeticNs2822, MatrixLinearNs1134 G → ConvexMeasureConeNs14 (artinGaloisDef_1214 ST s₀ G) ∧ ConvexMeasureConeNs2 G (artinGaloisDef_1214 ST s₀ G) := by
  refine ⟨fun matrixLinearDef_1292 G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨hu, hy⟩ := convex_measure_eq_of_zmod_lem_488 ST hG
    have e1 := CombinatoricsGraphNs232.zmod_eq_lem_346 w ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) matrixLinearDef_1292 (fun ω α => (G ω).1 α) hu
    have e2 := CombinatoricsGraphNs232.zmod_eq_lem_346 w ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) matrixLinearDef_1292
      (fun ω α => IsArtinGaloisPropPred10 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
    simp only at e1 e2
    unfold artinGaloisDef_1214
    rw [convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, smul_comm matrixLinearDef_1292 s₀, convex_measure_eq_lem_5350 matrixLinearDef_1292 hG.1, e1, e2]
    rfl
  · obtain ⟨hu, hy⟩ := convex_measure_eq_of_zmod_lem_488 ST hG
    have hC := w.toConvexMeasureReductionNs.toExt.convex_measure_prop_lem_88
    refine ⟨?_, ?_⟩
    · unfold artinGaloisDef_1214
      exact hC.2.1 _ _ (hC.2.1 _ _ (CombinatoricsGraphNs232.combinatorics_graph_eq_zero_of_zmod_lem_8 w _ _ hu) (CombinatoricsGraphNs232.combinatorics_graph_eq_zero_of_zmod_lem_8 w _ _ hy))
        (hC.2.2 _ _ (convex_measure_eq_lem_3042 hG.1))
    · unfold artinGaloisDef_1214
      have h1 : ConvexMeasureConeNs2 G (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) fun α ω => (G ω).1 α) :=
        (CombinatoricsGraphNs232.combinatorics_graph_eq_of_zmod_lem_94 w ST.CoreArithmeticNs896 _ hu).mono fun ω ω' h => by simp only [h]
      have h2 : ConvexMeasureConeNs2 G (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) fun α ω =>
          IsArtinGaloisPropPred10 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) :=
        (CombinatoricsGraphNs232.combinatorics_graph_eq_of_zmod_lem_94 w ST.CoreArithmeticNs684 _ hy).mono fun ω ω' h => by funext α j; simp only [IsArtinGaloisPropPred10, h]
      have h3 : ConvexMeasureConeNs2 G (s₀ • IsMvpolyPolyIdealEqZeroPred12 w.W G) := (closed_abs_eq_lem_2 G).1.smul _ _ (convex_measure_eq_lem_6708 hG.1)
      exact (closed_abs_eq_lem_2 G).1.box _ ((closed_abs_eq_lem_2 G).1.box _ h1 _ h2) _ h3

theorem artin_galois_prop_of_log_card_lem_4 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS)
    (h_step_hyp_30200 : ∀ α, (S α).Below (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_eq_hyp_9780 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (hX : MatrixLinearNs1134 fun ω α => X α ω) :
    norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J X) ≤ 3 * sc.T := by
  have hI : CombinatoricsGraphNs454 X := (convex_measure_iff_lem_316.mp hX).2
  have hc : ∀ α, ConvexMeasureConeNs14 ((J α).Y (X α)) ∧ ConvexMeasureConeNs2 (X α) ((J α).Y (X α)) := fun α =>
    ⟨(J α).coreArithmeticDef_824 (X α) ((convex_measure_iff_lem_316.mp hX).1 α), (J α).fix (X α) ((convex_measure_iff_lem_316.mp hX).1 α)⟩
  obtain ⟨-, hn, -⟩ := IsMvpolyPolyEqPred34 (h := w.toConvexMeasureReductionNs) hI hc hc
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hsq : norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J X) ^ 2 ≤ (3 * sc.T) ^ 2 := by
    unfold CombinatoricsGraphNs232.IsZmodEqPred2
    rw [hn]
    calc ∑ α, norm_integral_eq_of_measurable_lem ((J α).Y (X α)) ^ 2 ≤ ∑ _α : σ, 4 * sc.T := by
          refine Finset.sum_le_sum fun α _ => ?_
          have h := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_2132 w (J α) ((convex_measure_iff_lem_316.mp hX).1 α)
          have h0 := convex_measure_eq_zero_lem_728 ((J α).Y (X α))
          have h4 : (2 * √sc.T) ^ 2 = 4 * sc.T := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
          nlinarith
      _ = Fintype.card σ * (4 * sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (4 * sc.T) := by gcongr
      _ ≤ (3 * sc.T) ^ 2 := by nlinarith
  have h0 := convex_measure_eq_zero_lem_728 (w.IsZmodEqPred2 J X)
  nlinarith

theorem artin_galois_prop_of_log_card_lem_30 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS)
    (h_step_hyp_30200 : ∀ α, (S α).Below (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_eq_hyp_9780 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (U : ∀ α, towerBound → convexMeasureDef_696 w.D (ST.val_fld_1148 α)) (hU : MatrixLinearNs1134 fun ω α => U α ω)
    (Y : ∀ α, towerBound → convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2)) (hY : MatrixLinearNs1134 fun ω α => Y α ω) :
    norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) U) ≤ s₀ * √(2 * Fintype.card σ * z) ∧
      norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hβ := g.val_fld_5168
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | ⟨h1, -⟩
    · rw [h]
    · exact le_trans (by positivity) h1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hqz : ∀ α, Real.log (q α) ≤ z := fun α =>
    artin_galois_le_of_card_lem_22 w (by linarith [log_le_lem_1428 ST α]) (hq α)
  have hg : ∀ α (k : ℕ), sumIntegralDef ST.val_fld_3164.n (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
      (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) + 100 * ST.val_fld_3164.e * ST.val_fld_3164.T ≤ 2 * z :=
    fun α k => (log_le_lem_680 ST hf hs0 α k).trans (by linarith [hqz α])
  exact ⟨card_le_lem_628 w ST.CoreArithmeticNs896 hs' (fun α => hg α 0) U hU, card_le_lem_628 w ST.CoreArithmeticNs684 hs' (fun α => hg α 1) Y hY⟩

theorem artin_galois_prop_of_ideal_log_lem (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS)
    (h_step_hyp_30200 : ∀ α, (S α).Below (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_eq_hyp_9780 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (h_step_hyp_14296 : ∀ α, 1 ≤ Ω α) {h_eq_hyp_460 : σ → Type} [∀ α, Fintype (h_eq_hyp_460 α)]
    [∀ α, Nonempty (h_eq_hyp_460 α)] [∀ α, DecidableEq (h_eq_hyp_460 α)] (core_arithmetic_eq_lem_15176 : ∀ α, Real.log (Fintype.card (h_eq_hyp_460 α)) ≤ z)
    (X : towerBound → ∀ α, convexMeasureDef_696 w.D (q α)) (Rx : towerBound → ∀ α, h_eq_hyp_460 α) (G : towerBound → ST.CoreArithmeticNs2822)
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) G)) :
    norm_integral_eq_of_measurable_lem ((core_arithmetic_prop_lem_1546 Finset.univ fun α => (s α).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W
              (fun ω => (Ideal.Quotient.mk 𝔫 (w.artinGaloisDef_1058 convexMeasureDef_462 (fun o => X o α) ω), injDef_126 (Ω α) (X ω α), Rx ω α))) ⊞₂
            artinGaloisDef_1214 ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) ∧
      norm_integral_eq_of_measurable_lem (artinGaloisDef_1214 ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) := by
  have hG : MatrixLinearNs1134 G := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hU
  have hXR : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Rx) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hU
  obtain ⟨hu, hy⟩ := convex_measure_eq_of_zmod_lem_488 ST hG
  obtain ⟨ha, hb⟩ := artin_galois_prop_of_log_card_lem_30 ST h_step_hyp_30200 hf hP hσ hs hs₀ h_eq_hyp_9780 hq hz (fun α ω => (G ω).1 α) hu
    (fun α ω => IsArtinGaloisPropPred10 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
  have hF := card_le_of_log_lem_8 ST hq hG.1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hB : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun α => (s α).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W
      (fun ω => (Ideal.Quotient.mk 𝔫 (w.artinGaloisDef_1058 convexMeasureDef_462 (fun o => X o α) ω), injDef_126 (Ω α) (X ω α), Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) :=
    artin_galois_prop_of_log_card_lem_10 w hq core_arithmetic_eq_lem_15176 hs'
      (fun α pr => (Ideal.Quotient.mk 𝔫 (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) pr.1), injDef_126 (Ω α) pr.1, pr.2)) X Rx hXR
  have hr0 : 0 ≤ √(Fintype.card σ * z) := Real.sqrt_nonneg _
  have h2 : √(2 * Fintype.card σ * z) = √2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num)]
  have h_step_hyp_56404 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h_le_hyp_10484 : (0 : ℝ) ≤ s₀ := s₀.2
  have hk : (s₀ : ℝ) * √2 * √(Fintype.card σ * z) ≤ (s₀ : ℝ) * (3 / 2) * √(Fintype.card σ * z) := by
    gcongr
  have hR : norm_integral_eq_of_measurable_lem (artinGaloisDef_1214 ST s₀ G) ≤ 4 * s₀ * √(Fintype.card σ * z) + 2 * s₀ * √(Fintype.card σ * z) := by
    unfold artinGaloisDef_1214
    have e1 := combinatorics_graph_le_lem_520
      (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂ w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal)
        (fun α ω => IsArtinGaloisPropPred10 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
      (s₀ • IsMvpolyPolyIdealEqZeroPred12 w.W G)
    have e2 := combinatorics_graph_le_lem_520 (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α))
      (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal)
        (fun α ω => IsArtinGaloisPropPred10 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
    rw [convex_measure_eq_lem_6884] at e1
    rw [h2] at ha hb
    have matrix_linear_eq_lem_9940 : (s₀ : ℝ) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W G) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
      mul_le_mul_of_nonneg_left hF h_le_hyp_10484
    nlinarith
  have hsr : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg h_le_hyp_10484 hr0
  refine ⟨?_, by linarith⟩
  rw [h2] at hB
  have matrix_linear_eq_lem_662 := combinatorics_graph_le_lem_520 (core_arithmetic_prop_lem_1546 Finset.univ fun α => (s α).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W
    (fun ω => (Ideal.Quotient.mk 𝔫 (w.artinGaloisDef_1058 convexMeasureDef_462 (fun o => X o α) ω), injDef_126 (Ω α) (X ω α), Rx ω α)))
    (artinGaloisDef_1214 ST s₀ G)
  linarith

end AnalyticZeroFree.Field.Quantitative
