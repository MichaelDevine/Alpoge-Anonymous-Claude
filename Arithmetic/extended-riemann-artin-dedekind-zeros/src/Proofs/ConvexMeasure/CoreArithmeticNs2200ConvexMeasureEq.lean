module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesExpIntegralLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

private theorem convex_measure_eq_lem_812 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {Γ : ι × κ → Type} [∀ p, Fintype (Γ p)] (F : ∀ p, ConvexMeasureNs1988 w (Γ p))
    (X : towerBound → ∀ p, Γ p) (hX : MatrixLinearNs1134 X) :
    (ConvexMeasureNs1988.coreArithmeticDef_34 F).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => ConvexMeasureNs1988.coreArithmeticDef_34 fun a => F (i, a)).Y (fun o i a => X o (i, a)) := by
  obtain ⟨hU, hI⟩ := (convex_measure_iff_lem_316 (E := fun p ω => X ω p)).mp hX
  have hx : ∀ p, ConvexMeasureConeNs14 ((F p).Y fun ω => X ω p) ∧ ConvexMeasureConeNs2 (fun ω => X ω p) ((F p).Y fun ω => X ω p) :=
    fun p => ⟨convex_measure_mem_lem_406 w.A.prod ((F p).mean _ (hU p)), (F p).fix _ (hU p)⟩
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 hI hx
  exact hK.core_arithmetic_eq_lem_576 hmem

private theorem zmod_eq_of_bij_lem_2 {ι : Type} {Q q : ι → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => IsZmodZmodEqPred20 a d := by
  constructor
  · intro a b hab
    funext α
    have := congrFun hab α
    simpa [IsZmodZmodEqPred20] using this
  · intro b
    refine ⟨fun α => b α - ((d α).val : ZMod (Q α)), ?_⟩
    funext α
    simp [IsZmodZmodEqPred20]

private theorem sqrt_sum_le_lem_4 {N M : ℕ} {a b : ℝ} (ha : 0 ≤ a * Real.sqrt M) (hb : 0 ≤ b) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) ≤ (a + b) * Real.sqrt ((N * M : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ha, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h1 := Real.sqrt_nonneg (N : ℝ)
  have h2 := Real.sqrt_nonneg (M : ℝ)
  nlinarith [mul_nonneg (mul_nonneg hb h1) h2]

theorem log_card_le_lem_4 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → AbelianHeightsNs136} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_hyp_30626 : ℝ}
    (N : ℕ) {ν : ℝ},
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ N → (N : ℝ) ≤ S₁ → N * D ≤ S / 10 ^ 10 → R ^ 2 ≤ N → 1 ≤ ν + o → 1 ≤ Fintype.card σ →
    ∀ s : AbelianHeightsNs16 w sc h η P q D R o ε,
      coreArithmeticDef_414 s.y ≤ ν →
      ∃ s' : AbelianHeightsNs16 w sc h η (fun p : Fin N × σ => P p.2) (fun p : Fin N × σ => q p.2)
          (N * D + S₁ ^ 5 * Real.log S) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
          (Real.sqrt N * o + 1 / S₁) (ε + o₁ sc),
        s'.y = convexMeasureDef_450 N s.y ∧ ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η P) s.y lo U δ →
          ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η fun p : Fin N × σ => P p.2) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_hyp_30626 N ν hT hce hSup hP deriv_card_coeff_prop_lem hz matrix_linear_eq_lem_13028 h_ne_zero_hyp_434 hr hRS
    h_step_hyp_1266 h_mem_hyp_3828 h_mem_hyp_3974 hlo h_le_hyp_6780 hUT hN1 h_le_hyp_12420 h_eq_hyp_3928 h_mem_hyp_1210 h_step_hyp_13606 h_step_hyp_7854 s hν
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.prop_fld_2148
  have hS : (100 : ℝ) ≤ S := hr.prop_fld_1016
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have ho₁ : 0 ≤ o₁ sc := Real.rpow_nonneg (by linarith) _
  have h_step_hyp_56674 := log_sqrt_eq_lem_2 hr (by linarith) h_le_hyp_12420 (by linarith) s.rat hν h_mem_hyp_1210 h_step_hyp_13606
  refine ⟨⟨fun p => s.ζ p.2, fun p => s.good p.2, convexMeasureDef_450 N s.y, convex_measure_prop_lem_496 (inj_eq_lem_28 N) h_step_hyp_56674, ?_⟩,
    rfl, ?_⟩
  · intro X hX
    have h_eq_hyp_1086 := (MatrixLinearExpansionNs.coreArithmeticDef_34 fun _ : Fin N => s.sum_ne_zero_of_abs_lem).tensorLiouvilleDef_10 (inj_eq_lem_28 N (q := q)) X hX
    have hε : 0 ≤ ε * Real.sqrt (Fintype.card σ) := by
      obtain ⟨E, -, -, hE, -⟩ := disjoint_exists_lem_62 (Box q) ∅
      exact le_trans dist_nonneg (s.sum_ne_zero_of_abs_lem E hE)
    rw [convex_measure_eq_lem_812 (fun p : Fin N × σ => (s.ζ p.2).toConvexMeasureNs1988) X hX]
    refine le_trans h_eq_hyp_1086 ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact sqrt_sum_le_lem_4 hε ho₁
  · intro δ hA Q _ hQq hQb J
    have h_step_hyp_19802 : ∀ i : Fin N, Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J (i, α)).toArtinGaloisNs814.toConvexMeasureNs1988) s.y
        (δ * Real.sqrt (Fintype.card σ)) := fun i =>
      hA (fun α => Q (i, α)) (fun α => hQq (i, α))
        (fun α => ⟨(hQb (i, α)).1, (hQb (i, α)).2.trans (by linarith)⟩) (fun α => J (i, α))
    have hδ : 0 ≤ δ * Real.sqrt (Fintype.card σ) := by
      obtain ⟨E, -, -, hE, -⟩ := disjoint_exists_lem_62 ((∀ α, ZMod (Q ((⟨0, by omega⟩ : Fin N), α))) × Box q) ∅
      exact le_trans dist_nonneg ((h_step_hyp_19802 ⟨0, by omega⟩).2 (fun o => (E o).1) (fun o => (E o).2) hE)
    have h_eq_hyp_1086 := sqrt_sum_eq_lem (act := fun i => @IsZmodZmodEqPred20 σ (fun α => Q (i, α)) q)
      (F := fun i => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J (i, α)).toArtinGaloisNs814.toConvexMeasureNs1988) (G := fun _ => s.y)
      (δ := fun _ => δ * Real.sqrt (Fintype.card σ)) h_step_hyp_19802
    refine ⟨fun d => zmod_eq_of_bij_lem_2 d, fun A X h_log_hyp_334 => ?_⟩
    have hA' : MatrixLinearNs1134 A := convex_measure_eq_lem_6298 (E := A) (E' := X) h_log_hyp_334
    let sh : (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) ≃
        (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) :=
      { toFun := fun c => (IsZmodZmodEqPred20 c.1 c.2, c.2)
        invFun := fun c => (fun p => c.1 p - ((c.2 p).val : ZMod (Q p)), c.2)
        left_inv := fun c => by ext p <;> simp [IsZmodZmodEqPred20]
        right_inv := fun c => by ext p <;> simp [IsZmodZmodEqPred20] }
    have hB : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (A o) (X o) :=
      convex_measure_eq_lem_6298 (E := fun o => IsZmodZmodEqPred20 (A o) (X o)) (E' := X) (convex_measure_eq_lem_4042 h_log_hyp_334 sh)
    let matrix_linear_eq_lem_2250 : (∀ p : Fin N × σ, ZMod (Q p)) × (∀ p : Fin N × σ, ZMod (q p.2)) ≃
        (∀ i : Fin N, ∀ α, ZMod (Q (i, α))) × (Fin N → Box q) :=
      { toFun := fun c => (fun i α => c.1 (i, α), matrixLinearDef_244 N c.2)
        invFun := fun c => (fun p => c.1 p.1 p.2, fun p => c.2 p.1 p.2)
        left_inv := fun c => rfl
        right_inv := fun c => rfl }
    have h_step_hyp_42868 := convex_measure_eq_lem_4042 h_log_hyp_334 matrix_linear_eq_lem_2250
    have hn := h_eq_hyp_1086.2 (fun o i α => A o (i, α)) (fun o => matrixLinearDef_244 N (X o)) h_step_hyp_42868
    rw [convex_measure_eq_lem_812 (fun p : Fin N × σ => (J p).toArtinGaloisNs814.toConvexMeasureNs1988) A hA',
      convex_measure_eq_lem_812 (fun p : Fin N × σ => (J p).toArtinGaloisNs814.toConvexMeasureNs1988) _ hB]
    refine le_trans hn ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact sqrt_sum_le_lem_4 hδ ho₁

end ArtinDedekindLSeries.CoreArithmeticNs2200
