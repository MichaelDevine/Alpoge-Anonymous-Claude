module

public import Proofs.CoreArithmetic.CoreArithmeticNs3632GenCoreArithmetic936
public import Proofs.CoreArithmetic.CoreArithmeticNs3632FrameCoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3632CoreArithmeticLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart10

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632

open ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632.CoreArithmeticNs1950

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810

namespace CombinatoricsGraphNs662

theorem combinatorics_graph_eq_lem_1638 {A : MatrixLinearNs110} (x : A.M.F) : (0 : A.M.F) ⊞₂ x = x := by
  have h := convex_measure_mem_lem_142 (0 : ℝ≥0) 1 x
  rwa [CoreArithmeticNs3666.zero_smul', one_smul, zero_add, one_smul] at h

variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

def complexAnalyticDef_12 (a : ℕ) (q : σ → ℕ) (S : Finset Pl) (c : Pl → Fin 3) : Pl → ℤ := fun π =>
  if π ∈ S then -((a : ℤ) * q (e.up π) * IsCoreArithmeticLePred450 (c π)) else 0

theorem inj_eq_zero_lem_22 (a : ℕ) (q : σ → ℕ) (c : Pl → Fin 3) : complexAnalyticDef_12 e a q ∅ c = 0 := by
  funext π
  simp [complexAnalyticDef_12]

theorem inj_eq_lem_320 : Function.Injective e.up := by
  intro π π' h
  simpa [CombinatoricsGraphPairNs.up] using h

end CombinatoricsGraphNs662

theorem combinatorics_graph_prop_of_card_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_step_hyp_49496] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a q) (h_le_hyp_7376 : e.MatrixLinearNs364 a Q) (matrix_linear_eq_lem_2406 : a ≤ 2)
    (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_le_hyp_10888 : 1 ≤ Hn) (val_fld_2332 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (matrix_eq_zero_lem_168 : 4 ≤ J)
    (h_step_hyp_30378 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.ConvexMeasureNs1206 sc (e.matrix_linear_prop_lem_860 a Q α) (st' α)) (h_step_hyp_48312 : ∀ π, w.ConvexMeasureNs1206 sc (Q (e.lo π)) (st' (e.lo π))) :
    Le (fun b c => mvpolyPolyDef_248 e 0 (fun π => -((a : ℤ) * q (e.up π) * e.convexMeasureDef_838 a wi c π)) b)
      (zmodDef_262 e h_le_hyp_7376 (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988))
      (convex_measure_prop_lem_130 1 (e.convexMeasureDef_816 a wi) (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (Box (e.matrix_linear_prop_lem_860 a q))))
      (ConvexMeasureNs1482.tendstoDef sc 2 * Real.sqrt (Fintype.card σ)) := by
  refine ⟨fun d => bij_zmod_dvd_lem e _, fun A X h_log_hyp_334 => ?_⟩
  beta_reduce
  obtain ⟨hA, hX, h_step_hyp_21134⟩ := convex_measure_iff_lem_102.mp h_log_hyp_334
  set β : towerBound → Pl → Fin 3 := fun o => e.convexMeasureDef_816 a wi (X o) with h_eq_hyp_6626
  have h_le_hyp_2482 : IsConvexMeasureEqPred184 β X := fun ω ω' h => by simp only [h_eq_hyp_6626, h]
  have h_step_hyp_12494 : Loc β := hX.1.convex_measure_eq_lem_7476 h_le_hyp_2482
  set MatrixLinearNs718 := zmodDef_262 e h_le_hyp_7376 (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988) with h_step_hyp_39358
  set c0 : ℝ := 50 * sc.e + 20 * coreArithmeticDef_620 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T with hc0
  have hy : (convex_measure_prop_lem_130 1 (e.convexMeasureDef_816 a wi) (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (Box (e.matrix_linear_prop_lem_860 a q)))).Y X = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β := by
    show (0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β
    rw [one_smul, CombinatoricsGraphNs662.combinatorics_graph_eq_lem_1638]
  set B : Finset Pl → towerBound → Box (e.matrix_linear_prop_lem_860 a Q) :=
    fun S o => mvpolyPolyDef_248 e 0 (CombinatoricsGraphNs662.complexAnalyticDef_12 e a q S (β o)) (A o) with h_step_hyp_16512
  have hact : (fun o => mvpolyPolyDef_248 e 0 (fun π => -((a : ℤ) * q (e.up π) * e.convexMeasureDef_838 a wi (X o) π)) (A o)) =
      B Finset.univ := by
    funext o
    simp only [h_step_hyp_16512]
    congr 1
    funext π
    simp only [CombinatoricsGraphNs662.complexAnalyticDef_12, Finset.mem_univ, if_true, h_eq_hyp_6626]
    rw [core_arithmetic_eq_lem_3344 e ha.1 matrix_linear_eq_lem_2406 hw hwH h_le_hyp_10888 val_fld_2332 matrix_eq_zero_lem_168 (X o) π]
  rw [hy, hact]
  have h_ne_zero_hyp_2002 : ∀ S, MatrixLinearNs1134 (B S) ∧ Indep β (B S) := by
    intro S
    have h := Indep.wittSubspaceDef_454 hA h_step_hyp_21134 (fun x : Box (e.matrix_linear_prop_lem_860 a q) =>
      Equiv.ofBijective _ (bij_zmod_dvd_lem e (Q' := e.matrix_linear_prop_lem_860 a Q) (CombinatoricsGraphNs662.complexAnalyticDef_12 e a q S (e.convexMeasureDef_816 a wi x))))
    exact ⟨h.1, (h.2.mono (fun _ _ h => h) h_le_hyp_2482).symm⟩
  have h_card_le_hyp_194 : Fintype.card Pl ≤ Fintype.card σ := Fintype.card_le_of_injective _ (CombinatoricsGraphNs662.inj_eq_lem_320 e)
  have hPl : (Fintype.card Pl : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by exact_mod_cast h_card_le_hyp_194) hσ
  have hH : H β ≤ sc.G := core_arithmetic_le_of_card_lem_18 h_step_hyp_12494 sc hT hPl
  have val_fld_1524 : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) sc.artin_galois_le_lem_1846 10)
  have h_step_hyp_15398 : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) val_fld_1524
    simpa [one_div] using h1
  have hκ : ∀ (π₀ : Pl) (c : Pl → Fin 3), |(((-((a : ℤ) * q (e.up π₀) * IsCoreArithmeticLePred450 (c π₀))) : ℤ) : ℝ)| ≤
      (sc.T ^ 10)⁻¹ * (e.matrix_linear_prop_lem_860 a Q (e.up π₀) : ℝ) := by
    intro π₀ c
    have hd : |((IsCoreArithmeticLePred450 (c π₀) : ℤ) : ℝ)| ≤ 1 := by
      generalize c π₀ = i
      fin_cases i <;> simp [IsCoreArithmeticLePred450]
    have hq : (q (e.up π₀) : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q (e.up π₀) := by
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith [hQ (e.up π₀)]
    have ha0 : (0 : ℝ) ≤ a := by positivity
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q (e.up π₀) := by positivity
    rw [core_arithmetic_dvd_lem_128 e a Q π₀]
    push_cast
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg polynomial_rings_eq_lem_1442]
    calc (a : ℝ) * q (e.up π₀) * |((IsCoreArithmeticLePred450 (c π₀) : ℤ) : ℝ)| ≤ a * q (e.up π₀) * 1 := by gcongr
      _ ≤ a * ((sc.T ^ 10)⁻¹ * Q (e.up π₀)) := by rw [mul_one]; gcongr
      _ = (sc.T ^ 10)⁻¹ * (a * Q (e.up π₀)) := by ring
  have core_arithmetic_exists_lem_630 : ∀ (S : Finset Pl) (π₀ : Pl), π₀ ∉ S →
      dist (MatrixLinearNs718.Y (B S) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) (MatrixLinearNs718.Y (B (insert π₀ S)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) ≤ c0 := by
    intro S π₀ hπ₀
    set k : (Pl → Fin 3) → ℤ := fun c => -((a : ℤ) * q (e.up π₀) * IsCoreArithmeticLePred450 (c π₀)) with abs_exists_lem_270
    have hk : ∀ c, (a : ℤ) ∣ k c := fun c => by
      simp only [abs_exists_lem_270]
      exact (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _).neg_right
    have hB' : B (insert π₀ S) = fun o => mvpolyPolyDef_248 e 0 (fun π => if π = π₀ then k (β o) else 0) (B S o) := by
      funext o
      simp only [h_step_hyp_16512]
      rw [core_arithmetic_eq_lem_11986]
      congr 1
      funext π
      simp only [abs_exists_lem_270, Pi.add_apply, CombinatoricsGraphNs662.complexAnalyticDef_12, Finset.mem_insert]
      by_cases hπ : π = π₀
      · rw [hπ]
        simp [hπ₀]
      · simp [hπ]
    refine (core_arithmetic_prop_of_zmod_lem_34 h_le_hyp_7376 (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988) h_step_hyp_12494
      (h_ne_zero_hyp_2002 S).1 (h_ne_zero_hyp_2002 _).1 (h_ne_zero_hyp_2002 S).2 (h_ne_zero_hyp_2002 _).2 π₀ k hk hB').trans ?_
    have hU : MatrixLinearNs1134 (fun o => B S o (e.up π₀)) := MatrixLinearNs1134.comp (h_ne_zero_hyp_2002 S).1 (core_arithmetic_prop_lem_1512 (Q := e.matrix_linear_prop_lem_860 a Q) (e.up π₀))
    have h_step_hyp_56134 : Indep (fun o => B S o (e.up π₀)) β :=
      (h_ne_zero_hyp_2002 S).2.symm.mono (fun ω ω' h => congrFun h _) (fun _ _ h => h)
    exact CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_abs_zmod_lem_6 w (J' (e.up π₀)) hU h_step_hyp_12494 h_step_hyp_56134 hH k h_step_hyp_15398 (hκ π₀)
  have hchain : ∀ S : Finset Pl,
      dist (MatrixLinearNs718.Y A ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) (MatrixLinearNs718.Y (B S) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) ≤ S.card * c0 := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · have h0 : B ∅ = A := by
        funext o
        simp only [h_step_hyp_16512, CombinatoricsGraphNs662.inj_eq_zero_lem_22, bij_lt_lem]
      rw [h0, dist_self]
      simp
    · intro π₀ S hπ₀ ih
      calc dist (MatrixLinearNs718.Y A ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) (MatrixLinearNs718.Y (B (insert π₀ S)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β)
          ≤ dist (MatrixLinearNs718.Y A ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) (MatrixLinearNs718.Y (B S) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) +
            dist (MatrixLinearNs718.Y (B S) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) (MatrixLinearNs718.Y (B (insert π₀ S)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) :=
            dist_triangle _ _ _
        _ ≤ S.card * c0 + c0 := add_le_add ih (core_arithmetic_exists_lem_630 S π₀ hπ₀)
        _ = (insert π₀ S).card * c0 := by
            rw [Finset.card_insert_of_notMem hπ₀]
            push_cast
            ring
  refine (hchain Finset.univ).trans ?_
  rw [Finset.card_univ]
  exact core_arithmetic_le_lem_3220 sc hT h_card_le_hyp_194 Fintype.card_pos hσ

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632
