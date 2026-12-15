module
public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.CoreArithmetic.CoreArithmeticNs3578CoreArithmetic1704

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem core_arithmetic_eq_lem_19270 {sc : CoreArithmeticNs3364} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] (e : σ' ≃ σ) {g : σ → ℤ → ℕ} {q : ℕ} [NeZero q] {D R o ε lo U δ : ℝ}
    (S : CoreArithmeticStruct474 w sc h η σ g q D R o ε lo U δ) :
    Nonempty (CoreArithmeticStruct474 w sc h η σ' (fun α => g (e α)) q D R o ε lo U δ) := by
  have hcard : Real.sqrt (Fintype.card σ') = Real.sqrt (Fintype.card σ) := by
    rw [Fintype.card_congr e]
  have hb : CoreArithmeticNs118 (CoreArithmeticNs3578.zmodDef_162 e q) := PolynomialRingsNs52.convex_measure_eq_lem_4216 _
  refine ⟨⟨⟨fun α => S.st.ζ (e α), fun α => S.st.good (e α), tensorLiouvilleDef_10 (CoreArithmeticNs3578.zmodDef_162 e q) hb S.st.y,
    convex_measure_prop_lem_496 hb S.st.rat, ?_⟩, ?_⟩⟩
  · intro X hX
    have h2 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ => (S.st.ζ (e (e.symm k))).toConvexMeasureNs1988).Y (fun o => CoreArithmeticNs3578.zmodDef_162 e q (X o)) =
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun i : σ' => (S.st.ζ (e i)).toConvexMeasureNs1988).Y X :=
      CoreArithmeticNs746.core_arithmetic_eq_lem_1460 e (fun i => (S.st.ζ (e i)).toConvexMeasureNs1988) X hX
    have h_eq_hyp_9734 : (fun k : σ => (S.st.ζ (e (e.symm k))).toConvexMeasureNs1988) = fun k => (S.st.ζ k).toConvexMeasureNs1988 := by
      funext k
      rw [e.apply_symm_apply]
    rw [h_eq_hyp_9734] at h2
    have h1 := S.st.sum_ne_zero_of_abs_lem (fun o => CoreArithmeticNs3578.zmodDef_162 e q (X o)) (convex_measure_eq_lem_5558 hb _ hX)
    rw [hcard]
    calc _ = dist (S.st.y.Y fun o => CoreArithmeticNs3578.zmodDef_162 e q (X o))
          ((ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ => (S.st.ζ k).toConvexMeasureNs1988).Y fun o => CoreArithmeticNs3578.zmodDef_162 e q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1
  · intro Q' _ hQ diff_on_diff_exists_lem_8 J'
    let J : ∀ k : σ, w.ConvexMeasureNs1206 sc (Q' (e.symm k)) ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g k)).convex_measure_eq_lem_2594 h η) := fun k =>
      cast (congrArg (fun u => w.ConvexMeasureNs1206 sc (Q' (e.symm k)) ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g u)).convex_measure_eq_lem_2594 h η)) (e.apply_symm_apply k))
        (J' (e.symm k))
    have hL := S.abv (fun k => Q' (e.symm k)) (fun k => hQ (e.symm k)) (fun k => diff_on_diff_exists_lem_8 (e.symm k)) J
    have hL2 := CoreArithmeticNs3578.core_arithmetic_prop_lem_678 (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) e) (CoreArithmeticNs3578.zmodDef_162 e q)
      (act' := IsZmodZmodEqPred20) (fun _ _ => rfl) hL
    rw [← hcard] at hL2
    refine CoreArithmeticNs3578.core_arithmetic_prop_lem_1800 (fun A hA => ?_) hL2
    have h_eq_hyp_9734 : (fun k : σ => (J k).toArtinGaloisNs814.toConvexMeasureNs1988) = fun k => (J' (e.symm k)).toArtinGaloisNs814.toConvexMeasureNs1988 := by
      funext k
      exact CoreArithmeticNs3578.core_arithmetic_eq_lem_1128 (a := fun u => AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g u)) (e.apply_symm_apply k) (J' (e.symm k))
    show (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ => (J k).toArtinGaloisNs814.toConvexMeasureNs1988).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) e (A o)) = _
    rw [h_eq_hyp_9734]
    exact CoreArithmeticNs746.core_arithmetic_eq_lem_1460 e (fun i => (J' i).toArtinGaloisNs814.toConvexMeasureNs1988) A hA

def coreArithmeticDef_1316 {Φ Φ' : Type} (e : Φ' ≃ Φ) (r : ℕ) : Φ' × Fin (r + 1) ≃ Φ × Fin (r + 1) where
  toFun α := (e α.1, α.2)
  invFun α := (e.symm α.1, α.2)
  left_inv α := by simp
  right_inv α := by simp

theorem core_arithmetic_eq_lem_14714 {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ Φ' : Type} [Fintype Φ] [DecidableEq Φ] [Fintype Φ']
    [DecidableEq Φ'] (e : Φ' ≃ Φ) {q q₁ : ℕ} [NeZero q] [NeZero q₁] {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ em : ℝ} (I : CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ em) :
    ∃ I' : CoreArithmeticNs3078 w sc h η β r Φ' q q₁ (fun α => h_step_hyp_58240 (e α.1, α.2)) k₀ D R o ν lo U δ δ₁ S Λ em,
      ∀ (ζ : ∀ α : Φ × Fin (r + 1), ZmodLogZmodStruct w sc q ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η)) (e' : ℝ),
        MatrixLinearExpansionNs I.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) e' →
          MatrixLinearExpansionNs I'.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Φ' × Fin (r + 1) => (ζ (e α.1, α.2)).toConvexMeasureNs1988) e' := by
  have hcard : Real.sqrt (Fintype.card (Φ' × Fin (r + 1))) = Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := by
    rw [Fintype.card_congr (coreArithmeticDef_1316 e r)]
  have hb : CoreArithmeticNs118 (CoreArithmeticNs3578.zmodDef_162 (coreArithmeticDef_1316 e r) q) := PolynomialRingsNs52.convex_measure_eq_lem_4216 _
  refine ⟨⟨fun α j k => I.prop_fld_1368 (e α.1, α.2) j k, fun α j k => I.prop_fld_376 (e α.1, α.2) j k,
    fun α j k hk => I.prop_fld_1660 (e α.1, α.2) j k hk, fun α j k hk => I.prop_fld_1416 (e α.1, α.2) j k hk,
    tensorLiouvilleDef_10 (CoreArithmeticNs3578.zmodDef_162 (coreArithmeticDef_1316 e r) q) hb I.y, convex_measure_prop_lem_496 hb I.rat, ?_, ?_, ?_, convex_measure_prop_lem_1650 hb I.mod,
    I.val_fld_4388⟩, ?_⟩
  · have h0 : 0 ≤ coreArithmeticDef_414 I.y := by
      unfold coreArithmeticDef_414
      split_ifs
      · exact dist_nonneg
      · exact le_rfl
    unfold coreArithmeticDef_414
    split_ifs with hx
    · exact (matrix_linear_exists_lem_1344 I.y _ (convex_measure_eq_lem_5558 hb _ hx.choose_spec)).symm.le.trans I.abs_le_lem_2132
    · exact h0.trans I.abs_le_lem_2132
  · intro Q' _ hQ diff_on_diff_exists_lem_8 J'
    let J : ∀ k : Φ × Fin (r + 1), w.ConvexMeasureNs1206 sc (Q' ((coreArithmeticDef_1316 e r).symm k)) ((h_step_hyp_58240 k).convex_measure_eq_lem_2594 h η) := fun k =>
      cast (congrArg (fun u => w.ConvexMeasureNs1206 sc (Q' ((coreArithmeticDef_1316 e r).symm k)) ((h_step_hyp_58240 u).convex_measure_eq_lem_2594 h η))
        ((coreArithmeticDef_1316 e r).apply_symm_apply k)) (J' ((coreArithmeticDef_1316 e r).symm k))
    have hL := I.abv (fun k => Q' ((coreArithmeticDef_1316 e r).symm k)) (fun k => hQ ((coreArithmeticDef_1316 e r).symm k))
      (fun k => diff_on_diff_exists_lem_8 ((coreArithmeticDef_1316 e r).symm k)) J
    have hL2 := CoreArithmeticNs3578.core_arithmetic_prop_lem_678 (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) (coreArithmeticDef_1316 e r))
      (CoreArithmeticNs3578.zmodDef_162 (coreArithmeticDef_1316 e r) q) (act' := IsZmodZmodEqPred20) (fun _ _ => rfl) hL
    rw [← hcard] at hL2
    refine CoreArithmeticNs3578.core_arithmetic_prop_lem_1800 (fun A hA => ?_) hL2
    have h_eq_hyp_9734 : (fun k : Φ × Fin (r + 1) => (J k).toArtinGaloisNs814.toConvexMeasureNs1988) =
        fun k => (J' ((coreArithmeticDef_1316 e r).symm k)).toArtinGaloisNs814.toConvexMeasureNs1988 := by
      funext k
      exact CoreArithmeticNs3578.core_arithmetic_eq_lem_1128 (a := h_step_hyp_58240) ((coreArithmeticDef_1316 e r).apply_symm_apply k) (J' ((coreArithmeticDef_1316 e r).symm k))
    show (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : Φ × Fin (r + 1) => (J k).toArtinGaloisNs814.toConvexMeasureNs1988).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) (coreArithmeticDef_1316 e r) (A o)) = _
    rw [h_eq_hyp_9734]
    exact CoreArithmeticNs746.core_arithmetic_eq_lem_1460 (coreArithmeticDef_1316 e r) (fun i => (J' i).toArtinGaloisNs814.toConvexMeasureNs1988) A hA
  · intro h_step_hyp_50276 hG'
    have hU := I.upper (fun k => h_step_hyp_50276 ((coreArithmeticDef_1316 e r).symm k)) (fun k => hG' ((coreArithmeticDef_1316 e r).symm k))
    have polynomial_rings_le_lem_644 := CoreArithmeticNs3578.core_arithmetic_prop_lem_678 (CoreArithmeticNs3578.zmodDef_162 (coreArithmeticDef_1316 e r) q) (CoreArithmeticNs3578.zmodDef_162 (coreArithmeticDef_1316 e r) q₁)
      (act' := IsZmodZmodEqPred20) (fun _ _ => rfl) hU
    rw [← hcard] at polynomial_rings_le_lem_644
    refine CoreArithmeticNs3578.core_arithmetic_eq_lem_2206 (fun X hX => ?_) polynomial_rings_le_lem_644
    exact CoreArithmeticNs746.core_arithmetic_eq_lem_1460 (coreArithmeticDef_1316 e r) (fun i => (h_step_hyp_50276 i).toConvexMeasureNs1988) X hX
  · intro ζ e' hN X hX
    have h2 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (ζ ((coreArithmeticDef_1316 e r) ((coreArithmeticDef_1316 e r).symm k))).toConvexMeasureNs1988).Y
        (fun o => CoreArithmeticNs3578.zmodDef_162 (coreArithmeticDef_1316 e r) q (X o)) =
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (ζ (coreArithmeticDef_1316 e r i)).toConvexMeasureNs1988).Y X :=
      CoreArithmeticNs746.core_arithmetic_eq_lem_1460 (coreArithmeticDef_1316 e r) (fun i => (ζ (coreArithmeticDef_1316 e r i)).toConvexMeasureNs1988) X hX
    have h_eq_hyp_9734 : (fun k => (ζ ((coreArithmeticDef_1316 e r) ((coreArithmeticDef_1316 e r).symm k))).toConvexMeasureNs1988) =
        fun k => (ζ k).toConvexMeasureNs1988 := by
      funext k
      rw [(coreArithmeticDef_1316 e r).apply_symm_apply]
    rw [h_eq_hyp_9734] at h2
    have h1 := hN (fun o => CoreArithmeticNs3578.zmodDef_162 (coreArithmeticDef_1316 e r) q (X o)) (convex_measure_eq_lem_5558 hb _ hX)
    calc _ = dist (I.y.Y fun o => CoreArithmeticNs3578.zmodDef_162 (coreArithmeticDef_1316 e r) q (X o))
          ((ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (ζ k).toConvexMeasureNs1988).Y fun o => CoreArithmeticNs3578.zmodDef_162 (coreArithmeticDef_1316 e r) q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800

