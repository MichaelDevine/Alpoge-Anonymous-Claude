module

public import Proofs.CoreArithmetic.CoreArithmeticNs810SumLeFin
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.CoreArithmetic.CoreArithmeticBlocksNsZmodLe112

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphNs1058

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810
open ArtinDedekindLSeries.CoreArithmeticBlocksNs

private theorem combinatorics_graph_eq_of_inj_lem_10 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) {z : Fin k → ConvexMeasureNs1988 w Γ} {z' : Fin k → ConvexMeasureNs1988 w Γ'}
    {X : towerBound → Γ} {X' : towerBound → Γ'} (h : ∀ v, (z v).Y X = (z' v).Y X') :
    (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z).Y X = (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z').Y X' := by
  show injDef_54 hν pt t R z X = injDef_54 hν pt t R z' X'
  unfold injDef_54 injDef_34
  simp only [h]

private def val_eq_lem_436 (q : ℕ) : ZMod q ≃ (Unit → ZMod q) where
  toFun x _ := x
  invFun f := f ()
  left_inv _ := rfl
  right_inv f := funext fun u => by cases u; rfl

private theorem convex_measure_prop_lem_838 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {s : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q s)
    {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hR : (t : ℝ) * sc.G + 2 ≤ R) : WittSubspaceNs982 J.toArtinGaloisNs814.toConvexMeasureNs1988 (R / t) sc.e := by
  have h := ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphNs128.card_eq_lem_632 (σ := Unit) (Q := fun _ => q) (fun _ => J)
    (val_eq_lem_436 q) (MatrixLinearNs370.convex_measure_eq_lem_4216 (val_eq_lem_436 q)) ht (R := R) (by simpa using hR)
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  refine ⟨u, hu, ?_⟩
  have hY : (tensorLiouvilleDef_10 (val_eq_lem_436 q) (MatrixLinearNs370.convex_measure_eq_lem_4216 (val_eq_lem_436 q)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Unit => J.toArtinGaloisNs814.toConvexMeasureNs1988)).Y X =
      J.toArtinGaloisNs814.toConvexMeasureNs1988.Y X := by
    show core_arithmetic_prop_lem_1546 Finset.univ _ = _
    simp [core_arithmetic_prop_lem_1546, Finset.univ_unique, convex_measure_eq_lem_2852]
    rfl
  simpa [hY] using hd

private theorem combinatorics_graph_nonempty_lem_16 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q')
    {s : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q s) : Nonempty (w.ConvexMeasureNs1206 sc q' s) := by
  subst h
  exact ⟨J⟩

private theorem combinatorics_graph_eq_lem_2910 {σ Pl h_step_hyp_49496 : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (Q : σ → ℕ) (a : ℕ) (i : h_step_hyp_49496) :
    e.matrix_linear_prop_lem_860 a Q (e (Sum.inr i)) = Q (e (Sum.inr i)) := by
  simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860]


private theorem convex_measure_le_lem_2110 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (x x' y : w.A.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using convex_measure_eq_lem_7224 x y x' y

private def zmodZmodDef_190 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} (Q : σ → ℕ) [∀ α, NeZero (Q α)]
    {st : σ → ℕ → ℝ → ℝ≥0} (h_step_hyp_23598 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (v : ℤ) : ∀ β, ConvexMeasureNs1988 w (WittSubspaceNs122 e Q β)
  | .inl π => tensorLiouvilleDef_10 (e₂.wittSubspaceDef_454 v) (e₂.core_arithmetic_prop_lem_1088 v) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_23598 (inj e π α)).toArtinGaloisNs814.toConvexMeasureNs1988)
  | .inr i => (h_step_hyp_23598 (e (Sum.inr i))).toArtinGaloisNs814.toConvexMeasureNs1988

private theorem combinatorics_graph_eq_lem_5186 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_step_hyp_49496] [DecidableEq h_step_hyp_49496] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} (Q : σ → ℕ)
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (h_step_hyp_23598 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (v : ℤ) (X : towerBound → Box Q)
    (hX : MatrixLinearNs1134 X) :
    (tensorLiouvilleDef_10 (e.wittSubspaceDef_454 v) (e.core_arithmetic_prop_lem_1088 v) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_23598 α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X =
      (ConvexMeasureNs1988.coreArithmeticDef_34 (zmodZmodDef_190 e Q h_step_hyp_23598 v)).Y fun o => combinatorics_graph_eq_lem_20 e Q (X o) := by
  show (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_23598 α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => e.wittSubspaceDef_454 v (X o)) = _
  rw [core_arithmetic_eq_of_zmod_lem_176 e _ _ (convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 v) X hX)]
  show core_arithmetic_prop_lem_1546 Finset.univ _ = core_arithmetic_prop_lem_1546 Finset.univ _
  congr 1
  funext β
  cases β with
  | inl π =>
    show (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_23598 (inj e π α)).toArtinGaloisNs814.toConvexMeasureNs1988).Y _ =
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_23598 (inj e π α)).toArtinGaloisNs814.toConvexMeasureNs1988).Y _
    congr 1
    funext o
    exact core_arithmetic_eq_lem_16696 e Q v (X o) π
  | inr i =>
    show (h_step_hyp_23598 (e (Sum.inr i))).toArtinGaloisNs814.toConvexMeasureNs1988.Y _ = (h_step_hyp_23598 (e (Sum.inr i))).toArtinGaloisNs814.toConvexMeasureNs1988.Y _
    congr 1
    funext o
    exact core_arithmetic_eq_lem_1644 e Q v (X o) i

theorem log_ne_zero_of_inj_card_lem : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a Q), a ≤ 2 →
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → ∀ {Hn : ℝ},
    (∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) → ∀ wi : ℤ, 0 ≤ wi → (wi : ℝ) ≤ Hn →
    (∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) → Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ) →
    (∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) → ∀ t : ℝ≥0, 1 ≤ t →
    ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → ∀ R : ℕ, (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R →
    ∀ {st st' : σ → ℕ → ℝ → ℝ≥0}, (∀ i, st' (e (Sum.inr i)) = st (e (Sum.inr i))) →
    ∀ (h_step_hyp_23598 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (J' : ∀ α, w.ConvexMeasureNs1206 sc (e.matrix_linear_prop_lem_860 a Q α) (st' α))
      (h_step_hyp_48312 : ∀ π, w.ConvexMeasureNs1206 sc (Q (e.lo π)) (st' (e.lo π))) (δ₀ : ℝ),
    (∀ π, IsCoreArithmeticPropPred88 w sc ν a wi t (st (e.up π)) (st (e.lo π)) (st' (e.up π)) (st' (e.lo π)) δ₀) →
    sc.e ≤ (sc.T ^ c)⁻¹ →
      MatrixLinearExpansionNs (tensorLiouvilleDef_10 (e.ex a wi) (e.convex_measure_prop_lem_310 ha wi)
          (polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
            tensorLiouvilleDef_10 (e.wittSubspaceDef_454 (ν v)) (e.core_arithmetic_prop_lem_1088 (ν v)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_23598 α).toArtinGaloisNs814.toConvexMeasureNs1988)))
        (zmodDef_262 e ha (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988))
        (Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) + Fintype.card σ * (ConvexMeasureNs1482.tendstoDef sc 1 + 30 / t)) := by
  obtain ⟨ch, hch⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphPairNs.convex_measure_prop_of_log_inj_lem_24 (σ := CoreArithmeticStruct18)
  refine ⟨max ch 1, ?_⟩
  intro w sc σ Pl h_step_hyp_49496 _ _ _ _ _ e Q _ a _ ha matrix_linear_eq_lem_2406 hT hσ k ν hν hk h_mem_hyp_2636 Hn h_step_hyp_12624 wi hw0 hwH matrix_linear_exists_lem_288 h_le_hyp_10888 hQ t ht hΛ R hR
    st st' hst h_step_hyp_23598 J' h_step_hyp_48312 δ₀ h_prod_le_hyp_18 he
  classical
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_ideal_eq_hyp_18 : sc.e ≤ (sc.T ^ 1)⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (le_max_right _ _)))
  have h_eq_hyp_9818 := core_arithmetic_le_lem_1204 hT h_ideal_eq_hyp_18
  rcases isEmpty_or_nonempty Pl with hPl | hPl
  · exact core_arithmetic_prop_of_inj_card_lem e ha hT hν hk wi matrix_linear_exists_lem_288 t ht R hR hst h_step_hyp_23598 J' h_step_hyp_48312 δ₀ h_eq_hyp_9818
  have matrix_linear_eq_zero_lem_1192 : sc.e ≤ (sc.T ^ ch)⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (le_max_left _ _)))
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := ht
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by linarith
  have htp : 0 < t := by exact_mod_cast matrix_linear_exists_lem_1318
  have h_step_hyp_14776 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have h_eq_hyp_8132 : ((t : ℝ) * sc.G * sc.T) ^ ch ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_right₀ ?_ (le_max_left ch 1)) hΛ
    have h1 : (1 : ℝ) ≤ (t : ℝ) * sc.G := by nlinarith
    nlinarith
  have h_lt_hyp_36 : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
  have h_card_le_hyp_88 : Fintype.card σ = 2 * Fintype.card Pl + Fintype.card h_step_hyp_49496 := by
    rw [← Fintype.card_congr e]
    simp [Fintype.card_sum, Fintype.card_prod]
    ring
  have h_card_le_hyp_32 : Fintype.card (Pl ⊕ h_step_hyp_49496) = Fintype.card Pl + Fintype.card h_step_hyp_49496 := Fintype.card_sum
  have hP1 : 1 ≤ Fintype.card Pl := Fintype.card_pos
  set P := Fintype.card Pl with h_step_hyp_50862
  set I := Fintype.card h_step_hyp_49496 with h_step_hyp_26416
  set n := P + I with h_step_hyp_60768
  have hn : 0 < n := by omega
  set R' := R / n with h_step_hyp_42748
  have hnR : n * R' ≤ R := Nat.mul_div_le R n
  have hxpos : (0 : ℝ) ≤ (t : ℝ) * (2 * sc.G + 1) + 4 := by nlinarith
  have h_lt_hyp_1944 : (t : ℝ) * (2 * sc.G + 1) + 3 < R' := by
    have h1 : R < R / n * n + n := Nat.lt_div_mul_add hn
    have h_eq_hyp_8490 : (R : ℝ) < ((R' : ℝ) + 1) * n := by
      have : (R : ℝ) < ((R / n * n + n : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [h_step_hyp_42748, add_mul] using this
    have h2 : (n : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R := by
      have h_step_hyp_12912 : (n : ℝ) ≤ Fintype.card σ := by
        rw [h_card_le_hyp_88]; push_cast; simp only [h_step_hyp_60768]; push_cast; linarith [(Nat.cast_nonneg P : (0:ℝ) ≤ P)]
      exact le_trans (mul_le_mul_of_nonneg_right h_step_hyp_12912 hxpos) hR
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  intro X' hX'
  set h_step_hyp_12612 : towerBound → Box Q := fun o => e.ex a wi (X' o) with h_step_hyp_37512
  have hXe : MatrixLinearNs1134 h_step_hyp_12612 := convex_measure_eq_lem_5558 (e.convex_measure_prop_lem_310 ha wi) X' hX'
  set Z : towerBound → ∀ β, WittSubspaceNs122 e Q β := fun o => combinatorics_graph_eq_lem_20 e Q (h_step_hyp_12612 o) with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := convex_measure_eq_lem_5558 (MatrixLinearNs370.convex_measure_eq_lem_4216 (IsCoreArithmeticPropPred4 e Q)) h_step_hyp_12612 hXe
  set W : towerBound → ∀ β, AbsZmodStruct4 e a Q β := fun o => absZmodDef_28 e a Q (X' o) with h_eq_hyp_5796
  have hW : MatrixLinearNs1134 W := convex_measure_eq_lem_5558 (MatrixLinearNs370.convex_measure_eq_lem_4216 (IsCoreArithmeticPropPred40 e a Q)) X' hX'
  have h_le_hyp_8298 := convex_measure_iff_lem_316.mp (show MatrixLinearNs1134 fun ω β => (fun β ω => W ω β) β ω from hW)
  have h_step_hyp_21332 := convex_measure_iff_lem_316.mp (show MatrixLinearNs1134 fun ω β => (fun β ω => Z ω β) β ω from IsConvexMeasureExistsPred82)
  have h_step_hyp_36812 : IsInjNeZeroPred ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨?_, fun v => ?_⟩
    · exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩
    · intro h
      apply matrix_linear_exists_lem_288 v
      simp only at h
      linarith
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have norm_le_lem_26 : (Fintype.card CoreArithmeticStruct18 : ℝ) = 2 := by simp [CoreArithmeticStruct18]
  have h_step_hyp_2664 : ∀ v β, WittSubspaceNs982 (zmodZmodDef_190 e Q h_step_hyp_23598 (ν v) β) (R' / t) (2 * sc.e) := by
    intro v β
    cases β with
    | inl π =>
      have h := ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphNs128.card_eq_lem_632 (σ := CoreArithmeticStruct18) (Q := AlgebraicNumbers e Q π) (fun α => h_step_hyp_23598 (inj e π α))
        (e₂.wittSubspaceDef_454 (ν v)) (e₂.core_arithmetic_prop_lem_1088 (ν v)) htp (R := R') (by rw [norm_le_lem_26]; nlinarith)
      rw [norm_le_lem_26] at h
      exact h
    | inr i =>
      intro X hX
      obtain ⟨u, hu, hd⟩ := convex_measure_prop_lem_838 (h_step_hyp_23598 (e (Sum.inr i))) htp (R := R') (by nlinarith) X hX
      exact ⟨u, hu, hd.trans (by linarith)⟩
  have hpi := card_eq_of_inj_lem hν h_step_hyp_36812 core_arithmetic_exists_lem_758 htp (R := R) (R' := R') (by rw [h_card_le_hyp_32]; exact hnR)
    (fun v => zmodZmodDef_190 e Q h_step_hyp_23598 (ν v)) h_step_hyp_2664 Z IsConvexMeasureExistsPred82
  set x : ∀ β, w.A.M.F := fun β =>
    (polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => zmodZmodDef_190 e Q h_step_hyp_23598 (ν v) β).Y fun o => Z o β with h_step_hyp_6264
  set h_step_hyp_62716 : ∀ α, ConvexMeasureNs1988 w (ZMod (e.matrix_linear_prop_lem_860 a Q α)) := fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988 with h_step_hyp_56452
  set h_step_hyp_57006 : ∀ π, ConvexMeasureNs1988 w (ZMod (Q (e.lo π))) := fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988 with h_step_hyp_38448
  set x' : ∀ β, w.A.M.F := fun β => (IsAbsZmodEqPred6 e ha h_step_hyp_62716 h_step_hyp_57006 β).Y fun o => W o β with h_step_hyp_40498
  have hZW : ∀ β, ∀ o o', W o β = W o' β → Z o β = Z o' β := by
    intro β o o' h
    cases β with
    | inl π =>
      show combinatorics_graph_eq_lem_20 e Q (e.ex a wi (X' o)) (.inl π) = combinatorics_graph_eq_lem_20 e Q (e.ex a wi (X' o')) (.inl π)
      rw [core_arithmetic_eq_lem_19528, core_arithmetic_eq_lem_19528]
      exact congrArg _ h
    | inr i =>
      show combinatorics_graph_eq_lem_20 e Q (e.ex a wi (X' o)) (.inr i) = combinatorics_graph_eq_lem_20 e Q (e.ex a wi (X' o')) (.inr i)
      rw [zmod_eq_lem_724, zmod_eq_lem_724]
      exact congrArg _ (congrArg ZMod.val h)
  have hx : ∀ β, ConvexMeasureConeNs2 (fun o => W o β) (x β) ∧ (x β).integrable_integral_eq_of_tendsto_lem = 0 := fun β =>
    ⟨((polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => zmodZmodDef_190 e Q h_step_hyp_23598 (ν v) β).fix _ (h_step_hyp_21332.1 β)).mono
      (hZW β), (polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => zmodZmodDef_190 e Q h_step_hyp_23598 (ν v) β).mean _ (h_step_hyp_21332.1 β)⟩
  have hx' : ∀ β, ConvexMeasureConeNs2 (fun o => W o β) (x' β) ∧ (x' β).integrable_integral_eq_of_tendsto_lem = 0 := fun β =>
    ⟨(IsAbsZmodEqPred6 e ha h_step_hyp_62716 h_step_hyp_57006 β).fix _ (h_le_hyp_8298.1 β), (IsAbsZmodEqPred6 e ha h_step_hyp_62716 h_step_hyp_57006 β).mean _ (h_le_hyp_8298.1 β)⟩
  have h_step_hyp_47926 := sum_eq_lem_394 w.A h_le_hyp_8298.2 hx hx'
  set h_step_hyp_47230 : ℝ := δ₀ + o₁ sc + 30 / t + (28 * sc.e + 4 / t) with h_step_hyp_60346
  set C : ℝ := 22 * sc.e + 22 / t with h_step_hyp_33144
  set R'' : ℕ := max R' ⌈(t : ℝ) * (2 * sc.G + 1) + 4⌉₊ with h_step_hyp_44264
  have hR'' : (t : ℝ) * (2 * sc.G + 1) + 4 ≤ R'' :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have h_step_hyp_52800 : ∀ π, dist (x (.inl π)) (x' (.inl π)) ≤ h_step_hyp_47230 := by
    intro π
    have hq : e.matrix_linear_prop_lem_860 a Q (e.up π) = e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π) (e₂.up ()) := core_arithmetic_eq_lem_23236 e Q a π (.inl ((), 0))
    obtain ⟨IsIdealCoeffSumIffPred⟩ := combinatorics_graph_nonempty_lem_16 hq (J' (e.up π))
    have hH := hch e₂ (Q := AlgebraicNumbers e Q π) (core_arithmetic_eq_lem_8276 e ha π) matrix_linear_eq_lem_2406 hν hk h_mem_hyp_2636 h_step_hyp_12624 wi hw0 hwH matrix_linear_exists_lem_288 h_le_hyp_10888 (hQ π) t ht h_eq_hyp_8132
      R'' hR'' (fun α => h_step_hyp_23598 (inj e π α)) IsIdealCoeffSumIffPred (h_step_hyp_48312 π) δ₀ (h_prod_le_hyp_18 π) matrix_linear_eq_zero_lem_1192
    have h_eq_hyp_1340 : MatrixLinearNs1134 fun o => W o (.inl π) := h_le_hyp_8298.1 (.inl π)
    have h_step_hyp_44278 : MatrixLinearNs1134 fun o => Z o (.inl π) := h_step_hyp_21332.1 (.inl π)
    have d1 := convex_measure_prop_of_inj_lem_2 hν h_step_hyp_36812 core_arithmetic_exists_lem_758 htp (le_max_left R' ⌈(t : ℝ) * (2 * sc.G + 1) + 4⌉₊)
      (fun v => zmodZmodDef_190 e Q h_step_hyp_23598 (ν v) (.inl π)) (fun v => h_step_hyp_2664 v (.inl π)) _ h_step_hyp_44278
    have d2 := hH _ h_eq_hyp_1340
    have hex : (fun o => e₂.ex a wi (W o (.inl π) : Box (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π)))) = fun o => Z o (.inl π) := by
      funext o
      exact (core_arithmetic_eq_lem_19528 e Q a wi (X' o) π).symm
    have h_step_hyp_53584 : MatrixLinearNs1134 fun o => (W o (.inl π) : Box (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π))) (.inl ((), 0)) :=
      (convex_measure_iff_lem_316.mp (show MatrixLinearNs1134 fun ω α => (fun α ω => (W ω (.inl π) : Box (e₂.matrix_linear_prop_lem_860 a (AlgebraicNumbers e Q π))) α) α ω
        from h_eq_hyp_1340)).1 _
    have d3 := zmod_le_lem_112 hq rfl (J' (e.up π)) IsIdealCoeffSumIffPred h_step_hyp_53584
    have h_step_hyp_30910 : dist ((add (tensorLiouvilleDef_10 (e₂.IsZmodEqPred4 a) (e₂.convex_measure_prop_lem_1014 (core_arithmetic_eq_lem_8276 e ha π)) IsIdealCoeffSumIffPred.toArtinGaloisNs814.toConvexMeasureNs1988)
        (tensorLiouvilleDef_10 (e₂.IsZmodEqPred38 a) (e₂.convex_measure_prop_lem_1780 (core_arithmetic_eq_lem_8276 e ha π)) (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988)).Y
          fun o => W o (.inl π)) (x' (.inl π)) ≤ 20 * sc.e := by
      refine (convex_measure_le_lem_2110 _ _ _).trans ?_
      rw [dist_comm]
      exact d3
    have h_le_hyp_5908 : dist ((polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R'' fun v => zmodZmodDef_190 e Q h_step_hyp_23598 (ν v) (.inl π)).Y
        fun o => Z o (.inl π)) ((add (tensorLiouvilleDef_10 (e₂.IsZmodEqPred4 a) (e₂.convex_measure_prop_lem_1014 (core_arithmetic_eq_lem_8276 e ha π)) IsIdealCoeffSumIffPred.toArtinGaloisNs814.toConvexMeasureNs1988)
        (tensorLiouvilleDef_10 (e₂.IsZmodEqPred38 a) (e₂.convex_measure_prop_lem_1780 (core_arithmetic_eq_lem_8276 e ha π)) (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988)).Y
          fun o => W o (.inl π)) ≤ δ₀ + o₁ sc + 30 / t := by
      rw [← hex]
      exact d2
    calc dist (x (.inl π)) (x' (.inl π)) ≤ _ := dist_triangle4 _ _ _ _
      _ ≤ (4 * (2 * sc.e) + 4 / t) + (δ₀ + o₁ sc + 30 / t) + 20 * sc.e := add_le_add (add_le_add d1 h_le_hyp_5908) h_step_hyp_30910
      _ = h_step_hyp_47230 := by rw [h_step_hyp_60346]; ring
  have h_step_hyp_54020 : ∀ i, dist (x (.inr i)) (x' (.inr i)) ≤ C := by
    intro i
    have h_step_hyp_14122 : MatrixLinearNs1134 fun o => Z o (.inr i) := h_step_hyp_21332.1 (.inr i)
    have h_integrable_hyp_114 : MatrixLinearNs1134 fun o => W o (.inr i) := h_le_hyp_8298.1 (.inr i)
    have d1 := convex_measure_eq_of_inj_lem_52 hν h_step_hyp_36812 core_arithmetic_exists_lem_758 htp ((h_step_hyp_23598 (e (Sum.inr i))).toArtinGaloisNs814.toConvexMeasureNs1988)
      (convex_measure_prop_lem_838 (h_step_hyp_23598 (e (Sum.inr i))) htp (R := R') (by nlinarith)) _ h_step_hyp_14122
    have h_step_hyp_52262 : (fun o => Z o (.inr i)) = fun o =>
        (((W o (.inr i) : ZMod (e.matrix_linear_prop_lem_860 a Q (e (Sum.inr i))))).val : ZMod (Q (e (Sum.inr i)))) := by
      funext o
      exact zmod_eq_lem_724 e Q a wi (X' o) i
    have d2 := zmod_le_lem_112 (combinatorics_graph_eq_lem_2910 e Q a i).symm (hst i) (h_step_hyp_23598 (e (Sum.inr i))) (J' (e (Sum.inr i))) h_integrable_hyp_114
    rw [← h_step_hyp_52262] at d2
    calc dist (x (.inr i)) (x' (.inr i)) ≤ _ := dist_triangle _ _ _
      _ ≤ (2 * sc.e + 22 / t) + 20 * sc.e := add_le_add d1 d2
      _ = C := by rw [h_step_hyp_33144]; ring
  have hsum : ∑ β, dist (x β) (x' β) ^ 2 ≤ P * h_step_hyp_47230 ^ 2 + I * C ^ 2 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ π, dist (x (.inl π)) (x' (.inl π)) ^ 2 ≤ ∑ h_step_hyp_26946 : Pl, h_step_hyp_47230 ^ 2 :=
      Finset.sum_le_sum fun π _ => pow_le_pow_left₀ dist_nonneg (h_step_hyp_52800 π) 2
    have h2 : ∑ i, dist (x (.inr i)) (x' (.inr i)) ^ 2 ≤ ∑ _i : h_step_hyp_49496, C ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (h_step_hyp_54020 i) 2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2
    linarith
  obtain ⟨h_eq_hyp_8246⟩ := hPl
  have h_ne_zero_hyp_1368 : 0 ≤ h_step_hyp_47230 := dist_nonneg.trans (h_step_hyp_52800 h_eq_hyp_8246)
  have val_fld_5594 : 0 ≤ C := by rw [h_step_hyp_33144]; positivity
  have h_sum_hyp_6 : dist (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') ≤ Real.sqrt P * h_step_hyp_47230 + Real.sqrt I * C := by
    rw [← Real.sqrt_sq dist_nonneg, h_step_hyp_47926.1]
    exact (Real.sqrt_le_sqrt hsum).trans (sqrt_le_lem_66 (by positivity) (by positivity) h_ne_zero_hyp_1368 val_fld_5594)
  have hnum := sqrt_le_lem_216 P I hP1 h_lt_hyp_36 matrix_linear_exists_lem_1318 h_eq_hyp_9818
  have hL : (polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
        tensorLiouvilleDef_10 (e.wittSubspaceDef_454 (ν v)) (e.core_arithmetic_prop_lem_1088 (ν v)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_23598 α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y h_step_hyp_12612 =
      (polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (zmodZmodDef_190 e Q h_step_hyp_23598 (ν v))).Y Z :=
    combinatorics_graph_eq_of_inj_lem_10 hν _ t R fun v => combinatorics_graph_eq_lem_5186 e Q h_step_hyp_23598 (ν v) h_step_hyp_12612 hXe
  have h_poly_hyp_88 := core_arithmetic_eq_of_zmod_lem_78 e ha h_step_hyp_62716 h_step_hyp_57006 X' hX'
  have hmid : dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun β => polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => zmodZmodDef_190 e Q h_step_hyp_23598 (ν v) β).Y Z)
      ((ConvexMeasureNs1988.coreArithmeticDef_34 (IsAbsZmodEqPred6 e ha h_step_hyp_62716 h_step_hyp_57006)).Y W) ≤ Real.sqrt P * h_step_hyp_47230 + Real.sqrt I * C := h_sum_hyp_6
  have hcast : (Fintype.card σ : ℝ) = 2 * P + I := by rw [h_card_le_hyp_88]; push_cast; ring
  have h_step_hyp_44044 : (Fintype.card (Pl ⊕ h_step_hyp_49496) : ℝ) = P + I := by rw [h_card_le_hyp_32, h_step_hyp_60768]; push_cast; ring
  have h_step_hyp_50034 : dist ((polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (zmodZmodDef_190 e Q h_step_hyp_23598 (ν v))).Y Z)
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun β => polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => zmodZmodDef_190 e Q h_step_hyp_23598 (ν v) β).Y Z) ≤
      (4 * sc.e + 22 / t) * (P + I) := by
    have h := hpi
    rw [h_step_hyp_44044] at h
    have : (2 * (2 * sc.e) + 22 / (t : ℝ)) * (P + I) = (4 * sc.e + 22 / t) * (P + I) := by ring
    rw [← this]
    exact h
  show dist ((polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
        tensorLiouvilleDef_10 (e.wittSubspaceDef_454 (ν v)) (e.core_arithmetic_prop_lem_1088 (ν v)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_23598 α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y h_step_hyp_12612)
      ((zmodDef_262 e ha h_step_hyp_62716 h_step_hyp_57006).Y X') ≤ _
  rw [hL, h_poly_hyp_88, hcast]
  have hsplit : Real.sqrt P * h_step_hyp_47230 = Real.sqrt P * (δ₀ + o₁ sc + 30 / t) + Real.sqrt P * (28 * sc.e + 4 / t) := by
    rw [h_step_hyp_60346]; ring
  have h_eq_hyp_6180 := dist_triangle ((polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (zmodZmodDef_190 e Q h_step_hyp_23598 (ν v))).Y Z)
    ((ConvexMeasureNs1988.coreArithmeticDef_34 fun β => polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => zmodZmodDef_190 e Q h_step_hyp_23598 (ν v) β).Y Z)
    ((ConvexMeasureNs1988.coreArithmeticDef_34 (IsAbsZmodEqPred6 e ha h_step_hyp_62716 h_step_hyp_57006)).Y W)
  rw [h_step_hyp_33144] at hmid
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphNs1058
