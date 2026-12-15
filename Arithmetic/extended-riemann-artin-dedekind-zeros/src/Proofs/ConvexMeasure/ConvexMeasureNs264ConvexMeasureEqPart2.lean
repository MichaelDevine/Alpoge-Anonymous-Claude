module
public import Proofs.ConvexMeasure.ConvexMeasureNs264PrimeZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs188Zmod382
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs264ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs188PolynomialRings182
public import Proofs.ConvexMeasure.ConvexMeasureNs2076MeasurableExists14
public import Proofs.ConvexMeasure.ConvexMeasureNs1190MeasurableExistsPred2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs264
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ConvexMeasureNs1190

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}

private theorem convex_measure_eq_lem_2514 (X Y : ℝ → ℝ≥0) (i : Fin (r + 1)) :
    primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 X) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 Y) i = AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 ((r - (i : ℕ)) • X + Y) := by
  funext m
  simp only [primeZmodDef, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
  split_ifs <;> simp

private theorem convex_measure_prop_of_measurable_lem_58 {X Y : ℝ → ℝ≥0} (hX : IsMeasurableExistsPred2 X) (hY : IsMeasurableExistsPred2 Y) :
    IsConvexMeasureEqPred56 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 X) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 Y)) := by
  intro i
  rw [convex_measure_eq_lem_2514]
  obtain ⟨hXm, IsFinrankSubmoduleExistsPred4, hBX⟩ := hX
  obtain ⟨h_log_le_hyp_598, matrixDef_280, val_fld_1154⟩ := hY
  refine AnalyticZeroFree.Cone.convex_measure_prop_of_measurable_lem_60 ((hXm.const_smul _).add h_log_le_hyp_598) ⟨(r - (i : ℕ)) • IsFinrankSubmoduleExistsPred4 + matrixDef_280, fun μ => ?_⟩ le_rfl
  simp only [Pi.add_apply, Pi.smul_apply]
  exact add_le_add (by gcongr; exact hBX μ) (val_fld_1154 μ)

private theorem sum_le_lem_90 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n a b :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

private theorem sum_eq_lem_2420 {κ : Type} [Fintype κ] (U : κ → Set ℝ) (μ : κ → ℝ) {a : AbsAbsStruct r}
    (f : Fin (r + 1) → ℝ → ℝ≥0) (ha : ∀ i, a i = AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (f i)) (i : Fin (r + 1)) :
    ∑ k, convexMeasureDef_830 (polynomialRingsDef_182 a (μ k)) (U k) i =
      AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, (f i (μ k) / (μ k).toNNReal) • artinGaloisDef_1432 (U k)) := by
  funext m x
  simp only [Finset.sum_apply, convexMeasureDef_830, polynomialRingsDef_182, ha, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
  split_ifs <;> simp [Finset.sum_apply]

private theorem sum_eq_lem_388 {κ : Type} [Fintype κ] (U : κ → Set ℝ) (μ : κ → ℝ) (X Y : ℝ → ℝ≥0) (k : ℕ) :
    ∑ j, ((k • X + Y) (μ j) / (μ j).toNNReal) • artinGaloisDef_1432 (U j) =
      k • ∑ j, (X (μ j) / (μ j).toNNReal) • artinGaloisDef_1432 (U j) + ∑ j, (Y (μ j) / (μ j).toNNReal) • artinGaloisDef_1432 (U j) := by
  funext x
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_div, add_mul, mul_div_assoc, mul_assoc]

private theorem mvpoly_poly_deriv_ne_zero_lem_2 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hω : ∀ v, IsMeasurableExistsPred2 (ω v)) (hc : ∀ v, IsMeasurableExistsPred2 (c v)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (κ : Type) (_ : Fintype κ) (U : κ → Set ℝ) (a b : OnePoint (ZMod p) → κ → ℝ≥0),
      (∀ k, IsOpen (U k) ∧ U k ⊆ matrix_linear_eq_lem_80 p ∧ ∃ lam : ℝ≥0, ConvexMeasureSitesNs2 p (artinGaloisDef_1432 (U k)) lam) ∧
      Pairwise (Function.onFun Disjoint U) ∧
      (∀ v, ∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)) i)
        (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, a v k • artinGaloisDef_1432 (U k))) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, b v k • artinGaloisDef_1432 (U k))) i) ≤ δ) ∧
      (∀ v, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p 1 (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, a v k • artinGaloisDef_1432 (U k))) ≤ δ) ∧
      (∀ v, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p 1 (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, b v k • artinGaloisDef_1432 (U k))) ≤ δ) := by
  let A : Fin 3 × OnePoint (ZMod p) → AbsAbsStruct r := fun j =>
    if j.1 = 0 then primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω j.2)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c j.2))
    else if j.1 = 1 then fun _ => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω j.2) else fun _ => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c j.2)
  have h_ne_zero_hyp_1368 : ∀ v, A (0, v) = primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)) := fun v => by
    simp [A]
  have hA1 : ∀ v, A (1, v) = fun _ => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v) := fun v => by simp [A]
  have hA2 : ∀ v, A (2, v) = fun _ => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v) := fun v => by simp [A]
  have hst : ∀ {X : ℝ → ℝ≥0}, IsMeasurableExistsPred2 X → AnalyticZeroFree.ConvexMeasureNs1910 1 (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 X) := fun hX =>
    AnalyticZeroFree.Cone.convex_measure_prop_of_measurable_lem_60 hX.1 hX.2 le_rfl
  have hA : ∀ j, IsConvexMeasureEqPred56 1 (A j) := by
    rintro ⟨t, v⟩
    fin_cases t
    · simp only [Fin.zero_eta]; rw [h_ne_zero_hyp_1368]; exact convex_measure_prop_of_measurable_lem_58 (hω v) (hc v)
    · simp only [Fin.mk_one]; rw [hA1]; exact fun _ => hst (hω v)
    · rw [show ((⟨2, by omega⟩ : Fin 3), v) = ((2 : Fin 3), v) from rfl, hA2]; exact fun _ => hst (hc v)
  obtain ⟨κ, hκ, U, μ, hU, hdisj, -, -, happ⟩ := witt_subspace_le_of_matrix_zmod_lem (p := p) hW A hA hδ
  refine ⟨κ, hκ, U, fun v k => ω v (μ k) / (μ k).toNNReal, fun v k => c v (μ k) / (μ k).toNNReal,
    hU, hdisj, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · beta_reduce
    have h := happ (0, v)
    have e : ∀ i, ∑ k, convexMeasureDef_830 (polynomialRingsDef_182 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v))) (μ k)) (U k) i =
        primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • artinGaloisDef_1432 (U k)))
          (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • artinGaloisDef_1432 (U k))) i := fun i => by
      rw [sum_eq_lem_2420 U μ (fun i => (r - (i : ℕ)) • ω v + c v) (fun i => convex_measure_eq_lem_2514 _ _ i),
        convex_measure_eq_lem_2514, sum_eq_lem_388]
    rw [h_ne_zero_hyp_1368] at h
    simp only [e] at h
    exact h
  · beta_reduce
    have h := happ (1, v)
    have e : ∀ i, ∑ k, convexMeasureDef_830 (polynomialRingsDef_182 (fun _ : Fin (r + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (μ k)) (U k) i =
        AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • artinGaloisDef_1432 (U k)) := fun i =>
      sum_eq_lem_2420 U μ (fun _ => ω v) (fun _ => rfl) i
    rw [hA1] at h
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h0 := sum_le_lem_90 (p := p) 1 (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v))
      (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • artinGaloisDef_1432 (U k)))
    have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    push_cast at h
    nlinarith
  · beta_reduce
    have h := happ (2, v)
    have e : ∀ i, ∑ k, convexMeasureDef_830 (polynomialRingsDef_182 (fun _ : Fin (r + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)) (μ k)) (U k) i =
        AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • artinGaloisDef_1432 (U k)) := fun i =>
      sum_eq_lem_2420 U μ (fun _ => c v) (fun _ => rfl) i
    rw [hA2] at h
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h0 := sum_le_lem_90 (p := p) 1 (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v))
      (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • artinGaloisDef_1432 (U k)))
    have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    push_cast at h
    nlinarith

omit [Fact p.Prime] in
private theorem sum_prop_lem_78 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ matrix_linear_eq_lem_80 p) (a : κ → ℝ≥0) : IsMeasurableExistsPred2 (∑ k, a k • artinGaloisDef_1432 (U k)) := by
  refine ⟨?_, ∑ k, a k * (p : ℝ≥0), fun μ => ?_⟩
  · have h := Finset.measurable_sum (f := fun k => a k • artinGaloisDef_1432 (U k)) Finset.univ fun k _ =>
      (measurable_real_toNNReal.indicator (hU k).1.measurableSet).const_smul (a k)
    convert h using 1
    funext μ
    simp [Finset.sum_apply]
  rw [Finset.sum_apply]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, artinGaloisDef_1432]
  gcongr
  by_cases h : μ ∈ U k
  · have h' := (hU k).2 h
    rw [hW.1 p] at h'
    rw [Set.indicator_of_mem h, Real.toNNReal_le_iff_le_coe]
    exact_mod_cast h'.2.le
  · rw [Set.indicator_of_notMem h]
    exact bot_le

private theorem core_arithmetic_le_lem_1876 (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (j : ℕ) :
    0 ≤ bound p r N ω c j :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fact p.Prime] in
private theorem zmod_lt_lem_12 (f g : ℝ → ℝ≥0) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f - g) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p f - AnalyticZeroFree.core_arithmetic_prop_lem_2 p g := by
  funext μ
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator, Pi.sub_apply]
  split_ifs <;> simp

omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_280 {n : ℕ} {a b : AbsAbsStruct r} (h : ∀ i m, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i m) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i m))
    (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) (v : Node2) : IsAbsZmodPropPred8 S n a Z v = IsAbsZmodPropPred8 S n b Z v := by
  have hc : ∀ (c d : ℕ → ℝ → ℝ≥0), (∀ m, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (d m)) → ∀ E : towerBound → ZMod (p ^ n),
      AnalyticZeroFree.primeZmodDef_20 S n c E = AnalyticZeroFree.primeZmodDef_20 S n d E := by
    intro c d hcd E
    have e : ∀ m, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m - c (m + 1)) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (d m - d (m + 1)) := fun m => by
      rw [zmod_lt_lem_12, zmod_lt_lem_12, hcd, hcd]
    simp only [AnalyticZeroFree.primeZmodDef_20, e]
  have hm : ∀ (c d : AbsAbsStruct r), (∀ i m, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i m) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (d i m)) →
      ∀ E : towerBound → Fin (r + 1) → ZMod (p ^ n), AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n c E = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n d E := by
    intro c d hcd E
    simp only [AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem]
    congr 1
    funext i
    exact hc _ _ (hcd i) _
  cases v with
  | none => exact hm _ _ (fun i m => h (Fin.rev i) m) _
  | some v => exact hm _ _ h _

omit [Fact p.Prime] in
private theorem convex_measure_eq_lem_3206 (X Y : ℝ → ℝ≥0) (i : Fin (r + 1)) (m : ℕ) :
    AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 X) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 Y) i m) =
      AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p X)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p Y)) i m) := by
  funext μ
  simp only [primeZmodDef, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
private theorem convex_measure_prop_lem_100 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {f : ℝ → ℝ≥0} (hf : ConvexMeasureNs1140 p f) :
    IsMeasurableExistsPred2 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) := by
  obtain ⟨hm, B, hB⟩ := hf
  refine ⟨hm.indicator (by rw [hW.1 p]; exact measurableSet_Ioo), B, fun μ => ?_⟩
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator]
  split_ifs with h
  · rw [hW.1 p] at h
    exact hB ⟨μ, ⟨h.1.le, h.2⟩, rfl⟩
  · exact bot_le

private theorem convex_measure_eq_of_zmod_lem_448 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    bound p r N (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)) 0 =
      bound p r N (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ω v)))
        (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v))) 0 := by
  unfold bound
  refine setIntegral_congr_fun (by rw [hW.1 p]; exact measurableSet_Ioo) fun μ hμ => ?_
  simp [AnalyticZeroFree.Cone.zmodZmodDef_270, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]

private theorem card_le_of_sum_zmod_lem (N : Finset (OnePoint (ZMod p))) (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → Node2)
    (y : OnePoint (ZMod p) → W.M.F) (s : OnePoint (ZMod p)) {a a' : OnePoint (ZMod p) → AbsAbsStruct r}
    (ha : ∀ v, IsConvexMeasureEqPred56 1 (a v)) (ha' : ∀ v, IsConvexMeasureEqPred56 1 (a' v)) {δ : ℝ}
    (h : ∀ v, ∑ i, AnalyticZeroFree.Cone.finrankSubmoduleLogDef p 1 (a v i) (a' v i) ≤ δ) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S 1 (a v) (zmodDef_382 ι r) (ℓ v) ⊞₂ y v) s) ≤
      norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S 1 (a' v) (zmodDef_382 ι r) (ℓ v) ⊞₂ y v) s) + N.card * √δ := by
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (zmodDef_382 (p := p) ι r) := ConvexMeasureNs560.convex_measure_eq_lem_6850
  have hd : dist (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S 1 (a v) (zmodDef_382 ι r) (ℓ v) ⊞₂ y v) s)
      (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S 1 (a' v) (zmodDef_382 ι r) (ℓ v) ⊞₂ y v) s) ≤ N.card * √δ := by
    refine (ConvexMeasureNs524.sum_le_of_zmod_lem_40 N _ _ s).trans ?_
    calc ∑ v ∈ N, dist (IsAbsZmodPropPred8 S 1 (a v) (zmodDef_382 ι r) (ℓ v) ⊞₂ y v) (IsAbsZmodPropPred8 S 1 (a' v) (zmodDef_382 ι r) (ℓ v) ⊞₂ y v)
        ≤ ∑ _v ∈ N, √δ := Finset.sum_le_sum fun v _ => by
          refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
          rw [dist_self, add_zero]
          have e := ConvexMeasureNs2076.sum_eq_lem_2230 S IsConvexMeasureExistsPred82 (ha v) (ha' v) (ℓ v)
          rw [← Real.sqrt_sq dist_nonneg, e]
          exact Real.sqrt_le_sqrt (h v)
      _ = N.card * √δ := by simp
  have e1 : ∀ x : W.M.F, norm_integral_eq_of_measurable_lem x = dist x 0 := fun x => rfl
  rw [e1, e1]
  linarith [dist_triangle (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S 1 (a v) (zmodDef_382 ι r) (ℓ v) ⊞₂ y v) s)
    (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S 1 (a' v) (zmodDef_382 ι r) (ℓ v) ⊞₂ y v) s) 0]

private theorem convex_measure_le_lem_2080 {a b C : ℝ} (hC : 0 ≤ C) (h : ∀ δ : ℝ, 0 < δ → a ≤ b + C * δ) :
    a ≤ b := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hδ : 0 < ε / (C + 1) := by positivity
  have h1 := h _ hδ
  have h2 : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

private theorem matrix_linear_prop_of_matrix_lem (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, IsMeasurableExistsPred2 (ω v)) (hc : ∀ v, IsMeasurableExistsPred2 (c v))
    (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → Node2) (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v)
    {Δ : Type} {Z' : towerBound → Δ} (hZ' : (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))).IsConvexMeasureLePred66 Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z' (y v)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)))
            (zmodDef_382 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)) 0 +
        norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
  set F := norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)))
        (zmodDef_382 ι r) (ℓ v) ⊞₂ y v) s) with hF
  set G := bound p r N (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)) 0 with hG
  set Y := norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 with hY
  have hF0 : 0 ≤ F := dist_nonneg
  have h_ne_zero_hyp_1506 : 0 ≤ G := core_arithmetic_le_lem_1876 N _ _ 0
  have h_mem_hyp_2608 : 0 ≤ Y := sq_nonneg _
  set K : ℝ := 4 * ((r : ℝ) + 1) ^ 3 * (N.card : ℝ) ^ 2 with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have key : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      F ^ 2 ≤ (1 + ε) ^ 2 * G + (1 + ε) * Y + ((1 + ε) * (1 + ε⁻¹) * K + (1 + ε⁻¹) * (N.card : ℝ) ^ 2) * δ := by
    intro ε hε δ hδ
    obtain ⟨κ, _, U, a, b, hU, hdisj, hT, hA, hB⟩ := mvpoly_poly_deriv_ne_zero_lem_2 (r := r) hW ω c hω hc hδ
    have hA' : ∀ v, IsMeasurableExistsPred2 (∑ k, a v k • artinGaloisDef_1432 (U k)) := fun v =>
      sum_prop_lem_78 hW U (fun k => ⟨(hU k).1, (hU k).2.1⟩) (a v)
    have hB' : ∀ v, IsMeasurableExistsPred2 (∑ k, b v k • artinGaloisDef_1432 (U k)) := fun v =>
      sum_prop_lem_78 hW U (fun k => ⟨(hU k).1, (hU k).2.1⟩) (b v)
    have h1 := card_le_of_sum_zmod_lem S N ι ℓ y s
      (a := fun v => primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)))
      (a' := fun v => primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, a v k • artinGaloisDef_1432 (U k)))
        (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, b v k • artinGaloisDef_1432 (U k))))
      (fun v => convex_measure_prop_of_measurable_lem_58 (hω v) (hc v)) (fun v => convex_measure_prop_of_measurable_lem_58 (hA' v) (hB' v)) hT
    have h2 := convex_measure_prop_of_disjoint_zmod_lem_2 S hW U hU hdisj N a b ι ℓ hℓ hZ' hy s
    have h3 := convex_measure_prop_of_zmod_lem_50 (r := r) hW N hω hc hA' hB' hA hB hε
    have h4 := (pow_le_pow_left₀ hF0 h1 2).trans (convex_measure_le_lem_1178 _ _ hε)
    have h5 : ((N.card : ℝ) * √δ) ^ 2 = (N.card : ℝ) ^ 2 * δ := by rw [mul_pow, Real.sq_sqrt hδ.le]
    rw [h5] at h4
    have prop_fld_734 : 0 ≤ 1 + ε := by linarith
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h2 prop_fld_734
    have h7 := mul_le_mul_of_nonneg_left h3 prop_fld_734
    linarith
  have step : ∀ ε : ℝ, 0 < ε → F ^ 2 ≤ (1 + ε) ^ 2 * G + (1 + ε) * Y := fun ε hε => by
    have h_step_hyp_32868 : 0 ≤ 1 + ε⁻¹ := by have := inv_pos.2 hε; linarith
    exact convex_measure_le_lem_2080 (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_step_hyp_32868) hK0)
      (mul_nonneg h_step_hyp_32868 (sq_nonneg _))) (key ε hε)
  have h_step_hyp_59642 : 0 ≤ 3 * G + Y := by linarith
  refine convex_measure_le_lem_2080 h_step_hyp_59642 fun ε hε => ?_
  have hm0 : 0 < min ε 1 := lt_min hε one_pos
  have hm1 : min ε 1 ≤ 1 := min_le_right _ _
  have matrix_linear_eq_zero_lem_508 : min ε 1 ≤ ε := min_le_left _ _
  have h := step _ hm0
  have h_dvd_hyp_98 := mul_le_mul_of_nonneg_right matrix_linear_eq_zero_lem_508 h_step_hyp_59642
  have h_eq_hyp_32 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hm0.le h_ne_zero_hyp_1506)
  linarith

theorem convex_measure_eq_of_zmod_lem_26 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, ConvexMeasureNs1140 p (ω v)) (hc : ∀ v, ConvexMeasureNs1140 p (c v))
    (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → Node2) (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v)
    {Δ : Type} {Z' : towerBound → Δ} (hZ' : (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))).IsConvexMeasureLePred66 Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z' (y v)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)))
            (zmodDef_382 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)) 0 +
        norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
  have hL : (fun v => IsAbsZmodPropPred8 S 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)))
        (zmodDef_382 ι r) (ℓ v) ⊞₂ y v) = (fun v => IsAbsZmodPropPred8 S 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ω v)))
        (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v)))) (zmodDef_382 ι r) (ℓ v) ⊞₂ y v) := funext fun v => by
    rw [convex_measure_eq_of_zmod_lem_280 S (convex_measure_eq_lem_3206 (ω v) (c v))]
  rw [hL, convex_measure_eq_of_zmod_lem_448 hW N ω c]
  exact matrix_linear_prop_of_matrix_lem S hW N _ _ (fun v => convex_measure_prop_lem_100 hW (hω v)) (fun v => convex_measure_prop_lem_100 hW (hc v)) ι ℓ hℓ hZ' hy s

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs264
