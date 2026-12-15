module

public import Proofs.ConvexMeasure.ConvexMeasureFrameNsFrameIntegrablePrimeEqPart2

public import Proofs.ConvexMeasure.ConvexMeasureFrameNsThreeHomPart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

private theorem integrable_eq_zero_lem : ConvexMeasureNs1140 p 0 :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; exact le_rfl⟩⟩

private theorem convex_measure_eq_lem_2016 {γ : ℝ → NNReal} (c : NNReal) (hγ : ConvexMeasureNs1140 p γ) :
    ConvexMeasureNs1140 p (c • γ) := by
  obtain ⟨C, hC⟩ := hγ.2
  exact ⟨hγ.1.const_smul c, ⟨c * C, by
    rintro _ ⟨μ, hμ, rfl⟩
    exact mul_le_mul' le_rfl (hC ⟨μ, hμ, rfl⟩)⟩⟩

private theorem convex_measure_prop_lem_514 {γ γ' : ℝ → NNReal} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') :
    ConvexMeasureNs1140 p (γ + γ') := by
  obtain ⟨C, hC⟩ := hγ.2
  obtain ⟨C', hC'⟩ := hγ'.2
  exact ⟨hγ.1.add hγ'.1, ⟨C + C', by
    rintro _ ⟨μ, hμ, rfl⟩
    exact add_le_add (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)⟩⟩

private theorem abs_zmod_ne_zero_lem (t : OnePoint (ZMod p)) : zmodZmodDef_6 t ≠ t := by
  induction t using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty 0
  | coe x => exact OnePoint.infty_ne_coe x

private theorem matrix_linear_ne_zero_of_zmod_lem_20 (s : OnePoint (ZMod p)) : absZmodDef_34 s ≠ 0 := by
  simpa using (lin_indep_zmod_eq_lem_14 (abs_zmod_ne_zero_lem s).symm).ne_zero 0

private theorem polynomial_rings_eq_lem_3152 (B : ConvexMeasureNs198 p M) {γ γ' : ℝ → NNReal} (hγ : ConvexMeasureNs1140 p γ)
    (hγ' : ConvexMeasureNs1140 p γ') (t : OnePoint (ZMod p)) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 B (γ + γ') t = PlacedTensorLiouville.CoreArithmeticNs3666.box (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t) (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' t) :=
  ConvexMeasureNs198.convex_measure_eq_lem_6122 B hγ hγ' (matrix_linear_ne_zero_of_zmod_lem_20 t)

private theorem matrix_linear_eq_lem_4900 (B : ConvexMeasureNs198 p M) {γ : ℝ → NNReal} (hγ : ConvexMeasureNs1140 p γ) (c : NNReal)
    (t : OnePoint (ZMod p)) : matrix_linear_prop_of_mvpoly_poly_lem_16 B (c • γ) t = c • matrix_linear_prop_of_mvpoly_poly_lem_16 B γ t :=
  ConvexMeasureNs198.convex_measure_eq_lem_2454 B hγ c (matrix_linear_ne_zero_of_zmod_lem_20 t)

private theorem sum_le_of_zmod_lem_40 (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : dist (zmodDef_6 p N z s) (zmodDef_6 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have h := sum_eq_zero_lem_60 p (Finset.map (linear_recurrence_le_lem p) N) (fun v => z (Function.invFun (linear_recurrence_le_lem p) v))
    (fun v => z' (Function.invFun (linear_recurrence_le_lem p) v)) (linear_recurrence_le_lem p s)
  simp only [Finset.sum_map, Function.leftInverse_invFun (linear_recurrence_le_lem p).injective _] at h
  exact h

private theorem convex_measure_prop_of_zmod_lem_94 (N : Finset (OnePoint (ZMod p))) {z : OnePoint (ZMod p) → M.F}
    (s : OnePoint (ZMod p)) {n n' : M.F} (hn : PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureShiftNs n n')
    (hz : ∀ v ∈ N, PlacedTensorLiouville.CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (z v)) : PlacedTensorLiouville.CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (zmodDef_6 p N z s) := by
  refine (hn.convex_measure_iff_lem_44).mp (convex_measure_prop_lem_498 p _ _ _ hn fun v core_arithmetic_eq_lem_15176 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp core_arithmetic_eq_lem_15176
  rw [Function.leftInverse_invFun (linear_recurrence_le_lem p).injective u]
  exact (hn.convex_measure_iff_lem_44).mpr (hz u hu)

private theorem card_eq_of_zmod_lem_4 (N : Finset (OnePoint (ZMod p))) {z : OnePoint (ZMod p) → M.F}
    (s : OnePoint (ZMod p)) {n n' : M.F} (hn : PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureShiftNs n n')
    (hz : ∀ v ∈ N, PlacedTensorLiouville.CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (z v)) (c : NNReal) :
    zmodDef_6 p N (fun v => PlacedTensorLiouville.CoreArithmeticNs3666.box (z v) (c • n)) s =
      PlacedTensorLiouville.CoreArithmeticNs3666.box (zmodDef_6 p N z s) (((N.card : NNReal) * c) • n) := by
  have h := sum_mem_lem_820 p (Finset.map (linear_recurrence_le_lem p) N) (fun v => z (Function.invFun (linear_recurrence_le_lem p) v))
    (linear_recurrence_le_lem p s) hn (fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp core_arithmetic_eq_lem_15176
      rw [Function.leftInverse_invFun (linear_recurrence_le_lem p).injective u]
      exact (hn.convex_measure_iff_lem_44).mpr (hz u hu)) (fun _ => c)
  simpa [zmodDef_6, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using h

private theorem convex_measure_eq_lem_3876 {B : ConvexMeasureNs198 p M} {γ : ℝ → NNReal}
    (hγ : ConvexMeasureNs1140 p γ) {y : M.F} (hy : ConvexMeasureFrameNs.MatrixLinearProductsNs B γ y) :
    IsConvexMeasureEqPred28 (fun v => ConvexMeasureFrameNs.convex_measure_eq_lem_6218 B γ (Function.invFun (linear_recurrence_le_lem p) v)) y := by
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (linear_recurrence_le_lem p u) = u :=
    Function.leftInverse_invFun (linear_recurrence_le_lem p).injective
  have h0 : Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) =
      ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hinv ((0 : ZMod p) : OnePoint (ZMod p))]; congr 1
    exact congrArg Option.some (map_zero (algebraMap (ZMod p) (AlgClosureLoc6 p))).symm
  have h1 : Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) =
      ((1 : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hinv ((1 : ZMod p) : OnePoint (ZMod p))]; congr 1
  have hi : Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (OnePoint.infty : OnePoint (AlgClosureLoc6 p)) =
      OnePoint.infty := by
    rw [← hinv OnePoint.infty]; congr 1
  have matrix_linear_le_lem_662 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by
    simp
  refine ⟨?_, ?_, ?_⟩ <;> simp only [h0, h1, hi]
  · exact MatrixLinearProductsNs.matrix_linear_prop_lem_2008 hγ hy matrix_linear_le_lem_662
  · exact MatrixLinearProductsNs.matrix_linear_prop_lem_2008 hγ hy (OnePoint.coe_ne_infty _)
  · exact MatrixLinearProductsNs.matrix_linear_prop_lem_2008 hγ hy (OnePoint.coe_ne_infty _)

private theorem card_eq_of_zmod_lem_14 {B : ConvexMeasureNs198 p M} {γ : ℝ → NNReal} (hγ : ConvexMeasureNs1140 p γ)
    {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : NNReal) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, ConvexMeasureFrameNs.MatrixLinearProductsNs B γ (y v))
    (s : OnePoint (ZMod p)) :
    zmodDef_6 p N (fun v => PlacedTensorLiouville.CoreArithmeticNs3666.box (ω • ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v) (y v)) s =
      PlacedTensorLiouville.CoreArithmeticNs3666.box
        (PlacedTensorLiouville.CoreArithmeticNs3666.box ((((N.card : NNReal) * ω - zmodZmodDef_264 N ω) / 2) • ConvexMeasureFrameNs.V B γ)
          (zmodZmodDef_264 N ω • ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ (val_exists_lem N ω s)))
        (zmodDef_6 p N y s) := by
  have h_eq_hyp_6854 : PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureShiftNs (ConvexMeasureFrameNs.V B γ) (ConvexMeasureFrameNs.V' B γ) :=
    matrix_linear_ne_zero_lem_712 B hγ
  have h_step_hyp_4362 : ∀ v, PlacedTensorLiouville.CoreArithmeticNs3666.ConvexMeasureNs1122 (ConvexMeasureFrameNs.V B γ) (ConvexMeasureFrameNs.V' B γ)
      (ConvexMeasureFrameNs.convex_measure_eq_lem_6218 B γ v) := fun v => (matrix_linear_prop_lem_1964 B hγ hγ v).1
  have coreArithmeticDef_1500 : ∀ v ∈ N, PlacedTensorLiouville.CoreArithmeticNs3666.ConvexMeasureNs1122 (ConvexMeasureFrameNs.V B γ) (ConvexMeasureFrameNs.V' B γ) (y v) :=
    fun v core_arithmetic_eq_lem_15176 => MatrixLinearProductsNs.matrix_linear_prop_lem_1964 hγ (hy v core_arithmetic_eq_lem_15176)
  have matrixLinearDef_1242 : ∀ (c : NNReal) v, c • ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v =
      PlacedTensorLiouville.CoreArithmeticNs3666.box (c • ConvexMeasureFrameNs.convex_measure_eq_lem_6218 B γ v) ((c * (1 / 2)) • ConvexMeasureFrameNs.V B γ) := by
    intro c v
    rw [← (matrix_linear_eq_lem_5148 B hγ v).1, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5054, smul_smul]
  have hz : ∀ v ∈ N, PlacedTensorLiouville.CoreArithmeticNs3666.ConvexMeasureNs1122 (ConvexMeasureFrameNs.V B γ) (ConvexMeasureFrameNs.V' B γ)
      (PlacedTensorLiouville.CoreArithmeticNs3666.box (ω • ConvexMeasureFrameNs.convex_measure_eq_lem_6218 B γ v) (y v)) :=
    fun v core_arithmetic_eq_lem_15176 => PlacedTensorLiouville.CoreArithmeticNs3666.ConvexMeasureNs1122.box h_eq_hyp_6854 ((h_step_hyp_4362 v).smul ω) (coreArithmeticDef_1500 v core_arithmetic_eq_lem_15176)
  have val_fld_5684 : ∀ v ∈ N, PlacedTensorLiouville.CoreArithmeticNs3666.box (ω • ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v) (y v) =
      PlacedTensorLiouville.CoreArithmeticNs3666.box (PlacedTensorLiouville.CoreArithmeticNs3666.box (ω • ConvexMeasureFrameNs.convex_measure_eq_lem_6218 B γ v) (y v))
        ((ω * (1 / 2)) • ConvexMeasureFrameNs.V B γ) := fun v core_arithmetic_eq_lem_15176 => by
    rw [matrixLinearDef_1242]
    exact matrix_linear_eq_lem_1116 h_eq_hyp_6854 ((h_step_hyp_4362 v).smul ω) (coreArithmeticDef_1500 v core_arithmetic_eq_lem_15176) _
  rw [convex_measure_eq_lem_7684 N s val_fld_5684, card_eq_of_zmod_lem_4 N s h_eq_hyp_6854 hz]
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (linear_recurrence_le_lem p u) = u :=
    Function.leftInverse_invFun (linear_recurrence_le_lem p).injective
  have h_eq_hyp_6180 := convex_measure_eq_of_zmod_lem_234 p (convex_measure_eq_lem_1214 B)
    (matrix_linear_eq_lem_12798 hγ hI) N
    (fun v => y (Function.invFun (linear_recurrence_le_lem p) v))
    (fun v core_arithmetic_eq_lem_15176 => by simpa only [hinv] using convex_measure_eq_lem_3876 hγ (hy v core_arithmetic_eq_lem_15176))
    (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
  simp only [hinv] at h_eq_hyp_6180
  change zmodDef_6 p N (fun v => PlacedTensorLiouville.CoreArithmeticNs3666.box (ω • ConvexMeasureFrameNs.convex_measure_eq_lem_6218 B γ v) (y v)) s =
    PlacedTensorLiouville.CoreArithmeticNs3666.box (zmodZmodDef_264 N ω • ConvexMeasureFrameNs.convex_measure_eq_lem_6218 B γ (val_exists_lem N ω s)) (zmodDef_6 p N y s) at h_eq_hyp_6180
  have hA := (h_step_hyp_4362 (val_exists_lem N ω s)).smul (zmodZmodDef_264 N ω)
  have hY := convex_measure_prop_of_zmod_lem_94 N s h_eq_hyp_6854 coreArithmeticDef_1500
  rw [h_eq_hyp_6180, matrixLinearDef_1242, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5090 (_ • ConvexMeasureFrameNs.V B γ),
    (PlacedTensorLiouville.CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_7110 h_eq_hyp_6854 hA _ _).1,
    ← matrix_linear_eq_lem_1116 h_eq_hyp_6854 hA hY]
  have hle : zmodZmodDef_264 N ω ≤ (N.card : NNReal) * ω := by
    simpa [Finset.sum_const, nsmul_eq_mul] using sum_le_lem_710 N fun _ => ω
  congr 3
  rw [← NNReal.coe_inj]
  push_cast [NNReal.coe_sub hle]
  ring

private theorem zmod_eq_zero_lem_82 (B : ConvexMeasureNs198 p M) : ConvexMeasureFrameNs.V B 0 = 0 := by
  have h := convex_measure_ne_lem_114 B (integrable_eq_zero_lem (p := p)) 0
  rwa [zero_smul, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at h

private theorem convex_measure_mem_of_zmod_lem_18 (B : ConvexMeasureNs198 p M) {γ : ℝ → NNReal} (hγ : ConvexMeasureNs1140 p γ)
    (v : OnePoint (ZMod p)) :
    ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v ∈ PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2600 (IsAbsZmodZmodExistsPred B fun _ => v) := by
  classical
  have h_eq_hyp_5914 : MatrixLinearNs364 (fun _ : ℝ => v) 0 (fun t => if t = v then γ else 0) := by
    refine ⟨integrable_eq_zero_lem, fun t => ?_, fun t μ hμ => ?_⟩
    · split_ifs
      exacts [hγ, integrable_eq_zero_lem]
    · split_ifs at hμ with h
      · exact h.symm
      · exact absurd rfl hμ
  have h := MatrixLinearNs364.convex_measure_mem_lem_12 B h_eq_hyp_5914
  rw [MatrixLinearNs364.convex_measure_eq_lem_7366 B h_eq_hyp_5914 (s := v)
    fun u hu μ _ => by simp [hu]] at h
  simpa [zmod_eq_zero_lem_82, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2438] using h

private theorem convex_measure_prop_of_measurable_lem_86 {q : ℕ} {κ : ℝ → ℕ} (hκ : Measurable κ) (n : ℕ) :
    ConvexMeasureNs1140 q ((κ ⁻¹' {n}).indicator Real.toNNReal) := by
  refine ⟨measurable_real_toNNReal.indicator (hκ (measurableSet_singleton n)), ⟨(q : NNReal), ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ κ ⁻¹' {n}
  · simpa [h, Real.toNNReal_le_iff_le_coe] using hμ.2.le
  · simp [h]

private noncomputable def convexMeasureDef_364 (B : ConvexMeasureNs198 p M) (g : MatrixLinearNs2728 p) : ConvexMeasureNs198 p M :=
  { B with
    φ := B.φ.comp (B.a.hom g)
    matrixLinearDef_900 := fun ι _ S => (B.matrixLinearDef_900 ι _).trans (B.a.matrixLinearDef_900 g ι S) }

private theorem zmod_eq_lem_618 (B : ConvexMeasureNs198 p M) (g : MatrixLinearNs2728 p) (γ : ℝ → NNReal) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) :
    (convexMeasureDef_364 B g).F γ d = B.F γ ((g : ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p) d) := by
  unfold ConvexMeasureNs198.F
  split_ifs with h
  · exact congrArg (PlacedTensorLiouville.ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit)) ((B.B.convex_measure_ne_zero_lem_166 ⟨γ, h⟩).prop_fld_178 g d hd)
  · rfl

private theorem zmod_eq_lem_830 (B : ConvexMeasureNs198 p M) (g : MatrixLinearNs2728 p) (γ : ℝ → NNReal) {φ : PolynomialRingsNs232 p}
    (hφ : MatrixLinearNs2146 p φ) :
    (convexMeasureDef_364 B g).H γ φ =
      B.H γ (φ ∘ₗ ((g : ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p).symm : ArtinGaloisStruct14 p →ₗ[ZMod p] ArtinGaloisStruct14 p)) := by
  unfold ConvexMeasureNs198.H
  split_ifs with h
  · exact congrArg (PlacedTensorLiouville.ConvexMeasureNs826.matrix_linear_prop_lem_2170 B.φ (B.matrixLinearDef_900 Unit)) ((B.B.convex_measure_ne_zero_lem_166 ⟨γ, h⟩).prop_fld_2368 g φ hφ)
  · rfl

private theorem zmod_prop_lem_10 (g : MatrixLinearNs2728 p) {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) :
    MatrixLinearNs2146 p (φ ∘ₗ ((g : ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p).symm : ArtinGaloisStruct14 p →ₗ[ZMod p] ArtinGaloisStruct14 p)) := by
  refine ⟨fun h0 => hφ.1 (LinearMap.ext fun v => ?_), ?_⟩
  · have h1 := LinearMap.congr_fun h0 ((g : ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p) v)
    simpa using h1
  · filter_upwards [hφ.2, (g⁻¹).2] with n hn hg
    have hg' : (g : ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p).symm (e p n) = e p n := hg
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hg', hn]

private theorem matrix_linear_eventually_lem_168 (v : ArtinGaloisStruct14 p) : ∀ᶠ n in atTop, v n = 0 := by
  rw [← Nat.cofinite_eq_atTop]
  exact v.support.finite_toSet.eventually_cofinite_notMem.mono fun n hn => by simpa using hn

private theorem supp_zmod_ne_zero_lem (i j : ℕ) : e p i j = if i = j then 1 else 0 := by
  simp [e, Finsupp.single_apply]

private def zmodDef (ψ : PolynomialRingsNs232 p) (w : ArtinGaloisStruct14 p) (hw : ψ w = 0) : ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p where
  toFun v := v + ψ v • w
  invFun v := v - ψ v • w
  map_add' u v := by simp only [map_add, add_smul]; abel
  map_smul' c v := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
  left_inv v := by simp only [map_add, map_smul, hw, smul_eq_mul, mul_zero, add_zero, add_sub_cancel_right]
  right_inv v := by simp only [map_sub, map_smul, hw, smul_eq_mul, mul_zero, sub_zero, sub_add_cancel]

private def IsConvexMeasureEventuallyPred (ψ : PolynomialRingsNs232 p) (w : ArtinGaloisStruct14 p) (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0) : MatrixLinearNs2728 p :=
  ⟨zmodDef ψ w hw, by
    change ∀ᶠ n in atTop, e p n + ψ (e p n) • w = e p n
    filter_upwards [hψ] with n hn
    rw [hn, zero_smul, add_zero]⟩

private theorem convex_measure_eq_lem_6408 {ψ : PolynomialRingsNs232 p} {w : ArtinGaloisStruct14 p} (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0)
    (v : ArtinGaloisStruct14 p) : (IsConvexMeasureEventuallyPred ψ w hw hψ).1 v = v + ψ v • w := rfl

private theorem convex_measure_eq_lem_2056 {ψ : PolynomialRingsNs232 p} {w : ArtinGaloisStruct14 p} (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0)
    {m : ℕ} (hm : w m = 0) : IsAbsZmodEqPred2 (IsConvexMeasureEventuallyPred ψ w hw hψ) (IsZmodEventuallyPred p m) = IsZmodEventuallyPred p m := by
  refine LinearMap.ext fun v => ?_
  change (v - ψ v • w) m = v m
  simp [hm]

private theorem det_exists_of_lin_indep_matrix_lem (i : ℕ) {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : ∀ᶠ n in atTop, φ (e p n) = 0)
    (hd : φ d = 1) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p i) = d ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p i) = φ ∧
      (∀ j < i, φ (e p j) = 0 → g.1 (e p j) = e p j) ∧
      (∀ᶠ m in atTop, g.1 (e p m) = e p m) ∧ ∀ᶠ m in atTop, IsAbsZmodEqPred2 g (IsZmodEventuallyPred p m) = IsZmodEventuallyPred p m := by
  obtain ⟨k, hik, hdk, h_eq_hyp_1516⟩ :=
    ((eventually_gt_atTop i).and ((matrix_linear_eventually_lem_168 d).and hφ)).exists
  have hik' : i ≠ k := hik.ne
  have h1 : IsZmodEventuallyPred p i (e p k) = 0 := by simp [matrix_linear_eq_lem_896, hik']
  have h_eventually_hyp_200 : ∀ᶠ n in atTop, IsZmodEventuallyPred p i (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [matrix_linear_eq_lem_896, hn.ne]
  let t₁ := IsConvexMeasureEventuallyPred (IsZmodEventuallyPred p i) (e p k) h1 h_eventually_hyp_200
  let ψ : PolynomialRingsNs232 p := φ + (1 - φ (e p i)) • IsZmodEventuallyPred p k
  have hψ : ∀ v, ψ v = φ v + (1 - φ (e p i)) * v k := fun v => rfl
  have h2 : ψ (d - (e p i + e p k)) = 0 := by
    rw [hψ]
    simp only [map_sub, map_add, hd, h_eq_hyp_1516, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      hdk, supp_zmod_ne_zero_lem, hik', ↓reduceIte]
    ring
  have h_eventually_hyp_126 : ∀ᶠ n in atTop, ψ (e p n) = 0 := by
    filter_upwards [hφ, eventually_gt_atTop k] with n hn matrix_linear_eq_lem_14132
    simp [hψ, hn, supp_zmod_ne_zero_lem, matrix_linear_eq_lem_14132.ne']
  let t₂ := IsConvexMeasureEventuallyPred ψ (d - (e p i + e p k)) h2 h_eventually_hyp_126
  have h_step_hyp_26996 : ∀ j, j ≠ i → j ≠ k → φ (e p j) = 0 → (t₂ * t₁).1 (e p j) = e p j := by
    intro j hji hjk h_step_hyp_37758
    change t₂.1 (t₁.1 (e p j)) = e p j
    rw [convex_measure_eq_lem_6408, convex_measure_eq_lem_6408]
    simp [matrix_linear_eq_lem_896, Ne.symm hji, hψ, h_step_hyp_37758, supp_zmod_ne_zero_lem, hjk]
  have hg₁ : (t₂ * t₁).1 (e p i) = d := by
    change t₂.1 (t₁.1 (e p i)) = d
    have hs : IsZmodEventuallyPred p i (e p i) = 1 := by simp [matrix_linear_eq_lem_896]
    have hc : ψ (e p i + e p k) = 1 := by
      rw [hψ]
      simp only [map_add, h_eq_hyp_1516, Finsupp.coe_add, Pi.add_apply, supp_zmod_ne_zero_lem, hik', ↓reduceIte]
      ring
    rw [convex_measure_eq_lem_6408, convex_measure_eq_lem_6408, hs, one_smul, hc, one_smul, add_sub_cancel]
  let χ : PolynomialRingsNs232 p := IsZmodEventuallyPred p i - φ ∘ₗ (t₂ * t₁).1.toLinearMap
  have h3 : χ (e p i) = 0 := by
    change IsZmodEventuallyPred p i (e p i) - φ ((t₂ * t₁).1 (e p i)) = 0
    rw [hg₁, hd]
    simp [matrix_linear_eq_lem_896]
  have h_eventually_hyp_140 : ∀ᶠ n in atTop, χ (e p n) = 0 := by
    filter_upwards [hφ, eventually_gt_atTop k] with n hn matrix_linear_eq_lem_14132
    change IsZmodEventuallyPred p i (e p n) - φ ((t₂ * t₁).1 (e p n)) = 0
    rw [h_step_hyp_26996 n (hik.trans matrix_linear_eq_lem_14132).ne' matrix_linear_eq_lem_14132.ne' hn, hn]
    simp [matrix_linear_eq_lem_896, (hik.trans matrix_linear_eq_lem_14132).ne]
  let t₃ := IsConvexMeasureEventuallyPred χ (e p i) h3 h_eventually_hyp_140
  have hfix : ∀ j, j ≠ i → j ≠ k → φ (e p j) = 0 → (t₂ * t₁ * t₃).1 (e p j) = e p j := by
    intro j hji hjk h_step_hyp_37758
    change (t₂ * t₁).1 (t₃.1 (e p j)) = e p j
    have : χ (e p j) = 0 := by
      change IsZmodEventuallyPred p i (e p j) - φ ((t₂ * t₁).1 (e p j)) = 0
      rw [h_step_hyp_26996 j hji hjk h_step_hyp_37758, h_step_hyp_37758]
      simp [matrix_linear_eq_lem_896, Ne.symm hji]
    rw [convex_measure_eq_lem_6408, this, zero_smul, add_zero, h_step_hyp_26996 j hji hjk h_step_hyp_37758]
  refine ⟨t₂ * t₁ * t₃, ?_, ?_, ?_, ?_, ?_⟩
  · change (t₂ * t₁).1 (t₃.1 (e p i)) = d
    rw [convex_measure_eq_lem_6408, h3, zero_smul, add_zero, hg₁]
  · refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := (t₂ * t₁ * t₃).1.surjective v
    change IsZmodEventuallyPred p i ((t₂ * t₁ * t₃).1.symm ((t₂ * t₁ * t₃).1 w)) = φ ((t₂ * t₁).1 (t₃.1 w))
    rw [LinearEquiv.symm_apply_apply, convex_measure_eq_lem_6408, map_add, map_smul, hg₁, map_add, map_smul, hd]
    change IsZmodEventuallyPred p i w = φ ((t₂ * t₁).1 w) + (IsZmodEventuallyPred p i w - φ ((t₂ * t₁).1 w)) • 1
    rw [smul_eq_mul, mul_one, add_sub_cancel]
  · intro j hj h_step_hyp_37758
    exact hfix j hj.ne (hj.trans hik).ne h_step_hyp_37758
  · filter_upwards [hφ, eventually_gt_atTop k] with m hm artin_galois_eq_lem_8704
    exact hfix m (hik.trans artin_galois_eq_lem_8704).ne' artin_galois_eq_lem_8704.ne' hm
  · filter_upwards [matrix_linear_eventually_lem_168 d, eventually_gt_atTop k] with m hdm artin_galois_eq_lem_8704
    have hmi : i ≠ m := (hik.trans artin_galois_eq_lem_8704).ne
    change IsAbsZmodEqPred2 t₂ (IsAbsZmodEqPred2 t₁ (IsAbsZmodEqPred2 t₃ (IsZmodEventuallyPred p m))) = IsZmodEventuallyPred p m
    rw [convex_measure_eq_lem_2056 _ _ (by simp [supp_zmod_ne_zero_lem, hmi]), convex_measure_eq_lem_2056 _ _ (by simp [supp_zmod_ne_zero_lem, artin_galois_eq_lem_8704.ne]),
      convex_measure_eq_lem_2056 _ _ (by simp [hdm, supp_zmod_ne_zero_lem, hmi, artin_galois_eq_lem_8704.ne])]

private theorem convex_measure_eq_of_lin_indep_zmod_lem_8 {d d' : ArtinGaloisStruct14 p} (matrixLinearDef_1242 : LinearIndependent (ZMod p) ![d, d']) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = d ∧ g.1 (e p 1) = d' := by
  rw [LinearIndependent.pair_iff] at matrixLinearDef_1242
  obtain ⟨l, hl⟩ : ∃ l, d l ≠ 0 := by
    by_contra h
    push Not at h
    have core_arithmetic_exists_lem_828 : d = 0 := Finsupp.ext fun l => by simpa using h l
    exact one_ne_zero (matrixLinearDef_1242 1 0 (by simp [core_arithmetic_exists_lem_828])).1
  have hφ : ((d l)⁻¹ • IsZmodEventuallyPred p l) d = 1 := inv_mul_cancel₀ hl
  have h_eventually_hyp_174 : ∀ᶠ n in atTop, ((d l)⁻¹ • IsZmodEventuallyPred p l) (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop l] with n hn
    simp [matrix_linear_eq_lem_896, hn.ne]
  obtain ⟨g₂, hg₂, -, -, -, -⟩ := det_exists_of_lin_indep_matrix_lem 0 h_eventually_hyp_174 hφ
  obtain ⟨u, rfl⟩ := g₂.1.surjective d'
  have coeff_ne_zero_of_val_lem : u - u 0 • e p 0 ≠ 0 := by
    intro h
    have hu : u 0 • e p 0 = u := (sub_eq_zero.1 h).symm
    have := (matrixLinearDef_1242 (u 0) (-1) (by rw [← hg₂, ← map_smul, hu, neg_one_smul, add_neg_cancel])).2
    exact one_ne_zero (neg_eq_zero.1 this)
  obtain ⟨l', hl'⟩ : ∃ l', (u - u 0 • e p 0) l' ≠ 0 := by
    by_contra h
    push Not at h
    exact coeff_ne_zero_of_val_lem (Finsupp.ext fun l => by simpa using h l)
  have h_ne_zero_hyp_656 : l' ≠ 0 := by
    rintro rfl
    simp [supp_zmod_ne_zero_lem] at hl'
  have hχ : (((u - u 0 • e p 0) l')⁻¹ • IsZmodEventuallyPred p l') (u - u 0 • e p 0) = 1 := inv_mul_cancel₀ hl'
  have h_diff_eventually_hyp : ∀ᶠ n in atTop, (((u - u 0 • e p 0) l')⁻¹ • IsZmodEventuallyPred p l') (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop l'] with n hn
    simp [matrix_linear_eq_lem_896, hn.ne]
  obtain ⟨h, hh₁, -, hfix, -, -⟩ := det_exists_of_lin_indep_matrix_lem 1 h_diff_eventually_hyp hχ
  have hh₀ : h.1 (e p 0) = e p 0 := hfix 0 one_pos (by simp [matrix_linear_eq_lem_896, h_ne_zero_hyp_656])
  have ht : IsZmodEventuallyPred p 1 (u 0 • e p 0) = 0 := by simp [matrix_linear_eq_lem_896]
  have h_eventually_hyp_36 : ∀ᶠ n in atTop, IsZmodEventuallyPred p 1 (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    simp [matrix_linear_eq_lem_896, hn.ne]
  refine ⟨g₂ * h * IsConvexMeasureEventuallyPred (IsZmodEventuallyPred p 1) (u 0 • e p 0) ht h_eventually_hyp_36, ?_, ?_⟩
  · change g₂.1 (h.1 (e p 0 + IsZmodEventuallyPred p 1 (e p 0) • (u 0 • e p 0))) = d
    simp [matrix_linear_eq_lem_896, hh₀, hg₂]
  · change g₂.1 (h.1 (e p 1 + IsZmodEventuallyPred p 1 (e p 1) • (u 0 • e p 0))) = g₂.1 u
    have hs : IsZmodEventuallyPred p 1 (e p 1) = 1 := by simp [matrix_linear_eq_lem_896]
    rw [hs, one_smul, map_add, hh₁, map_smul, hh₀, sub_add_cancel]


def polynomial_rings_prop_of_mvpoly_poly_lem_412 (γ : ℝ → ℝ≥0) : M.F := field B (hom (ArtinGaloisStruct12 N) γ) fun t => hom (abelian_heights_eq_lem_3072 N s t) γ

def derivDef_6 (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := val_exists_lem N (γ μ / μ.toNNReal) s

theorem convex_measure_eq_lem_5962 (hγ : ConvexMeasureNs1140 p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    MatrixLinearNs364 (derivDef_6 N s γ') (hom (ArtinGaloisStruct12 N) γ) fun t => hom (abelian_heights_eq_lem_3072 N s t) γ := by
  refine ⟨ConvexMeasureThreeNs.convex_measure_eq_lem_3674 (card_prop_lem_12 N) hγ,
    fun t => ConvexMeasureThreeNs.convex_measure_eq_lem_3674 (card_prop_lem_16 N s t) hγ, fun t μ hμ => ?_⟩
  obtain ⟨h0, ht⟩ := convex_measure_ne_zero_lem_44 N s t hμ
  simp only [derivDef_6]
  rw [← h μ h0]
  exact ht

theorem convex_measure_eq_zero_lem_160 (hγ : ConvexMeasureNs1140 p γ) : MatrixLinearNs364 (derivDef_6 N s γ) (hom (ArtinGaloisStruct12 N) γ) fun t => hom (abelian_heights_eq_lem_3072 N s t) γ := by
  exact convex_measure_eq_lem_5962 N s hγ fun _ _ => rfl

theorem convex_measure_eq_lem_1348 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    MatrixLinearNs364 (derivDef_6 N s (γ + γ')) (hom (ArtinGaloisStruct12 N) γ) (fun t => hom (abelian_heights_eq_lem_3072 N s t) γ) ∧
      MatrixLinearNs364 (derivDef_6 N s (γ + γ')) (hom (ArtinGaloisStruct12 N) γ') fun t => hom (abelian_heights_eq_lem_3072 N s t) γ' := by
  refine ⟨convex_measure_eq_lem_5962 N s hγ fun μ hμ => ?_, convex_measure_eq_lem_5962 N s hγ' fun μ hμ => ?_⟩
  · simp [(mul_eq_zero.mp (h0 μ)).resolve_left hμ]
  · simp [(mul_eq_zero.mp (h0 μ)).resolve_right hμ]

theorem complex_analytic_eq_lem_464 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s (γ + γ') = polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ ⊞₂ polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ' := by
  obtain ⟨h1, h2⟩ := convex_measure_eq_lem_1348 N s hγ hγ' h0
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_412, polynomial_rings_prop_of_mvpoly_poly_lem_412, polynomial_rings_prop_of_mvpoly_poly_lem_412, ← MatrixLinearNs364.convex_measure_eq_lem_6656 B h1 h2,
    ConvexMeasureThreeNs.abs_lt_lem_426 (card_prop_lem_12 N) h0]
  congr 1
  funext t
  exact ConvexMeasureThreeNs.abs_lt_lem_426
    (card_prop_lem_16 N s t) h0

theorem convex_measure_eq_lem_5866 {I : Set ℝ} (hγ : ConvexMeasureNs1140 p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s (ω • γ) = ArtinGaloisStruct12 N ω • V B γ ⊞₂ zmodZmodDef_264 N ω • matrix_linear_prop_of_mvpoly_poly_lem_16 B γ (val_exists_lem N ω s) := by
  have h_eq_hyp_5914 := convex_measure_eq_lem_5962 N s (convex_measure_eq_lem_2016 ω hγ) (γ' := ω • γ) fun _ _ => rfl
  have hhom : ∀ f : NNReal → NNReal, f 0 = 0 → hom f (ω • γ) = f ω • γ := fun f hf => by
    subst hI
    exact convex_measure_eq_lem_1504 f hf ω I
  have val_fld_2332 : ∀ t, hom (abelian_heights_eq_lem_3072 N s t) (ω • γ) = abelian_heights_eq_lem_3072 N s t ω • γ := fun t =>
    hhom _ (card_prop_lem_16 N s t).zero
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_412, MatrixLinearNs364.convex_measure_eq_lem_7366 B h_eq_hyp_5914 (s := val_exists_lem N ω s)
    fun u hu μ _ => ?_]
  · rw [hhom _ (card_prop_lem_12 N).zero, val_fld_2332,
      convex_measure_ne_lem_114 B hγ, matrix_linear_eq_lem_4900 B hγ]
    simp [abelian_heights_eq_lem_3072]
  · rw [val_fld_2332]
    simp [abelian_heights_eq_lem_3072, Ne.symm hu]

private theorem complex_analytic_eq_lem_942 (B : ConvexMeasureNs198 p M) (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) :
    polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s 0 = 0 := by
  have h := convex_measure_eq_lem_5866 B N s integrable_eq_zero_lem (Set.indicator_empty _).symm (0 : NNReal)
  rw [zero_smul, (card_prop_lem_12 N).zero,
    card_abs_eq_zero_lem_6 N, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_22,
    PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2852] at h
  exact h

theorem core_arithmetic_prop_of_zmod_lem_58 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ) (polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have key : ∀ f : NNReal → NNReal, ConvexMeasureThreeNs (N.card : NNReal) f → ∀ μ ∈ Set.Ico 1 (p : ℝ),
      |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε := fun f hf μ hμ => by
    have h1 := ConvexMeasureThreeNs.prime_abs_le_lem_10 (γ := γ) (γ' := γ') hf
      (by linarith [hμ.1] : (0 : ℝ) < μ)
    push_cast at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact MatrixLinearNs364.card_zmod_le_of_abs_lem B (convex_measure_eq_lem_5962 N s hγ fun _ _ => rfl)
    (convex_measure_eq_lem_5962 N s hγ' fun _ _ => rfl) (by positivity)
    (key _ (card_prop_lem_12 N))
    fun t => key _ (card_prop_lem_16 N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.ConvexMeasureNs1268 (y v))

def ConvexMeasureNs22 (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  zmodDef_6 p N (fun v => matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v ⊞₂ y v) s = polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ ⊞₂ zmodDef_6 p N y s

theorem convex_measure_eq_lem_1054 : ConvexMeasureNs22 B N s y 0 := by
  have hl : ∀ v, B.F 0 (absZmodDef_34 v) = 0 := fun v =>
    abs_eq_zero_lem_248 B integrable_eq_zero_lem (matrix_linear_ne_zero_of_zmod_lem_20 v) fun _ _ => rfl
  simp only [ConvexMeasureNs22, ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16, hl, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2438, complex_analytic_eq_lem_942]

include hy

theorem ConvexMeasureNs22.convex_measure_prop_lem_552 {I : Set ℝ} (hγ : ConvexMeasureNs1140 p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : ConvexMeasureNs1140 p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : ConvexMeasureNs22 B N s y γ') : ConvexMeasureNs22 B N s y (ω • γ + γ') := by
  have h_eq_hyp_8266 := convex_measure_eq_lem_2016 ω hγ
  have h_deriv_hyp_28 : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_comm (γ μ), h0 μ, mul_zero]
  have val_fld_5684 : ∀ v ∈ N, PlacedTensorLiouville.CoreArithmeticNs3666.box (ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B (ω • γ + γ') v) (y v) =
      PlacedTensorLiouville.CoreArithmeticNs3666.box (ω • ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v)
        (PlacedTensorLiouville.CoreArithmeticNs3666.box (ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' v) (y v)) := fun v core_arithmetic_eq_lem_15176 => by
    rw [polynomial_rings_eq_lem_3152 B h_eq_hyp_8266 hγ' v, ← matrix_linear_eq_lem_4900 B hγ ω v]
    exact PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2600.convex_measure_eq_lem_18 (convex_measure_mem_of_zmod_lem_18 B h_eq_hyp_8266 v)
      (PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2600.abs_le_lem_984 (convex_measure_mem_of_zmod_lem_18 B hγ' v))
      (abs_zmod_eq_lem_12 (hy v core_arithmetic_eq_lem_15176) _)
  have hpos : ∀ v ∈ N, MatrixLinearProductsNs B γ (PlacedTensorLiouville.CoreArithmeticNs3666.box (ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' v) (y v)) := fun v core_arithmetic_eq_lem_15176 =>
    MatrixLinearProductsNs.box (matrix_linear_eq_lem_6376 hγ' hγ h0 v)
      (matrix_linear_eq_zero_lem_924 hγ (hy v core_arithmetic_eq_lem_15176))
  have hX : PlacedTensorLiouville.CoreArithmeticNs3666.box ((((N.card : NNReal) * ω - zmodZmodDef_264 N ω) / 2) • V B γ)
      (zmodZmodDef_264 N ω • ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ (val_exists_lem N ω s)) = polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s (ω • γ) :=
    (convex_measure_eq_lem_5866 B N s hγ hI ω).symm
  have hY : zmodDef_6 p N (fun v => PlacedTensorLiouville.CoreArithmeticNs3666.box (ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' v) (y v)) s =
      PlacedTensorLiouville.CoreArithmeticNs3666.box (polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ') (zmodDef_6 p N y s) := h
  obtain ⟨h1, h2⟩ := convex_measure_eq_lem_1348 N s h_eq_hyp_8266 hγ' h_deriv_hyp_28
  unfold ConvexMeasureNs22
  rw [convex_measure_eq_lem_7684 N s val_fld_5684, card_eq_of_zmod_lem_14 hγ hI ω N hpos s, hX,
    hY, complex_analytic_eq_lem_464 B N s h_eq_hyp_8266 hγ' h_deriv_hyp_28]
  exact (PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2600.convex_measure_eq_lem_18 (MatrixLinearNs364.convex_measure_mem_lem_12 B h1)
    (PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2600.abs_le_lem_984 (MatrixLinearNs364.convex_measure_mem_lem_12 B h2))
    (abs_zmod_eq_lem_12
      ((ConvexMeasureNs198.abs_ne_zero_lem_122 B).fib N y s hy) _)).symm

theorem convex_measure_lt_of_measurable_lem_2 {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    ConvexMeasureNs1140 p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      ConvexMeasureNs22 B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero =>
    have h : (fun μ => if κ μ < 0 then c (κ μ) * μ.toNNReal else 0) = (0 : ℝ → NNReal) := by
      funext μ
      simp
    rw [h]
    exact ⟨integrable_eq_zero_lem, convex_measure_eq_lem_1054 B N s⟩
  | succ n ih =>
    have h : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal +
          fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with hl | he | hg
      · simp [hl, Nat.lt_succ_of_lt hl, hl.ne]
      · simp [he]
      · simp [show ¬ κ μ < n + 1 by omega, show κ μ ≠ n by omega, show ¬ κ μ < n by omega]
    rw [h]
    have hb := convex_measure_prop_of_measurable_lem_86 (q := p) hκ n
    refine ⟨convex_measure_prop_lem_514 (convex_measure_eq_lem_2016 _ hb) ih.1,
      ConvexMeasureNs22.convex_measure_prop_lem_552 B N s hy hb rfl (c n) ih.1 (fun μ => ?_) ih.2⟩
    by_cases hμ : κ μ = n <;> simp [hμ]

omit hy [Fact p.Prime] in
theorem measurable_abs_exists_lem_4 (hγ : ConvexMeasureNs1140 p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨fun μ => ⌊(γ μ : ℝ) / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1, ?_, fun μ hμ => ?_⟩
  · exact Nat.measurable_floor.comp
      (hγ.1.coe_nnreal_real.div (measurable_const.mul measurable_id))
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  have prop_fld_1140 : (0 : ℝ) < δ := hδ
  have h_step_hyp_1354 : 0 < (δ : ℝ) * μ := mul_pos prop_fld_1140 hμ0
  have hx0 : 0 ≤ (γ μ : ℝ) / (δ * μ) := div_nonneg (NNReal.coe_nonneg _) h_step_hyp_1354.le
  have h_step_hyp_6172 : (γ μ : ℝ) ≤ C := NNReal.coe_le_coe.mpr (hC ⟨μ, hμ, rfl⟩)
  have val_fld_5594 : (0 : ℝ) ≤ C := C.2
  refine ⟨Nat.lt_succ_of_le (Nat.floor_le_floor ?_), ?_⟩
  · rw [div_le_div_iff₀ h_step_hyp_1354 prop_fld_1140]
    have h1 : (γ μ : ℝ) * δ ≤ C * δ := mul_le_mul_of_nonneg_right h_step_hyp_6172 prop_fld_1140.le
    have h2 : (C : ℝ) * δ ≤ C * (δ * μ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right prop_fld_1140.le hμ.1) val_fld_5594
    linarith
  · have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ))
    rw [le_div_iff₀ h_step_hyp_1354] at h1
    rw [div_lt_iff₀ h_step_hyp_1354] at h2
    rw [abs_of_nonneg (by linarith)]
    nlinarith [hμ.2]

theorem convex_measure_eq_lem_62 (hγ : ConvexMeasureNs1140 p γ) : ConvexMeasureNs22 B N s y γ := by
  set R := √(B.m.real Set.univ)
  set k : ℝ := (Fintype.card (OnePoint (ZMod p)) : ℝ)
  set K : ℝ := (p : ℝ) * (N.card * R) + (2 + k) * (N.card * p * R) with h_step_hyp_26958
  have hK : 0 ≤ K := by positivity
  have key : ∀ δ : NNReal, 0 < δ →
      dist (zmodDef_6 p N (fun v => PlacedTensorLiouville.CoreArithmeticNs3666.box (ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v) (y v)) s)
        (PlacedTensorLiouville.CoreArithmeticNs3666.box (polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ) (zmodDef_6 p N y s)) ≤ δ * K := by
    intro δ hδ
    obtain ⟨κ, n, hκ, hk⟩ := measurable_abs_exists_lem_4 hγ hδ
    set γ' : ℝ → NNReal := fun μ => if κ μ < n then (κ μ : NNReal) * δ * μ.toNNReal else 0
      with h_step_hyp_16138
    have h_step_hyp_37360 : ConvexMeasureNs1140 p γ' ∧ ConvexMeasureNs22 B N s y γ' :=
      convex_measure_lt_of_measurable_lem_2 B N s hy hκ (fun j => (j : NNReal) * δ) n
    obtain ⟨hγ', hf'⟩ := h_step_hyp_37360
    have hd : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      obtain ⟨hlt, hb⟩ := hk μ hμ
      simp only [h_step_hyp_16138, hlt, ↓reduceIte, NNReal.coe_mul, NNReal.coe_natCast,
        Real.coe_toNNReal _ (by linarith [hμ.1] : (0 : ℝ) ≤ μ)]
      exact hb
    have hε : (0 : ℝ) ≤ δ * p := by positivity
    have hL : dist (zmodDef_6 p N (fun v => PlacedTensorLiouville.CoreArithmeticNs3666.box (ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v) (y v)) s)
        (zmodDef_6 p N (fun v => PlacedTensorLiouville.CoreArithmeticNs3666.box (ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' v) (y v)) s) ≤
          N.card * (δ * p * R) := by
      refine (sum_le_of_zmod_lem_40 N _ _ s).trans ?_
      calc ∑ v ∈ N, dist (PlacedTensorLiouville.CoreArithmeticNs3666.box (ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ v) (y v))
            (PlacedTensorLiouville.CoreArithmeticNs3666.box (ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' v) (y v))
          ≤ ∑ _v ∈ N, δ * p * R := Finset.sum_le_sum fun v _ => by
            refine (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
            rw [dist_self, add_zero]
            exact convex_measure_le_of_abs_lem B hγ hγ' (matrix_linear_ne_zero_of_zmod_lem_20 v) hε hd
        _ = N.card * (δ * p * R) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h_eq_hyp_2992 : dist (PlacedTensorLiouville.CoreArithmeticNs3666.box (polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ') (zmodDef_6 p N y s))
        (PlacedTensorLiouville.CoreArithmeticNs3666.box (polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ) (zmodDef_6 p N y s)) ≤ (2 + k) * (N.card * (δ * p) * R) := by
      refine (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      rw [dist_self, add_zero, dist_comm]
      exact core_arithmetic_prop_of_zmod_lem_58 B N s hγ hγ' hε hd
    have hf'' : zmodDef_6 p N (fun v => PlacedTensorLiouville.CoreArithmeticNs3666.box (ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ' v) (y v)) s =
        PlacedTensorLiouville.CoreArithmeticNs3666.box (polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ') (zmodDef_6 p N y s) := hf'
    calc _ ≤ _ := dist_triangle _ (PlacedTensorLiouville.CoreArithmeticNs3666.box (polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ') (zmodDef_6 p N y s)) _
      _ ≤ N.card * (δ * p * R) + (2 + k) * (N.card * (δ * p) * R) :=
          add_le_add (by rw [← hf'']; exact hL) h_eq_hyp_2992
      _ = δ * K := by rw [h_step_hyp_26958]; ring
  unfold ConvexMeasureNs22
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  have hδ : 0 < (ε / (K + 1)).toNNReal := Real.toNNReal_pos.mpr (by positivity)
  refine (key _ hδ).trans ?_
  rw [Real.coe_toNNReal _ (by positivity), zero_add, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith

omit hy in
theorem convex_measure_eq_lem_5394 (hγ : ConvexMeasureNs1140 p γ) : zmodDef_6 p N (matrix_linear_prop_of_mvpoly_poly_lem_16 B γ) s = polynomial_rings_prop_of_mvpoly_poly_lem_412 B N s γ := by
  have h := convex_measure_eq_lem_62 B N s (y := fun _ => 0)
    (fun _ _ => (ConvexMeasureNs198.abs_ne_zero_lem_122 B).cone.zero) hγ
  have h0 : zmodDef_6 p N (fun _ => (0 : M.F)) s = 0 := sum_eq_zero_lem_204 p _ _
  unfold ConvexMeasureNs22 at h
  simpa only [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2852, h0] using h

omit hy in
theorem core_arithmetic_mem_lem_204 {d d' : ArtinGaloisStruct14 p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : ConvexMeasureNs198 p M, B'.m = B.m ∧
    (∀ y, B.ConvexMeasureNs1268 y → B'.ConvexMeasureNs1268 y) ∧ ∀ γ, ConvexMeasureNs1140 p γ → ∀ v, B.F γ (absZmodDef_44 p d d' v) = matrix_linear_prop_of_mvpoly_poly_lem_16 B' γ v := by
  obtain ⟨g, hg0, hg1⟩ := convex_measure_eq_of_lin_indep_zmod_lem_8 hd
  refine ⟨convexMeasureDef_364 B g, rfl, fun y hy d₁ φ hφ h_diff_hyp_44 => ?_, fun γ _ v => ?_⟩
  · have hd₁ : d₁ ≠ 0 := fun h => h_diff_hyp_44 (by rw [h, map_zero])
    rw [zmod_eq_lem_618 B g 1 hd₁, zmod_eq_lem_830 B g 1 hφ]
    exact hy _ _ (zmod_prop_lem_10 g hφ) (by simpa using h_diff_hyp_44)
  · change B.F γ (absZmodDef_44 p d d' v) = (convexMeasureDef_364 B g).F γ (absZmodDef_34 v)
    rw [zmod_eq_lem_618 B g γ (matrix_linear_ne_zero_of_zmod_lem_20 v)]
    congr 1
    rcases v with _ | t
    · simp [absZmodDef_34, absZmodDef_44, hg1]
    · simp [absZmodDef_34, absZmodDef_44, hg0, hg1]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs
