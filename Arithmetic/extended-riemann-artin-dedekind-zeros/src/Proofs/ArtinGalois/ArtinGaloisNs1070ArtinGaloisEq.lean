module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs2142ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs3072ArtinGaloisLePart2
public import Proofs.ArtinGalois.ArtinGaloisNs820ConvexMeasureMatrix
public import Proofs.ArtinGalois.ArtinGaloisNs2814ArtinGaloisLt
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs318AbsMem8
public import Proofs.ArtinGalois.QuantitativeAbsEq290
public import Proofs.ArtinGalois.ArtinGaloisNs402ArtinGalois1354
public import Proofs.ArtinGalois.ArtinGaloisNs104ArtinGaloisLe
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart7
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1070
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1326

theorem artin_galois_eq_of_zmod_lem_6 {a M N : ℕ} [NeZero a] [NeZero M] (hN : N = a * M) {z z' : ZMod a} {h h' : ZMod M}
    (he : ((z.val + a * h.val : ℕ) : ZMod N) = ((z'.val + a * h'.val : ℕ) : ZMod N)) : z = z' ∧ h = h' := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have bound : ∀ (y : ZMod a) (k : ZMod M), y.val + a * k.val < a * M := fun y k => by
    have hy := ZMod.val_lt y
    have hk := ZMod.val_lt k
    calc y.val + a * k.val < a + a * k.val := by omega
      _ = a * (k.val + 1) := by ring
      _ ≤ a * M := Nat.mul_le_mul_left _ hk
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (bound z h), Nat.mod_eq_of_lt (bound z' h')] at he
  have hz : z.val = z'.val := by
    have := congrArg (· % a) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt z),
      Nat.mod_eq_of_lt (ZMod.val_lt z')] at this
    exact this
  have hh : h.val = h'.val := by
    have := congrArg (· / a) he
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt z),
      Nat.div_eq_of_lt (ZMod.val_lt z'), zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ hz, ZMod.val_injective _ hh⟩

theorem artin_galois_eq_lem_202 (E : SchemesCurvesNs564 L) (r : ℕ) {q : ℕ} (Y : towerBound → convexMeasureDef_696 E.w.D q) (o : towerBound) (j : E.w.D) :
    E.tensor_liouville_le_lem_2 r Y o j = ((Y o j).val : ZMod (E.P ^ r)) := by
  show (((E.w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Y o)) j : ℤ) : ZMod (E.P ^ r)) = _
  rw [artin_galois_eq_lem_6138]
  exact Int.cast_natCast _

end ArtinGaloisNs1326

theorem card_le_lem_800 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → ConvexMeasureNs884 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (E.P ^ r))
      (H : ∀ i, towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.ArtinGaloisNs1154 m (b i) (q i)) → (∀ i, E.ArtinGaloisNs1154 m (c i) (q i)) →
      (∀ i, E.SchemesCurvesNs40 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      MatrixLinearNs1134 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω (i : ι) => D i ω))) (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (fun i => E.zmodDef_134 r (D i) (H i) E.top))) ≤ ∑ i, sumDef_566 m (c i) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cF, hF⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072.artin_galois_le_lem_3760 (L := L)
  refine ⟨k + κ + 3 + cF, ?_⟩
  intro E hE ι _ _ m r b c q _ X D G hι hr _hb hc h_step_hyp_57970 htop hU
  classical
  have hEF : E.ConvexMeasureSitesNs2 cF := hE.mono (by omega)
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ val_fld_588 (by omega : k + κ + 3 + cF ≠ 0)) hE.2.1
  have h_le_hyp_9774 : E.Z ^ κ ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ val_fld_588 (by omega : κ ≤ k + κ + 3 + cF)) hE.2.1
  have h_lt_hyp_1728 : 0 < E.sc.T := by linarith
  set PolynomialRingsNs280 : towerBound → (ι → convexMeasureDef_696 E.w.D (E.P ^ r)) := fun ω i => D i ω with h_step_hyp_24056
  set IsPrimeAbsMemPred : towerBound → (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) := fun ω i => G i ω with h_le_hyp_1668
  set D2 : ι → towerBound → convexMeasureDef_696 E.w.D E.top := fun i => E.zmodDef_134 r (D i) (G i) E.top with val_fld_5152
  set Z := mvpoly_poly_eq_lem_28 PolynomialRingsNs280 IsPrimeAbsMemPred with h_step_hyp_32496
  have hXZ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (i : ι) => X i ω) Z) := hU
  have hZU : MatrixLinearNs1134 Z := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hXZ
  have h_eq_hyp_4346 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z (fun ω (i : ι) => X i ω)) := MatrixLinearNs1134.swap hXZ
  have h_step_hyp_35910 : MatrixLinearNs1134 IsPrimeAbsMemPred := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hZU
  have h_lin_indep_hyp_70 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_step_hyp_20874 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ val_fld_588 (by norm_num)
    exact_mod_cast (hr.trans h_step_hyp_20874).trans (Nat.le_ceil _)
  have hN : E.top = E.P ^ r * E.artinGaloisDef_740 r := by
    unfold SchemesCurvesNs564.top SchemesCurvesNs564.artinGaloisDef_740
    rw [← pow_add, Nat.add_sub_cancel' h_lin_indep_hyp_70]
  let φ : (ι → convexMeasureDef_696 E.w.D (E.P ^ r)) × (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) → (ι → convexMeasureDef_696 E.w.D E.top) :=
    fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨d, h⟩ ⟨d', h'⟩ he
      have key : ∀ i j, d i j = d' i j ∧ h i j = h' i j := fun i j =>
        ArtinGaloisNs1326.artin_galois_eq_of_zmod_lem_6 hN (congrFun (congrFun he i) j)
      simp only [Prod.mk.injEq]
      exact ⟨funext fun i => funext fun j => (key i j).1, funext fun i => funext fun j => (key i j).2⟩
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [hN]
      ring
  have h_step_hyp_44686 : ∀ ω, (fun i => D2 i ω) = φ (Z ω) := by
    intro ω
    funext i j
    show (((E.tensor_liouville_le_lem_2 r (D i) ω j).val + E.P ^ r * (G i ω j).val : ℕ) : ZMod E.top) =
      (((D i ω j).val + E.P ^ r * (G i ω j).val : ℕ) : ZMod E.top)
    rw [ArtinGaloisNs1326.artin_galois_eq_lem_202, ZMod.natCast_zmod_val]
  have h_val_hyp_32 : IsConvexMeasureEqPred184 (fun ω i => D2 i ω) Z := fun ω ω' h =>
    (h_step_hyp_44686 ω).trans ((congrArg φ h).trans (h_step_hyp_44686 ω').symm)
  have h_step_hyp_53518 : IsConvexMeasureEqPred184 Z (fun ω i => D2 i ω) := fun ω ω' h =>
    hφ.1 ((h_step_hyp_44686 ω).symm.trans (h.trans (h_step_hyp_44686 ω')))
  have h_step_hyp_27602 : MatrixLinearNs1134 (fun ω i => D2 i ω) := by
    have h2 := MatrixLinearNs1134.comp hZU (convex_measure_eq_lem_4216 (Equiv.ofBijective φ hφ))
    convert h2 using 1
    funext ω
    exact h_step_hyp_44686 ω
  obtain ⟨h_step_hyp_36640, h_step_hyp_46926⟩ := (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := D2)).1 h_step_hyp_27602
  have h_le_hyp_11730 : 1 ≤ E.Υ :=
    Nat.one_le_iff_ne_zero.2 (by unfold SchemesCurvesNs564.Υ; exact pow_ne_zero _ E.p.1.P.prop.ne_zero)
  have hqt : ∀ i, q i ≤ E.top := fun i => le_trans (Nat.le_mul_of_pos_right _ h_le_hyp_11730) (htop i)
  have hft : ∀ i, E.ArtinGaloisNs1154 m (c i) E.top := fun i => by
    have hs := h_step_hyp_57970 i
    refine (hF E hEF m r (c i) (hc i).1 (hc i).2.2.1 (hc i).2.1 (hc i).2.2.2.1 hr ⟨?_, ?_, Or.inr rfl⟩).1
    · exact hs.1.trans (by exact_mod_cast hqt i)
    · exact hs.2.1.trans (hqt i)
  have h_step_hyp_36928 : ∀ {a : ConvexMeasureNs884 L} {qq : ℕ}, E.ArtinGaloisNs1154 m a qq → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hf.2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun i => E.ℛ.matrix_linear_exists_lem_470 (c i) E.top (D2 i) with hy
  have h_step_hyp_2858 : ∀ i, ConvexMeasureConeNs2 (D2 i) (y i) := fun i => E.ℛ.fix (D2 i) (h_step_hyp_36928 (hft i)) (hft i).2.2.2.2 (h_step_hyp_36640 i)
  have h_le_hyp_5110 : ∀ i, ConvexMeasureConeNs14 (y i) := fun i => E.ℛ.coreArithmeticDef_824 (D2 i) (h_step_hyp_36928 (hft i)) (hft i).2.2.2.2 (h_step_hyp_36640 i)
  set β := core_arithmetic_prop_lem_1546 Finset.univ y with hβ
  set F : ι → E.w.W.M.F := fun i => IsMvpolyPolyIdealEqZeroPred12 E.w.W (D2 i) with h_step_hyp_33128
  have h_step_hyp_12098 : ∀ i, ConvexMeasureConeNs2 (D2 i) (F i) := fun i => convex_measure_eq_lem_6708 (h_step_hyp_36640 i).1
  have h_eq_hyp_7876 : ∀ i, ConvexMeasureConeNs14 (F i) := fun i => (AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_18084 (h := E.w.toConvexMeasureReductionNs) (h_step_hyp_36640 i).1).coreArithmeticDef_824
  have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 E.w.W Z = core_arithmetic_prop_lem_1546 Finset.univ F := by
    rw [PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_5488 h_step_hyp_53518 h_val_hyp_32]
    exact (AnalyticZeroFree.Field.Quantitative.artin_galois_eq_lem_10080 E.w.toConvexMeasureReductionNs h_step_hyp_46926 fun i => (h_step_hyp_36640 i).1).symm
  have h_sum_hyp_258 : tensorLiouvilleDef_126 β (IsMvpolyPolyIdealEqZeroPred12 E.w.W Z) ≤
      ∑ i, sumDef_566 m (c i) + (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    rw [h_step_hyp_45158, ArtinDedekindLSeries.ArtinGaloisNs36.sum_mem_lem_1902 h_step_hyp_27602 y F h_le_hyp_5110 h_eq_hyp_7876 h_step_hyp_2858 h_step_hyp_12098]
    have hi : ∀ i, tensorLiouvilleDef_126 (y i) (F i) ≤ sumDef_566 m (c i) + E.sc.e * E.sc.T ^ 2 := fun i => by
      have h := ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs820.abs_le_lem_1800 E.ℛ (by have := hE.1; omega)
        (by have := hE.1; omega) (h_step_hyp_36928 (hft i)) (hft i).2.2.2.2 (h_step_hyp_36640 i)
      linarith [(abs_le.1 h).2]
    calc ∑ i, tensorLiouvilleDef_126 (y i) (F i) ≤ ∑ i, (sumDef_566 m (c i) + E.sc.e * E.sc.T ^ 2) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_hyp_31176 : ∀ i : ι, H IsPrimeAbsMemPred ≤ E.sc.T ^ 2 := fun i => by
    have hcard : (Fintype.card (ι → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) : ℝ) =
        ((E.artinGaloisDef_740 r : ℝ) ^ Fintype.card E.w.D) ^ Fintype.card ι := by
      simp [Fintype.card_fun, ZMod.card]
    rw [MatrixLinearNs1134.H h_step_hyp_35910, hcard, Real.log_pow, Real.log_pow]
    have h_le_hyp_9654 : E.artinGaloisDef_740 r ≤ E.top := by
      unfold SchemesCurvesNs564.artinGaloisDef_740 SchemesCurvesNs564.top
      exact Nat.pow_le_pow_right E.p.1.P.prop.pos (Nat.sub_le _ _)
    have h_lt_hyp_1360 : (0 : ℝ) < E.artinGaloisDef_740 r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have val_fld_256 : Real.log (E.artinGaloisDef_740 r) ≤ Real.log E.top :=
      Real.log_le_log h_lt_hyp_1360 (by exact_mod_cast h_le_hyp_9654)
    have h_log_le_hyp_998 : 0 ≤ Real.log (E.artinGaloisDef_740 r) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
    have hdl : (Fintype.card E.w.D : ℝ) * Real.log (E.artinGaloisDef_740 r) ≤ E.sc.T :=
      le_trans (mul_le_mul_of_nonneg_left val_fld_256 (by positivity)) (hft i).2.2.2.2.2
    calc (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.artinGaloisDef_740 r)) ≤ E.sc.T * E.sc.T :=
          mul_le_mul (hι.trans h_le_hyp_9774) hdl (by positivity) h_lt_hyp_1728.le
      _ = E.sc.T ^ 2 := by ring
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : -((Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsPrimeAbsMemPred) β := by
    have h1 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs104.ArtinGaloisNs2496.sum_le_lem_1084 E.w (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsPrimeAbsMemPred) Finset.univ y
    have h2 : ∀ i, -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsPrimeAbsMemPred) (y i) := fun i => by
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
      exact ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.convex_measure_le_of_zmod_lem_148 E.ℛ (by have := hE.1; omega) (h_step_hyp_36928 (hft i))
        (hft i).2.2.2.2 (h_step_hyp_36640 i) h_step_hyp_35910.1 (h_step_hyp_31176 i)
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
    simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    linarith
  obtain ⟨u₁, hu₁, ho₁, h_step_hyp_48446, -⟩ := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) h_eq_hyp_4346 (1 : ℝ≥0)
  simp only [one_smul] at ho₁ h_step_hyp_48446
  have h_step_hyp_57434 : ConvexMeasureConeNs2 Z β := AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs402.artin_galois_eq_lem_2052 E.w _ fun i _ =>
    (h_step_hyp_2858 i).mono (fun o o' h => congrFun (h_val_hyp_32 o o' h) i)
  have h_step_hyp_7152 : FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 E.w.W Z) u₁ β := h_step_hyp_48446 _ h_step_hyp_57434
  have h_step_hyp_16914 : AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs (IsMvpolyPolyIdealEqZeroPred12 E.w.W Z) := AnalyticZeroFree.Field.Quantitative.core_arithmetic_eq_lem_18084 hZU.1
  have R := ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_lem_10246 E.S h_step_hyp_16914 hu₁ ho₁ h_step_hyp_7152
  have h_step_hyp_18170 := (ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_zero_lem_452 E.S hZU).1
  have e1 : tensorLiouvilleDef_126 (E.S.zmodZmodDef β) (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280)) + tensorLiouvilleDef_126 (E.S.zmodZmodDef β) (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsPrimeAbsMemPred)) ≤
      tensorLiouvilleDef_126 β (IsMvpolyPolyIdealEqZeroPred12 E.w.W Z) := by
    calc _ ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef β) (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280) ⊞₂ E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsPrimeAbsMemPred)) :=
          CoreArithmeticNs3666.convex_measure_le_lem_3684 (E.S.zmodZmodDef β) (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280)) (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsPrimeAbsMemPred))
      _ = tensorLiouvilleDef_126 (E.S.zmodZmodDef β) (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W Z)) := (congrArg (tensorLiouvilleDef_126 (E.S.zmodZmodDef β)) h_step_hyp_18170).symm
      _ = tensorLiouvilleDef_126 β (IsMvpolyPolyIdealEqZeroPred12 E.w.W Z) := R.2.1
  have h_step_hyp_32070 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsPrimeAbsMemPred) β ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsPrimeAbsMemPred)) (E.S.zmodZmodDef β) :=
    (PlacedTensorLiouville.FilteredRingGrading.convex_measure_le_lem_168 _ _ _ _ _).1
  have e2 : -((Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef β) (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W IsPrimeAbsMemPred)) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
    exact polynomial_rings_le_of_mvpoly_poly_lem_152.trans h_step_hyp_32070
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : E.sc.T ^ (k + κ + 1 + 2) ≤ E.sc.T ^ E.matrixDef_284 :=
    pow_le_pow_right₀ val_fld_5822 (by have := hE.1; omega)
  have hbound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + κ + 1))⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.exp_eventually_lem_18.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (k + κ + 1 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) deriv_coeff_nat_deg_le_lem_6) (by positivity)
      _ = (E.sc.T ^ (k + κ + 1))⁻¹ := by
          rw [pow_add _ (k + κ + 1) 2, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (k + κ + 1))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ h_diff_hyp.le hZT _)
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.polynomial_rings_lt_lem_40; positivity
  have hn : (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ (k + 1))⁻¹ := by
    calc (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ :=
          mul_le_mul hι hbound he0 (pow_pos h_diff_hyp κ).le
      _ = (E.Z ^ (k + 1))⁻¹ := by
          rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (pow_pos h_diff_hyp κ).ne', one_mul]
  have IsConvexMeasureExistsPred82 : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h_step_hyp_14122 : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.prop_fld_1142])
    have : 0 ≤ (E.Z ^ k)⁻¹ := (inv_pos.2 (pow_pos h_diff_hyp k)).le
    nlinarith
  change tensorLiouvilleDef_126 (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W PolynomialRingsNs280)) (E.S.zmodZmodDef β) ≤ _
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1070

end
