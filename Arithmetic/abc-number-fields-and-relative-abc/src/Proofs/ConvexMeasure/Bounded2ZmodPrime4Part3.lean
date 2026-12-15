import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13
import Proofs.CoreArithmetic.ConvexMeasureNs1482CoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEq

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

namespace ConvexMeasureNs1380

theorem zmod_prop_of_prime_lem_4 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have coeff_ne_zero_of_val_lem : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 coeff_ne_zero_of_val_lem)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

end ConvexMeasureNs1380

theorem convex_measure_eq_lem_4116 : IsCoreArithmeticEqPred1062 := by
  intro h_step_hyp_55342 h_eq_hyp_7860 h_step_hyp_16870 h_step_hyp_29370 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨h_step_hyp_6384, -, -, -, h_step_hyp_31330, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_22340, h_step_hyp_41474,
    -, -, -, -, h_step_hyp_34088, -, h_step_hyp_52280, -⟩ := core_arithmetic_eq_lem_19060
  have h_step_hyp_54122 : CoreArithmeticNs48.DisjointZmodStruct4 := CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs1482.core_arithmetic_eq_lem_3708 core_arithmetic_eq_lem_19060
  have matrix_linear_iff_lem_120 := h_eq_hyp_7860 K dep τ hN hS
  have sl := h_step_hyp_16870 K dep τ hN hS
  have hπ : 0 < K.π := hN.normDef_24.1
  let e₀ : MatrixLinearNs1586 dep × K.C ↪ MatrixLinearNs1568 K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have h_step_hyp_41566 : ConvexMeasureNs2086 (R.Z ∘ e₀) (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep ∘ Sum.inr)) 0 :=
    h_step_hyp_6384 R.Z (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep)) 0 R.val_fld_160 e₀
  have sumDef_588 := ((h_step_hyp_29370 K hN).2 (R.Z ∘ e₀) (matrix_linear_le_lem_4 K dep ∘ Sum.inr) h_step_hyp_41566 matrix_linear_iff_lem_120.card.2.2).1
    (fun α => (matrix_linear_iff_lem_120.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : MatrixLinearNs1586 dep × K.C → convexMeasureDef_52 := fun β ω => matrix_linear_exists_lem_20 (artin_galois_eq_lem_548 (absSumDef_8 K dep τ u)) R.Z (ArtinGaloisStruct12 K dep τ β.1, β.2) ω
  have h_step_hyp_7754 : MatrixLinearNs2764 L (convexMeasureDef_90 g R.F) (K.π / 4) :=
    h_step_hyp_34088 _ _ _ (h_step_hyp_31330 _ _ _ hoff fun (β : MatrixLinearNs1586 dep × K.C) v => v (ArtinGaloisStruct12 K dep τ β.1, β.2))
  change K.S.ConvexMeasureNs2124 1 _
  refine (h_step_hyp_55342 K.S).mono ((h_step_hyp_55342 K.S).ne q) le_rfl fun P hP h_eq_hyp_1520 => ?_
  obtain ⟨E₀, h_step_hyp_40588⟩ := sumDef_588 P hP
  obtain ⟨E, hE, hind⟩ :=
    h_step_hyp_54122 _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.prop_fld_2392 α.1 α.2) R.lin_indep_submodule_disjoint_exists_lem h_step_hyp_40588
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    ConvexMeasureNs1380.zmod_prop_of_prime_lem_4 h_eq_hyp_1520 n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : WittSubspaceNs122 dep → (CoreArithmeticStruct12 K dep → ℤ) → ℤ := fun β => (sl.prop_fld_1210 u β).choose
  let Y : MatrixLinearNs370.CombinatoricsGraphNs104.ConvexMeasureStruct130 R.I → K.C → CoreArithmeticStruct12 K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (extend_2 R.I c)
  let w : MatrixLinearNs1586 dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 α.1.1)
  let s : MatrixLinearNs370.CombinatoricsGraphNs104.ConvexMeasureStruct130 R.I → MatrixLinearNs1586 dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : MatrixLinearNs370.CombinatoricsGraphNs104.ConvexMeasureStruct130 R.I →
      (MatrixLinearNs1586 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (MatrixLinearNs1586 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := MatrixLinearNs370.Indep.wittSubspaceDef_454 hE.1 hind e
  let E₁ : MatrixLinearNs1586 dep × K.C → towerBound → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (MatrixLinearNs370.IsPrimeLePred116 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.prop_fld_1210 u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (MatrixLinearNs370.IsPrimeLePred116 R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7540 (R.prop_fld_648 x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (MatrixLinearNs370.IsPrimeLePred116 R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (MatrixLinearNs370.IsPrimeLePred116 R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((absSumDef_8 K dep τ u (fun α => R.Z (α, I) ω) (ArtinGaloisStruct12 K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (MatrixLinearNs370.IsPrimeLePred116 R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have h_step_hyp_23638 : IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have h_step_hyp_29610 : IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) (convexMeasureDef_90 g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    h_step_hyp_22340 _ _ _ E₁ _ (K.π / 4) h_step_hyp_23638 h_step_hyp_7754
  have hloc : ∀ β, Loc (convexMeasureDef_90 g R.F β) := fun β => (R.val_fld_160.1 (ArtinGaloisStruct12 K dep τ β.1, β.2)).convex_measure_eq_lem_1760 g
  have h_eq_hyp_5152 := h_step_hyp_41474 _ (convexMeasureDef_90 g R.F) E₁ _ h_step_hyp_29610 hloc g⁻¹
  have h_step_hyp_16948 : convexMeasureDef_90 g⁻¹ (convexMeasureDef_90 g R.F) = R.F := by
    funext β
    change convex_measure_eq_lem_1760 (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [h_step_hyp_16948] at h_eq_hyp_5152
  refine ⟨fun α => convex_measure_eq_lem_1760 g⁻¹ (E₁ α), h_step_hyp_52280 _ _ _ _ _ h_eq_hyp_5152 (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => convex_measure_eq_lem_1760 g ((fun α => convex_measure_eq_lem_1760 g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change convex_measure_eq_lem_1760 (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176

namespace CoreArithmeticNs2754
variable {A : ConvexMeasureReductionNs} {q : Nat.Primes}
theorem core_arithmetic_le_lem_6820 (midpoint : CoreArithmeticNs142) {c : ℝ} (absDef_436 : LogPrimeAbsStruct A c) {U T : A.M.F} {h : SchemesCurvesNs400}
    {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.ConvexMeasureReductionNs2 U) (convexMeasureDef_462 : ConvexMeasureNs2026.ConvexMeasureNs836 U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * norm_integral_eq_of_measurable_lem U.matrix_linear_eq_lem_3254 ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2)
    (c₁ : A.B.suppSumDef q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.suppSumDef q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.mvpoly_poly_coeff_ne_zero_lem q).b T ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (μ • U)) - ε * B - 2 * θ * B * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 ≤
      (A.mvpoly_poly_coeff_ne_zero_lem q).b T ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((2⁻¹ * μ) • (U ⊞₂ h • U))) := by
  have MatrixLinearNs996 : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * norm_integral_eq_of_measurable_lem U.matrix_linear_eq_lem_3254 := mul_nonneg μ.2 (convex_measure_eq_zero_lem_728 _)
  have constantZero : 0 ≤ B := s0.trans hB
  have IsSumEqZeroPred6 : ∀ y z : A.M.F, (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (h • y) = h • (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 y ∧
      (A.mvpoly_poly_coeff_ne_zero_lem q).b (h • z) (h • (A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 y) = (A.mvpoly_poly_coeff_ne_zero_lem q).b z ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 y) :=
          fun y z => A.convex_measure_eq_lem_3856 q h y z _
  have norm : norm_integral_eq_of_measurable_lem (h • U).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem U.matrix_linear_eq_lem_3254 := by
    rw [← (A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_38, ← (A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_38, (IsSumEqZeroPred6 U U).1,
        ← _root_.dist_smul h ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 U),
      (A.witt_subspace_eq_lem_2598 q h Chain2.o).2]
  have cross : ∀ w Θ : A.M.F, A.ConvexMeasureReductionNs2 w → A.ConvexMeasureReductionNs2 Θ → ConvexMeasureNs2026.ConvexMeasureNs836 w R → ConvexMeasureNs2026.ConvexMeasureNs836 Θ R → norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 =
      norm_integral_eq_of_measurable_lem U.matrix_linear_eq_lem_3254 →
      A.B.suppSumDef q ((N : ℝ≥0) • w) Θ ≤ η → A.B.primeDef_90 q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 :=
          fun w Θ f f' l l' e hc => by
    refine (absDef_436.cross q w Θ R N μ f f' l l' MatrixLinearNs996).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.mvpoly_poly_coeff_ne_zero_lem q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.matrix_linear_eq_lem_120 h) convexMeasureDef_462 (CoreArithmeticNs1618.convex_measure_le_lem_210 convexMeasureDef_462 h) norm c₁)
    (cross (h • U) U (fin.matrix_linear_eq_lem_120 h) fin (CoreArithmeticNs1618.convex_measure_le_lem_210 convexMeasureDef_462 h) convexMeasureDef_462 rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + norm_integral_eq_of_measurable_lem (μ • U).matrix_linear_eq_lem_3254 * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by
        ring, Real.sqrt_sq (by positivity), FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2))
        (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toConvexMeasureNs210.convex_measure_eq_lem_4068 h μ U).symm
  have IsSumZmodLePred8 := (abs_le.1 (((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 T (h • T)).2.2.2.2 ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (μ • h • U)) Chain2.o
    ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 _ T).2.1 (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_570)).1
  rw [(A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_268, (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_268, (A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884, norm] at IsSumZmodLePred8
  have statement_type_bridge : (A.mvpoly_poly_coeff_ne_zero_lem q).b (h • T) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (μ • h • U)) =
      (A.mvpoly_poly_coeff_ne_zero_lem q).b T ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (μ • U)) := by
    rw [swap, (IsSumEqZeroPred6 (μ • U) T).1, (IsSumEqZeroPred6 (μ • U) T).2]
  have prod := mul_le_mul ((FilteredRingGrading.abs_le_lem_1176 (L := A.M.Sub Unit) A.mass_2 T (h • T)).trans hT) hB s0
      (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) constantZero
  have := mul_le_mul_of_nonneg_left err (convex_measure_eq_zero_lem_728 T.matrix_linear_eq_lem_3254)
  rw [mul_smul, convex_measure_eq_lem_5054 μ]
  linarith
end CoreArithmeticNs2754

theorem core_arithmetic_eq_lem_8220 : IsCoreArithmeticEqPred1886 := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, core_arithmetic_eq_of_prime_lem_4⟩ := R.card_eq_lem_300
  have all := (gram K dep τ hN hS).all
  have matrixLinearDef_936 : 0 ≤ tac_step_4 K.S (absDef_20 K dep τ) 0 := Real.sqrt_nonneg _
  generalize tac_step_4 K.S (absDef_20 K dep τ) 0 = g at core_arithmetic_eq_of_prime_lem_4 all matrixLinearDef_936
  have CoreArithmeticNs3418 := hN.core_arithmetic_le_lem_6550
  have artin_galois_eq_lem_1644 := hN.tendsto_eventually_lem_46
  have h_eq_hyp_1962 := hN.convex_measure_lt_lem_126 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.core_arithmetic_lt_lem_774
    rw [← hN.core_arithmetic_eq_lem_2562]
    ring
  have matrix_linear_eq_lem_4016 : 100 * K.coreArithmeticDef_1504 60 ≤ K.lam := (hN.core_arithmetic_le_lem_574 (by norm_num)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
  have h_le_hyp_9178 : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left artin_galois_eq_lem_1644.le (hN.convex_measure_le_lem_26 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem (R.U l).matrix_linear_eq_lem_3254 ≤
      m * (g / √2 ^ l + 2 * K.coreArithmeticDef_1504 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (core_arithmetic_eq_of_prime_lem_4 l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have core_arithmetic_exists_lem_50 : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.coreArithmeticDef_1504 29) ^ 2 := by
      rw [hB, hθ, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
      field_simp
    have h₃ : 100 ≤ K.coreArithmeticDef_1504 29 := le_trans (by linarith [hN.core_arithmetic_le_lem_5704 (i := 30) (by norm_num)])
      (hN.core_arithmetic_le_lem_574 (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.core_arithmetic_le_lem_1700 K.S.val_fld_6058.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.mvpoly_poly_coeff_ne_zero_lem q).b T (R.IsConvexMeasureExistsPred2 q m) - l * (ε * B + 2 * θ * B * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254) ≤
      (A.mvpoly_poly_coeff_ne_zero_lem q).b T ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, CoreArithmeticLawsNs.IsConvexMeasureExistsPred2]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem (R.U l).matrix_linear_eq_lem_3254 ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self matrixLinearDef_936 (root l).1]
      have step := CoreArithmeticNs2754.core_arithmetic_le_lem_6820 midpoint K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.twist (core_arithmetic_eq_of_prime_lem_4 l lt.le).1.1
          (core_arithmetic_eq_of_prime_lem_4 l lt.le).1.2.1 core_arithmetic_exists_lem_50
        (hθ ▸ (div_le_one (hN.core_arithmetic_le_lem_4584 25)).2 (hN.convex_measure_le_lem_26 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2
            (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_le_lem_1136 T ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.coreArithmeticDef_1504 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have MatrixLinearNs2180 := convex_measure_eq_zero_lem_728 T.matrix_linear_eq_lem_3254
  have ideal_zmod_eventually_lem : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have constantZero : 0 ≤ B := hB ▸ by positivity
  have tot : (A.mvpoly_poly_coeff_ne_zero_lem q).b T (R.IsConvexMeasureExistsPred2 q m) ≤ m *
      ((K.lam + 2 * K.coreArithmeticDef_1504 2) * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left
        ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) MatrixLinearNs2180
    have h₂ := mul_le_mul_of_nonneg_right ideal_zmod_eventually_lem (show 0 ≤ ε * B + 2 * θ * B * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254) =
        m * (2 * K.coreArithmeticDef_1504 2 * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have artin_galois_le_lem_818 : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.IsSchemesCurvesNeZeroPred10.1]
  have h_eq_hyp_896 := hN.convex_measure_lt_lem_126 2
  have fst : K.L * (K.lam + 2 * K.coreArithmeticDef_1504 2) ≤ K.coreArithmeticDef_1504 11 * K.J := by
    have h₁ : K.L * K.lam = K.coreArithmeticDef_1504 13 * K.J := by rw [← CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6186]
    have h₂ : K.L * K.coreArithmeticDef_1504 2 = K.coreArithmeticDef_1504 15 * K.J := CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6186 2
    have h₃ := mul_le_mul_of_nonneg_right
        (hN.core_arithmetic_le_lem_574 (i := 11) (j := 13) (by norm_num)) hN.core_arithmetic_le_lem_4924.le
    have h₄ := mul_le_mul_of_nonneg_right
        (hN.core_arithmetic_le_lem_574 (i := 11) (j := 15) (by norm_num)) hN.core_arithmetic_le_lem_4924.le
    have h₅ := mul_pos (hN.convex_measure_lt_lem_126 11) hN.core_arithmetic_le_lem_4924
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.coreArithmeticDef_1504 2) * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 +
        (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.coreArithmeticDef_1504 2) * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right artin_galois_le_lem_818 (by positivity)
    _ = K.L * (K.lam + 2 * K.coreArithmeticDef_1504 2) * norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.core_arithmetic_eq_lem_2562]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst MatrixLinearNs2180) le_rfl

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.E (MatrixLinearNs2764 convexMeasureDef_90)

namespace CoreArithmeticNs3960

theorem log_le_lem_602 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have diff_on_diff_exists_lem_8 : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

end CoreArithmeticNs3960

theorem core_arithmetic_eq_lem_20026 : IsCoreArithmeticEqPred1744 := by
  intro lattice core_arithmetic_eq_lem_15676 A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 (R.IsConvexMeasureExistsPred2 q m) = 0 := ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 _ 0).2.1
  have absDef_436 := K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := absDef_436.box q (R.IsConvexMeasureExistsPred2 q m) y z K.S.CombinatoricsGraphNs470 hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := CoreArithmeticNs3960.log_le_lem_602 K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.nonneg K.S.one_le
    have ideal_iff_lem_88 := hK.coreArithmeticDef_2634
    simp only [CoreArithmeticNs106.coreArithmeticDef_2634] at ideal_iff_lem_88
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, h_eq_hyp_9790⟩ := hg
    have IsConvexMeasureExistsPred82 : convexMeasureDef_90 g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 h_eq_hyp_9790 hdisj.symm (R.prop_fld_648 x.1 x.2)
    have h_witt_le_hyp : MatrixLinearNs2764 (convexMeasureDef_90 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [IsConvexMeasureExistsPred82]
      have h0 : MatrixLinearNs2764 (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [MatrixLinearNs2764, MatrixLinearNs370.card_abs_prod_le_lem]
      exact h0.trans hK.normDef_24.1.le
    have hd := hfix g h_witt_le_hyp
    have e1 := (absDef_436.inv q g (g⁻¹ • R.IsConvexMeasureExistsPred2 q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (absDef_436.IsSumZmodLePred8 q (g⁻¹ • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) ((A.witt_subspace_eq_lem_2598 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) = dist (g • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have h_log_hyp_70 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := dist_nonneg
    have matrix_linear_eq_lem_4016 : 0 ≤ K.coreArithmeticDef_1504 60 := (hK.convex_measure_lt_lem_126 60).le
    have prop_fld_212 : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 13) (by norm_num)
      have hL := hK.core_arithmetic_eq_lem_2562
      have hLp := hK.core_arithmetic_lt_lem_774
      have h_le_hyp_5998 : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.IsSchemesCurvesNeZeroPred10.1]
    have core_arithmetic_exists_lem_630 : Real.log ((q : ℕ) : ℝ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist (g⁻¹ • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m)) ≤
        K.coreArithmeticDef_1504 60 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist (g • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (m * (3 * K.coreArithmeticDef_1504 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) h_log_hyp_70
        _ = K.coreArithmeticDef_1504 60 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.coreArithmeticDef_1504 60 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * K.J := mul_le_mul_of_nonneg_left prop_fld_212 (mul_nonneg matrix_linear_eq_lem_4016 hn)
        _ = K.coreArithmeticDef_1504 60 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by ring
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := core_arithmetic_eq_lem_15676 K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.convex_measure_eq_zero_lem_348 hy.1
    simp only [ConvexMeasureReductionNs.logPrimeDef_12]
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem core_arithmetic_le_lem_5718 (hR : IsCoreArithmeticEqPred2832) (hG : IsCoreArithmeticEqPred3006) (hK' : IsCardSumExistsPred18) (h_step_hyp_29856 : WittSubspaceNs928)
    (hB : CoreArithmeticNs1594) (hD : IsAbsEqZeroPred4) {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : CoreArithmeticLawsNs2 K dep τ) (hK : K.Std)
    (hS : WittSubspaceNs8 K dep τ) (s t : WittSubspaceNs122 dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.ConvexMeasureReductionNs2 y ∧ K.TensorLiouvilleNs118 y ∧ K.CoreArithmeticNs3162 a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (G.wt dep s t) y (K.coreArithmeticDef_1504 60) 100 1 ∧
      A.D y ≤ K.affineHeight a.IsMatrixLinearExistsPred640 (G.wt dep s t) + K.coreArithmeticDef_1504 60 * K.lam * K.J ∧ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ K.Q * K.lam ∧
      A.logPrimeDef_12 a.q a.Λ y ≤ 2 * K.coreArithmeticDef_1504 9 * K.lam * K.J := by
  have hN := hK.num
  have h_step_hyp_21180 := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).prop_fld_1080 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.core_arithmetic_le_lem_6550]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.witt_subspace_le_of_submodule_lem_4 (by norm_num)
  obtain ⟨y, h_tendsto_hyp_20, hrp, h_le_hyp_2630⟩ := hK' K hK a.F a.IsMatrixLinearExistsPred640 (G.wt dep s t) a.val_fld_160
    (fun α => (a.size α).1) h_step_hyp_21180.card.2.2 hsum
  have sumDef_588 : K.S.ConvexMeasureNs1988 a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.IsMatrixLinearExistsPred640 a.val_fld_160 h_step_hyp_21180.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have h_step_hyp_16176 := (hD K hN a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (G.wt dep s t) (G.wt dep s t) y y (K.coreArithmeticDef_1504 60) (K.coreArithmeticDef_1504 60)
    100 100 1 1 sumDef_588 hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.core_arithmetic_le_lem_4868 (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have h_step_hyp_37496 : K.CoreArithmeticNs3162 a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.coreArithmeticDef_1504 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (h_step_hyp_29856 K hN a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep))).mono _ y _ _ _ _ _ _ hrp (hN.convex_measure_le_lem_3740 (by norm_num))
      (by norm_num) (hN.core_arithmetic_le_lem_702 10)
  have h_eq_hyp_1620 := a.wittSubspaceDef_534 1 s t y one_pos hst h_step_hyp_37496
  simp only [Nat.cast_one, one_mul] at h_eq_hyp_1620
  have h_le_hyp_4054 : K.coreArithmeticDef_1504 60 ≤ K.lam := (hN.convex_measure_le_lem_3740 (Nat.zero_le 60)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
  have val_fld_4140 : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.core_arithmetic_le_lem_2252, hN.tendsto_eventually_lem_46]
  have h_le_hyp_4292 : K.coreArithmeticDef_1504 60 * K.lam * K.J ≤ K.coreArithmeticDef_1504 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.convex_measure_le_lem_3740 (by norm_num)) hN.tendsto_eventually_lem_46.le) hN.core_arithmetic_le_lem_4924.le
  refine ⟨y, hrp.1.1, h_tendsto_hyp_20, hrp, h_le_hyp_2630, ?_, ?_⟩
  · have := (abs_le.1 h_step_hyp_16176).2
    linarith
  · unfold ConvexMeasureReductionNs.logPrimeDef_12
    linarith

theorem core_arithmetic_eq_lem_18386 : IsCoreArithmeticEqPred2138 := by
  intro hR hG hK' h_step_hyp_29856 hB hD h_step_hyp_32352 hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : WittSubspaceNs122 dep → ℝ≥0, ∃ y : A.M.F, A.ConvexMeasureReductionNs2 y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.TensorLiouvilleNs118 y ∧ K.CoreArithmeticNs3162 a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (G.wt dep s t) y (K.coreArithmeticDef_1504 60) 100 1 ∧
      A.D y ≤ K.affineHeight a.IsMatrixLinearExistsPred640 (G.wt dep s t) + K.coreArithmeticDef_1504 60 * K.lam * K.J ∧ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ K.Q * K.lam ∧
      A.logPrimeDef_12 a.q a.Λ y ≤ 2 * K.coreArithmeticDef_1504 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := core_arithmetic_le_lem_5718 hR hG hK' h_step_hyp_29856 hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (h_step_hyp_32352 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : WittSubspaceNs122 dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.coreArithmeticDef_1504 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.coreArithmeticDef_1504 4 * K.J) ≤ A.MatrixLinearNs1182 a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.core_arithmetic_le_lem_5704 (i := 4) (by norm_num)
      linarith
  choose core_arithmetic_eq_of_matrix_lem_476 h_le_hyp_6082 h_step_hyp_418 h_step_hyp_27590 using hl
  exact ⟨⟨x, core_arithmetic_eq_of_matrix_lem_476, hxf, hxr, fun s t b => ⟨h_le_hyp_6082 s t b, h_step_hyp_418 s t b⟩, h_step_hyp_27590⟩⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
