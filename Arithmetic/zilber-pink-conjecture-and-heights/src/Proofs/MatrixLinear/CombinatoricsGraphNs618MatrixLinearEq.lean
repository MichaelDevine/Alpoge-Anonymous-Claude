module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SubmoduleLe94
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart58
public import Proofs.ConvexMeasure.ConvexMeasureNs198TwoConvexMeasureNs90
public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodSum16
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmod54
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumsConvexMeasureEq
public import Proofs.ConvexMeasure.WittSubspaceNs122ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.PolynomialRings.CombinatoricsGraphNs618AlgebraCoreArithmeticEq
public import Proofs.ConvexMeasure.EqvModelMvpolyPolyEq
public import Proofs.MatrixLinear.LeMatrixLinearEq
public import Proofs.ConvexMeasure.WittSubspaceNs122ZmodZmodLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs104ProductsConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs572
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree.Cone


variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_3640 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (i : ℕ) : ConvexMeasureNs1140 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem matrix_linear_eq_lem_556 {m : ℕ} {E V : towerBound → ZMod (p ^ m)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E V)) {i : ℕ} (hi : i < m) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p i ∘ E) (zmodZmodDef_58 p i ∘ V)) := by
  have h := MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem (MatrixLinearNs1134.matrix_linear_eq_of_zmod_lem_200 hE) (i := fun α : Fin 2 => (α, (⟨i, hi⟩ : Fin m)))
    (fun α β h => (Prod.ext_iff.1 h).1)
  refine prime_integral_eq_lem.1 ?_
  convert h using 1
  funext ω α
  fin_cases α <;> rfl

theorem matrix_linear_eq_of_zmod_lem_146 {e f : towerBound → ZMod p} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e f)) {b : ZMod p} (hb : b ≠ 0) (k : ZMod p) :
    MatrixLinearNs1134 fun ω => b * e ω + k * f ω := by
  have h := Heights.CombinatoricsGraphNs638.core_arithmetic_eq_lem_11714 (E := ![e, f]) (α := 0) (γ := 1) (MatrixLinearNs1134.matrix_linear_exists_lem_356 hE) (by decide)
    (Ne.isUnit hb) k
  simpa using MatrixLinearNs1134.mvpoly_poly_eq_lem h 0

variable {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {a c : ℕ → ℝ → ℝ≥0} {E₁ E₂ : towerBound → ZMod (p ^ (n + 1))}

theorem sum_zmod_le_lem_8 (ha : ConvexMeasureNs1910 (n + 1) a) (hc : ConvexMeasureNs1910 n c) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (m + 1) - c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (m + 1) - c m)) ≤
      dist (primeZmodDef_20 S (n + 1) a E₁ ⊞₂ primeZmodDef_20 S (n + 1) c E₂)
        (primeZmodDef_20 S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ primeZmodDef_20 S (n + 1) c E₂) ^ 2 := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.val_fld_5902
  obtain ⟨A, hA⟩ := ha.2.1
  set ϱ : ℝ≥0 := A + 1 with h_step_hyp_26114
  have h_lt_hyp_82 : ∀ μ ∈ matrix_linear_eq_lem_80 p, a 0 μ ≤ ϱ := fun μ _ => (hA 0 μ).trans (le_add_of_nonneg_right zero_le_one)
  have hc1 : ConvexMeasureNs1910 (n + 1) c := ⟨hc.1, hc.2.1, hc.2.2.1, fun m hm => hc.2.2.2 m (by omega)⟩
  set T : towerBound → ZMod p := zmodZmodDef_58 p n ∘ E₂ with hT
  set R : towerBound → ZMod (p ^ n) := zmodZmodDef p n ∘ E₂ with hR
  set V : towerBound → ZMod (p ^ (n + 1)) := fun ω => zmodZmodDef_54 n (T ω) (R ω) with hV
  set L : towerBound → ZMod (p ^ (n + 1)) := fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω with hL
  set L' : towerBound → ZMod (p ^ (n + 1)) := fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω + κ * V ω with hL'
  set F : W.M.F := ϱ • IsMvpolyPolyIdealEqZeroPred12 W T with hF
  set ArtinGaloisNs1868 := primeZmodDef_20 S (n + 1) a E₁ with hPa
  set CoreArithmeticNs3006 := primeZmodDef_20 S (n + 1) c E₂ with hPc
  set h_eq_hyp_128 := primeZmodDef_20 S (n + 1) a L with h_step_hyp_35616
  set h_eq_hyp_9390 := primeZmodDef_20 S (n + 1) a L' with h_step_hyp_37266
  have val_fld_2826 : MatrixLinearNs1134 E₁ := hE.computable_eq_lem_10
  have val_fld_1674 : MatrixLinearNs1134 E₂ := hE.snd
  have core_arithmetic_eq_lem_18060 := bij_zmod_eq_lem (n := n) hE
  have h_eq_hyp_2754 := zmod_eq_lem_844 (n := n) hE β κ
  have h_eq_hyp_7676 := convex_measure_eq_lem_5874 (n := n) hE
  have h_step_hyp_98 : MatrixLinearNs1134 T := core_arithmetic_eq_lem_18060.snd
  have h_step_hyp_18228 : MatrixLinearNs1134 R := core_arithmetic_eq_lem_18060.computable_eq_lem_10.snd
  have h_le_hyp_6386 : MatrixLinearNs1134 V := h_eq_hyp_7676.snd
  have h_step_hyp_10218 : MatrixLinearNs1134 L := (CoreArithmeticNs2898.core_arithmetic_eq_lem_11714 hE β _).computable_eq_lem_10
  have h_step_hyp_18016 : MatrixLinearNs1134 L' := h_eq_hyp_2754.computable_eq_lem_10.computable_eq_lem_10
  have convex_measure_eq_lem_178 : ∀ {Γ : Type} {Z : towerBound → Γ} {x y : W.M.F}, ConvexMeasureConeNs2 Z x → ConvexMeasureConeNs2 Z y → ConvexMeasureConeNs2 Z (x ⊞₂ y) :=
    fun hx hy g hg => by rw [convex_measure_eq_lem_3814, hx g hg, hy g hg]
  have h_step_hyp_38736 : ConvexMeasureConeNs2 E₁ ArtinGaloisNs1868 := (convex_measure_eq_lem_180 S ha).eqv.polynomial_rings_exists_lem val_fld_2826
  have h_step_hyp_63002 : ConvexMeasureConeNs2 R CoreArithmeticNs3006 := (convex_measure_eq_lem_5850 S hc (Nat.le_succ n) val_fld_1674).1
  have h_step_hyp_690 : ConvexMeasureConeNs2 L h_eq_hyp_128 := (convex_measure_eq_lem_180 S ha).eqv.polynomial_rings_exists_lem h_step_hyp_10218
  have h_step_hyp_46152 : ConvexMeasureConeNs2 L' h_eq_hyp_9390 := (convex_measure_eq_lem_180 S ha).eqv.polynomial_rings_exists_lem h_step_hyp_18016
  have IsArtinGaloisExistsPred252 : ConvexMeasureConeNs2 T F := ((convex_measure_eq_lem_1964 (W := W)).eqv.smul ϱ).polynomial_rings_exists_lem h_step_hyp_98
  have h_step_hyp_52440 : ConvexMeasureConeNs14 F := ((convex_measure_eq_lem_1964 (W := W)).eqv.smul ϱ |>.polynomial_rings_exists_lem h_step_hyp_98) |> fun _ => (convex_measure_eq_lem_1964.coreArithmeticDef_824 T h_step_hyp_98).smul ϱ
  have h_step_hyp_5554 : ConvexMeasureConeNs14 ArtinGaloisNs1868 := (convex_measure_eq_lem_180 S ha).coreArithmeticDef_824 E₁ val_fld_2826
  have h_step_hyp_44112 : ConvexMeasureConeNs14 CoreArithmeticNs3006 := (convex_measure_eq_lem_180 S hc1).coreArithmeticDef_824 E₂ val_fld_1674
  have h_step_hyp_29218 : IsConvexMeasureEqPred184 E₁ (mvpoly_poly_eq_lem_28 E₁ R) := fun _ _ h => congrArg Prod.fst h
  have h_step_hyp_50430 : IsConvexMeasureEqPred184 R (mvpoly_poly_eq_lem_28 E₁ R) := fun _ _ h => congrArg Prod.snd h
  have h_step_hyp_22048 : IsConvexMeasureEqPred184 L (mvpoly_poly_eq_lem_28 E₁ R) := zmod_eq_lem_854 _ _
  have h_step_hyp_62734 : IsConvexMeasureEqPred184 T E₂ := fun _ _ h => by simp only [hT, Function.comp_apply, h]
  have h_step_hyp_40058 : IsConvexMeasureEqPred184 R E₂ := fun _ _ h => by simp only [hR, Function.comp_apply, h]
  have h_step_hyp_13204 : IsConvexMeasureEqPred184 L' (mvpoly_poly_eq_lem_28 L' T) := fun _ _ h => congrArg Prod.fst h
  have h_step_hyp_19660 : IsConvexMeasureEqPred184 T (mvpoly_poly_eq_lem_28 L' T) := fun _ _ h => congrArg Prod.snd h
  have h_step_hyp_23576 : Indep T (mvpoly_poly_eq_lem_28 E₁ R) := core_arithmetic_eq_lem_18060.mvpoly_poly_val_le_lem.symm
  have h_step_hyp_21090 : Indep R (mvpoly_poly_eq_lem_28 L' T) := h_eq_hyp_2754.mvpoly_poly_val_le_lem.symm
  have h_step_hyp_21930 : Indep L T := core_arithmetic_eq_lem_18060.mvpoly_poly_val_le_lem.mono h_step_hyp_22048 fun _ _ h => h
  have d0 : dist (F ⊞₂ (ArtinGaloisNs1868 ⊞₂ CoreArithmeticNs3006)) (F ⊞₂ (h_eq_hyp_128 ⊞₂ CoreArithmeticNs3006)) = dist (ArtinGaloisNs1868 ⊞₂ CoreArithmeticNs3006) (h_eq_hyp_128 ⊞₂ CoreArithmeticNs3006) :=
    (convex_measure_eq_lem_3186 h_step_hyp_23576 h_step_hyp_52440 IsArtinGaloisExistsPred252 (convex_measure_eq_lem_178 (h_step_hyp_38736.mono h_step_hyp_29218) (h_step_hyp_63002.mono h_step_hyp_50430)) (convex_measure_eq_lem_178 (h_step_hyp_690.mono h_step_hyp_22048) (h_step_hyp_63002.mono h_step_hyp_50430))).1
  have convexMeasureDef_464 : F ⊞₂ (ArtinGaloisNs1868 ⊞₂ CoreArithmeticNs3006) = ArtinGaloisNs1868 ⊞₂ (F ⊞₂ CoreArithmeticNs3006) := by
    rw [(convex_measure_eq_lem_3186 h_step_hyp_23576 h_step_hyp_52440 IsArtinGaloisExistsPred252 (h_step_hyp_38736.mono h_step_hyp_29218) (h_step_hyp_63002.mono h_step_hyp_50430)).2, convex_measure_eq_lem_5090 F ArtinGaloisNs1868,
      ← (convex_measure_eq_lem_3186 hE.mvpoly_poly_val_le_lem h_step_hyp_5554 h_step_hyp_38736 (IsArtinGaloisExistsPred252.mono h_step_hyp_62734) (h_step_hyp_63002.mono h_step_hyp_40058)).2]
  have h_finrank_le_hyp_46 : (fun ω => L ω + (κ : ZMod (p ^ (n + 1))) * ((T ω).val : ZMod (p ^ (n + 1)))) = L' := by
    funext ω
    simp only [hL, hL', hV, zmodZmodDef_54]
    rw [show (p : ZMod (p ^ (n + 1))) * κ * E₂ ω = κ * ((p : ZMod (p ^ (n + 1))) * E₂ ω) by ring, zmod_ne_zero_lem_20]
    simp only [hR, Function.comp_apply]
    ring
  have shift : h_eq_hyp_128 ⊞₂ F = h_eq_hyp_9390 ⊞₂ F := by
    have h := convex_measure_eq_of_zmod_lem_312 S (fun t : ZMod p => (κ : ZMod (p ^ (n + 1))) * (t.val : ZMod (p ^ (n + 1)))) ha h_lt_hyp_82 h_step_hyp_10218 h_step_hyp_21930
    rw [h_finrank_le_hyp_46] at h
    exact h.symm
  have val_fld_28 : F ⊞₂ (h_eq_hyp_128 ⊞₂ CoreArithmeticNs3006) = h_eq_hyp_9390 ⊞₂ (F ⊞₂ CoreArithmeticNs3006) := by
    rw [(convex_measure_eq_lem_3186 h_step_hyp_23576 h_step_hyp_52440 IsArtinGaloisExistsPred252 (h_step_hyp_690.mono h_step_hyp_22048) (h_step_hyp_63002.mono h_step_hyp_50430)).2, convex_measure_eq_lem_5090 F h_eq_hyp_128, shift]
    have h1 := (convex_measure_eq_lem_3186 h_step_hyp_21090 h_step_hyp_44112 h_step_hyp_63002 (IsArtinGaloisExistsPred252.mono h_step_hyp_19660) (h_step_hyp_46152.mono h_step_hyp_13204)).2
    calc (h_eq_hyp_9390 ⊞₂ F) ⊞₂ CoreArithmeticNs3006 = CoreArithmeticNs3006 ⊞₂ (F ⊞₂ h_eq_hyp_9390) := by rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 h_eq_hyp_9390 F]
      _ = (CoreArithmeticNs3006 ⊞₂ F) ⊞₂ h_eq_hyp_9390 := h1
      _ = h_eq_hyp_9390 ⊞₂ (F ⊞₂ CoreArithmeticNs3006) := by rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_5090        CoreArithmeticNs3006 F]
  set h_mem_hyp_2934 : ℕ → ℝ → ℝ≥0 := fun i => if i = 0 then (fun _ => ϱ) else AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c (i - 1)) with h_step_hyp_59364
  have h_coeff_hyp_50 : ∀ i, ConvexMeasureNs1140 p (h_mem_hyp_2934 i) := by
    intro i
    rcases i with _ | i
    · simp only [h_step_hyp_59364, ite_true]
      exact ⟨measurable_const, ⟨ϱ, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩
    · simp only [h_step_hyp_59364, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact matrix_linear_eq_lem_3640 hc i
  have h_step_hyp_29236 : zmodZmodDef_58 p 0 ∘ V = T := funext fun ω => convex_measure_lt_of_zmod_lem_20 _ _
  have h_step_hyp_6794 : zmodZmodDef_138 p n ∘ V = R := funext fun ω => convex_measure_lt_of_zmod_lem_16 _ _
  have h_step_hyp_21926 : ∀ i, zmodZmodDef_58 p (i + 1) ∘ V = zmodZmodDef_58 p i ∘ R := fun i => funext fun ω => by
    simp only [Function.comp_apply, hV]
    rw [← zmod_eq_lem_1126, convex_measure_lt_of_zmod_lem_16]
  have h_step_hyp_57612 : MatrixLinearNs1134 fun ω α => ![E₁, V] α ω := MatrixLinearNs1134.matrix_linear_exists_lem_356 h_eq_hyp_7676
  obtain ⟨𝒦, h_step_hyp_13302⟩ := convex_measure_exists_lem_508 D h_step_hyp_57612
  have zmodZmodDef_68 : F ⊞₂ convexMeasureDef_818 D n (fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) R = convexMeasureDef_818 D (n + 1) h_mem_hyp_2934 V := by
    have hb : ∀ i < n + 1, D.zmod_eq_of_measurable_lem_2 (h_mem_hyp_2934 i) (zmodZmodDef_58 p i ∘ V) ∈ 𝒦 := fun i hi => by
      simpa using h_step_hyp_13302.zmod_eq_of_measurable_lem_2 (h_coeff_hyp_50 i) 1 i hi
    unfold convexMeasureDef_818
    rw [CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_1084 h_step_hyp_13302.flat hb, h_step_hyp_29236]
    congr 1
    · simp only [hF, h_step_hyp_59364, ite_true]
      rw [show (fun _ : ℝ => ϱ) = ϱ • (fun _ : ℝ => (1 : ℝ≥0)) by funext; simp,
        ConvexMeasureNs90.smul D (γ := fun _ => 1) ⟨measurable_const, ⟨1, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩ h_step_hyp_98]
      rw [show (fun _ : ℝ => (1 : ℝ≥0)) = 1 from rfl, D.one T h_step_hyp_98]
    · refine convex_measure_eq_lem_5068 fun i _ => ?_
      rw [h_step_hyp_21926 i]
      simp [h_step_hyp_59364]
  have h_cont_hyp_154 : CoreArithmeticNs3006 = primeZmodDef_20 S n c R := (convex_measure_eq_lem_5850 S hc (Nat.le_succ n) val_fld_1674).2
  have h_step_hyp_15428 : Indep T R := (Indep.mono core_arithmetic_eq_lem_18060.mvpoly_poly_val_le_lem h_step_hyp_50430 fun _ _ h => h).symm
  have h_step_hyp_21002 : ConvexMeasureConeNs2 R (primeZmodDef_20 S n c R) := by rw [← h_cont_hyp_154]; exact h_step_hyp_63002
  have nb := CombinatoricsGraphVarNs.convex_measure_prop_lem_824 h_step_hyp_15428 h_step_hyp_52440 IsArtinGaloisExistsPred252 (convex_measure_eq_of_zmod_lem_14 h_step_hyp_18228).2 h_step_hyp_21002
    ((convex_measure_eq_lem_2480 (D := D) (matrix_linear_eq_lem_3640 hc)).eqv.polynomial_rings_exists_lem h_step_hyp_18228) ((n : ℝ≥0) / ϱ) (convex_measure_eq_lem_6038 S hc h_step_hyp_18228)
  have e1 : matrixDerivDef_4 W (n + 1) V = ((n : ℝ≥0) / ϱ) • F ⊞₂ matrixDerivDef_4 W n R := by
    rw [(convex_measure_eq_of_zmod_lem_510 h_le_hyp_6386).1, h_step_hyp_29236, h_step_hyp_6794, hF, smul_smul, div_mul_cancel₀ _ (by positivity : ϱ ≠ 0)]
  have n1 : MatrixLinearNs370.MatrixLinearExpansionNs (matrixDerivDef_4 W (n + 1) V) (F ⊞₂ CoreArithmeticNs3006) (convexMeasureDef_818 D (n + 1) h_mem_hyp_2934 V) := by
    rw [e1, h_cont_hyp_154, ← zmodZmodDef_68]
    exact nb
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt⟩
  set g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![(β : ZMod (p ^ (n + 1))), (κ : ZMod (p ^ (n + 1))); 0, 1]
    with hg
  set g₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 0; 0, 1] with hg₁
  have complexAnalyticDef_138 : IsUnit g := (Matrix.isUnit_iff_isUnit_det _).2 (by simp [hg, Matrix.det_fin_two_of])
  have h_step_hyp_56964 : IsUnit g₁ := (Matrix.isUnit_iff_isUnit_det _).2 (by simp [hg₁, Matrix.det_fin_two_of])
  have matrix_linear_eventually_lem_94 : matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, V] = L' := by funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, hg, hL']
  have combinatorics_graph_eq_of_card_prod_lem : matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, V] = V := by funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, hg]
  have h_step_hyp_46088 : matrix_linear_prop_of_mvpoly_poly_lem_16 (g₁ 0) ![E₁, V] = E₁ := by funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, hg₁]
  have log_height_finrank_eq_lem_62 : matrix_linear_prop_of_mvpoly_poly_lem_16 (g₁ 1) ![E₁, V] = V := by funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, hg₁]
  have zmodDef_342 : zmodZmodDef_58 p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [zmodZmodDef_58]
  have h_step_hyp_4718 : zmodZmodDef_58 p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by simp [zmodZmodDef_58, ZMod.val_one]
  have h_prod_ne_zero_hyp_12 : ∀ i, zmodZmodDef_18 i (g 0) ![E₁, V] = fun ω => zmodZmodDef_58 p 0 (β : ZMod (p ^ (n + 1))) * zmodZmodDef_58 p i (E₁ ω) +
      zmodZmodDef_58 p 0 (κ : ZMod (p ^ (n + 1))) * zmodZmodDef_58 p i (V ω) := by
    intro i; funext ω; simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, hg]
  have h_step_hyp_53622 : ∀ i, zmodZmodDef_18 i (g 1) ![E₁, V] = zmodZmodDef_58 p i ∘ V := by
    intro i; funext ω; simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, hg, zmodDef_342, h_step_hyp_4718]
  have h_step_hyp_18250 : ∀ i, zmodZmodDef_18 i (g₁ 0) ![E₁, V] = zmodZmodDef_58 p i ∘ E₁ := by
    intro i; funext ω; simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, hg₁, zmodDef_342, h_step_hyp_4718]
  have h_step_hyp_54806 : ∀ i, zmodZmodDef_18 i (g₁ 1) ![E₁, V] = zmodZmodDef_58 p i ∘ V := by
    intro i; funext ω; simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, hg₁, zmodDef_342, h_step_hyp_4718]
  have h_step_hyp_23714 : IsConvexMeasureEqPred184 T V := fun ω ω' h => by
    have := congrArg (zmodZmodDef_58 p 0) h
    simpa [hV, convex_measure_lt_of_zmod_lem_20] using this
  have h_step_hyp_56242 : IsConvexMeasureEqPred184 R V := fun ω ω' h => by
    have := congrArg (zmodZmodDef_138 p n) h
    simpa [hV, convex_measure_lt_of_zmod_lem_16] using this
  have polynomial_rings_eq_lem_1896 : ConvexMeasureConeNs2 V (F ⊞₂ CoreArithmeticNs3006) := convex_measure_eq_lem_178 (IsArtinGaloisExistsPred252.mono h_step_hyp_23714) (h_step_hyp_63002.mono h_step_hyp_56242)
  set γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i), h_mem_hyp_2934] with h_step_hyp_14522
  have hγ : ∀ α i, ConvexMeasureNs1140 p (γ α i) := by
    intro α i
    fin_cases α
    · exact matrix_linear_eq_lem_3640 ha i
    · exact h_coeff_hyp_50 i
  have h_step_hyp_8732 := artin_galois_eq_lem_7100 h_step_hyp_57612 g complexAnalyticDef_138 γ hγ ![h_eq_hyp_9390, F ⊞₂ CoreArithmeticNs3006]
    (by intro α; fin_cases α
        · simpa [matrix_linear_eventually_lem_94] using h_step_hyp_46152
        · simpa [combinatorics_graph_eq_of_card_prod_lem] using polynomial_rings_eq_lem_1896)
    (by intro α; fin_cases α
        · simpa [matrix_linear_eventually_lem_94, h_step_hyp_14522] using convex_measure_eq_lem_6038 S ha h_step_hyp_18016
        · simpa [combinatorics_graph_eq_of_card_prod_lem, h_step_hyp_14522] using n1) hp
  have artinGaloisDef_132 := artin_galois_eq_lem_7100 h_step_hyp_57612 g₁ h_step_hyp_56964 γ hγ ![ArtinGaloisNs1868, F ⊞₂ CoreArithmeticNs3006]
    (by intro α; fin_cases α
        · simpa [h_step_hyp_46088] using h_step_hyp_38736
        · simpa [log_height_finrank_eq_lem_62] using polynomial_rings_eq_lem_1896)
    (by intro α; fin_cases α
        · simpa [h_step_hyp_46088, h_step_hyp_14522] using convex_measure_eq_lem_6038 S ha val_fld_2826
        · simpa [log_height_finrank_eq_lem_62, h_step_hyp_14522] using n1) hp
  rw [ConvexMeasureNs878.convex_measure_eq_lem_4176, ConvexMeasureNs878.convex_measure_eq_lem_4176] at artinGaloisDef_132 h_step_hyp_8732
  simp only [h_prod_ne_zero_hyp_12, h_step_hyp_53622, h_step_hyp_18250, h_step_hyp_54806, h_step_hyp_14522, Matrix.cons_val_zero, Matrix.cons_val_one] at artinGaloisDef_132 h_step_hyp_8732
  set Y := core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) (fun i => D.zmod_eq_of_measurable_lem_2 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) (zmodZmodDef_58 p i ∘ E₁)) ⊞₂
    core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) (fun i => D.zmod_eq_of_measurable_lem_2 (h_mem_hyp_2934 i) (zmodZmodDef_58 p i ∘ V)) with hY
  set Y' := core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) (fun i => D.zmod_eq_of_measurable_lem_2 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) fun ω =>
      zmodZmodDef_58 p 0 (β : ZMod (p ^ (n + 1))) * zmodZmodDef_58 p i (E₁ ω) + zmodZmodDef_58 p 0 (κ : ZMod (p ^ (n + 1))) * zmodZmodDef_58 p i (V ω)) ⊞₂
    core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) (fun i => D.zmod_eq_of_measurable_lem_2 (h_mem_hyp_2934 i) (zmodZmodDef_58 p i ∘ V)) with hY'
  obtain ⟨B, hB⟩ := MatrixLinearNs1134.matrix_linear_eq_lem_10900 h_step_hyp_57612
  obtain ⟨h_step_hyp_16826, matrix_linear_eq_lem_3368, -, -, -, det_le_lem_16⟩ := convex_measure_exists_of_zmod_lem_10 (W := W) h_step_hyp_57612 hB
  have polynomial_rings_eq_lem_418 : ∀ (s : Finset ℕ) (u : ℕ → W.M.F), (∀ i ∈ s, FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (n + 1) ![E₁, V]) h_step_hyp_16826 (u i)) →
      FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (n + 1) ![E₁, V]) h_step_hyp_16826 (core_arithmetic_prop_lem_1546 s u) := by
    intro s u hu
    unfold core_arithmetic_prop_lem_1546
    have key : ∀ l : List ℕ, (∀ i ∈ l, FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (n + 1) ![E₁, V]) h_step_hyp_16826 (u i)) →
        FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (n + 1) ![E₁, V]) h_step_hyp_16826 ((l.map u).foldr (· ⊞₂ ·) 0) := by
      intro l
      induction l with
      | nil => intro _; simpa using matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640 0
      | cons x l ih =>
        intro h
        simp only [List.map_cons, List.foldr_cons]
        exact matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (h x (by simp)) (ih fun i hi => h i (by simp [hi]))
    exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)
  have h_lt_hyp_2158 : ∀ i < n + 1, ∀ (δ : ℝ → ℝ≥0), ConvexMeasureNs1140 p δ → ∀ f : towerBound → ZMod p, MatrixLinearNs1134 f →
      IsConvexMeasureEqPred184 f (fun ω α => zmodZmodDef_58 p i (![E₁, V] α ω)) →
      FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (n + 1) ![E₁, V]) h_step_hyp_16826 (D.zmod_eq_of_measurable_lem_2 δ f) :=
    fun i hi δ hδ f hf hfo => det_le_lem_16 i hi _ (((D.convex_measure_eq_lem_1910 hδ).eqv.polynomial_rings_exists_lem hf).mono hfo)
  have h_lt_hyp_104 : ∀ i < n + 1, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ V)) := fun i hi => matrix_linear_eq_lem_556 h_eq_hyp_7676 hi
  have h_step_hyp_43360 : ∀ i, IsConvexMeasureEqPred184 (zmodZmodDef_58 p i ∘ E₁) (fun ω α => zmodZmodDef_58 p i (![E₁, V] α ω)) := fun i ω ω' h => by
    simpa using congrFun h 0
  have h_step_hyp_56220 : ∀ i, IsConvexMeasureEqPred184 (zmodZmodDef_58 p i ∘ V) (fun ω α => zmodZmodDef_58 p i (![E₁, V] α ω)) := fun i ω ω' h => by
    simpa using congrFun h 1
  have h_step_hyp_16876 : ∀ i (b k : ZMod p), IsConvexMeasureEqPred184 (fun ω => b * zmodZmodDef_58 p i (E₁ ω) + k * zmodZmodDef_58 p i (V ω))
      (fun ω α => zmodZmodDef_58 p i (![E₁, V] α ω)) := fun i b k ω ω' h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simp only [h0, h1]
  have polynomial_rings_eq_lem_5520 : FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (n + 1) ![E₁, V]) h_step_hyp_16826
      (core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) fun i => D.zmod_eq_of_measurable_lem_2 (h_mem_hyp_2934 i) (zmodZmodDef_58 p i ∘ V)) :=
    polynomial_rings_eq_lem_418 _ _ fun i hi => h_lt_hyp_2158 i (Finset.mem_range.1 hi) _ (h_coeff_hyp_50 i) _ (h_lt_hyp_104 i (Finset.mem_range.1 hi)).snd (h_step_hyp_56220 i)
  have kY : FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (n + 1) ![E₁, V]) h_step_hyp_16826 Y :=
    matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (polynomial_rings_eq_lem_418 _ _ fun i hi => h_lt_hyp_2158 i (Finset.mem_range.1 hi) _ (matrix_linear_eq_lem_3640 ha i) _
      (h_lt_hyp_104 i (Finset.mem_range.1 hi)).computable_eq_lem_10 (h_step_hyp_43360 i)) polynomial_rings_eq_lem_5520
  have h_step_hyp_47652 : FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W (n + 1) ![E₁, V]) h_step_hyp_16826 Y' :=
    matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (polynomial_rings_eq_lem_418 _ _ fun i hi => h_lt_hyp_2158 i (Finset.mem_range.1 hi) _ (matrix_linear_eq_lem_3640 ha i) _
      (matrix_linear_eq_of_zmod_lem_146 (h_lt_hyp_104 i (Finset.mem_range.1 hi)) (zmod_ne_zero_lem_56 β) _) (h_step_hyp_16876 i _ _)) polynomial_rings_eq_lem_5520
  have detDef_12 : convexMeasureDef_746 (zmodDef_30 W (n + 1) ![E₁, V]) (ArtinGaloisNs1868 ⊞₂ (F ⊞₂ CoreArithmeticNs3006)) (h_eq_hyp_9390 ⊞₂ (F ⊞₂ CoreArithmeticNs3006)) = dist Y Y' := by
    rw [artinGaloisDef_132.core_arithmetic_eq_lem_7428, convex_measure_le_lem_1056, h_step_hyp_8732.core_arithmetic_eq_lem_7428, convex_measure_le_lem_1056, convex_measure_eq_lem_2972 matrix_linear_eq_lem_3368 kY h_step_hyp_47652]
  have key : dist Y Y' ^ 2 =
      ∑ i ∈ Finset.range (n + 1), 2 * ∫ μ, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ - h_mem_hyp_2934 i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m :=
    convex_measure_eq_of_zmod_lem_434 D h_eq_hyp_7676 (zmod_ne_zero_lem_56 β) (zmod_ne_zero_lem_56 κ) (matrix_linear_eq_lem_3640 ha) h_coeff_hyp_50
  have arith : ∑ i ∈ Finset.range (n + 1), 2 * ∫ μ, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ - h_mem_hyp_2934 i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m =
      2 * ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (m + 1) - c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (m + 1) - c m)) := by
    rw [ConvexMeasureNs90.convex_measure_eq_lem_2316 D hp, Finset.sum_range_succ', Finset.mul_sum]
    have h0 : ∫ μ, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a 0) μ - h_mem_hyp_2934 0 μ : ℝ≥0) : ℝ) ^ 2 ∂zmodDef_38 p = 0 := by
      have : ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a 0) μ - h_mem_hyp_2934 0 μ = 0 := fun μ => by
        simp only [h_step_hyp_59364, ite_true]
        exact tsub_eq_zero_of_le ((Set.indicator_le_self _ _ μ).trans
          ((hA 0 μ).trans (le_add_of_nonneg_right zero_le_one)))
      simp [this]
    rw [h0, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    unfold primeIntegralPrimeDef
    congr 1
    funext μ
    simp only [h_step_hyp_59364, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    by_cases h : μ ∈ matrix_linear_eq_lem_80 p
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem h, sq]
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem h]
  have hd : dist Y Y' ≤ dist (ArtinGaloisNs1868 ⊞₂ (F ⊞₂ CoreArithmeticNs3006)) (h_eq_hyp_9390 ⊞₂ (F ⊞₂ CoreArithmeticNs3006)) := detDef_12 ▸ convex_measure_le_lem_3152 _ _ _
  calc 2 * ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (m + 1) - c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (m + 1) - c m))
      = dist Y Y' ^ 2 := by rw [key, arith]
    _ ≤ dist (ArtinGaloisNs1868 ⊞₂ (F ⊞₂ CoreArithmeticNs3006)) (h_eq_hyp_9390 ⊞₂ (F ⊞₂ CoreArithmeticNs3006)) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    _ = dist (ArtinGaloisNs1868 ⊞₂ CoreArithmeticNs3006) (h_eq_hyp_128 ⊞₂ CoreArithmeticNs3006) ^ 2 := by rw [← convexMeasureDef_464, ← val_fld_28, d0]

end AnalyticZeroFree.ConvexMeasureNs572
