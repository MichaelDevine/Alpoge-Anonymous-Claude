import Proofs.WittSubspace.WittSubspaceNs702MatrixZmod6Part2
import Proofs.MatrixLinear.WittSubspaceNs702SubmoduleSuppAbsPart2
import Proofs.WittSubspace.CoreArithmeticNs12WittSubspaceEqPart4
import Proofs.MatrixLinear.CoreArithmeticNs12PrimeNeZeroPart2
import Proofs.CoreArithmetic.AllDegreesFormRuleCoreArithmeticEq

section

open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace CoreArithmeticNs1026
open MatrixLinearNs370

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ}
  {lam : ℝ≥0}

omit [NeZero p] in
theorem core_arithmetic_prop_lem_918 (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    ConvexMeasureConeNs14 (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) ∧
      ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι l} (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m))) := by
  have e : coreArithmeticDef_62 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) = MatrixLinearNs1650.mvpolyPolyDef_42 (convexMeasureDef_40 l) (m + 1) := by simp [coreArithmeticDef_62, MatrixLinearNs1650.mvpolyPolyDef_42]
  have convex_measure_eq_lem_1910 := S.convex_measure_le_lem_3974 ok.pf (le_refl (m + 1))
  rw [e, S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 _ _), S.matrix_linear_eq_lem_13140 ok.pf matrix_linear_eq_lem_12532 le_rfl]
  exact ⟨convex_measure_eq_lem_1910.coreArithmeticDef_824 _ matrix_linear_eq_lem_8334,
    (convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (matrix_linear_eq_lem_8334 (ι := ι) (l := l))).convex_measure_prop_lem_1182
        (prime_eq_zero_lem_4 (Finset.mem_singleton_self _))⟩

theorem core_arithmetic_prop_lem_80 (hU : IsOpen U) (hI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : ConvexMeasureConeNs14 (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) l)) ∧
      ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι l} (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) l)) :=
  ⟨(S.matrix_linear_exists_lem_852 ok (.inr (submodule_eq_lem_464 1 l))).1, (matrix_linear_eq_lem_934 p W D S U lam m ι l hU hI ok).2⟩

omit [NeZero p] in
theorem core_arithmetic_prop_of_disjoint_lem_6 {I I' : Finset CombinatoricsGraphNs16} (hd : Disjoint I I') (N : ConvexMeasureCellNs8 W.M)
    (hu : ConvexMeasureConeNs26 I N.up)
    (hd' : ConvexMeasureConeNs26 I N.deriv_norm_integral_le_lem_2) {z : W.M.F} (hz : ConvexMeasureConeNs14 z) (on : ConvexMeasureConeNs26 I' z) :
        FilteredRingGrading.WittSubspacePointsNs4 N.up N.deriv_norm_integral_le_lem_2 z := by
  rw [N.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330, convex_measure_eq_zero_of_disjoint_lem_2 hd.symm hz on hu, convex_measure_eq_zero_of_disjoint_lem_2 hd.symm hz on hd', add_zero]

end CoreArithmeticNs1026

open MatrixLinearNs370 CoreArithmeticNs1026 in
theorem disjoint_eq_lem_56 : CoreArithmeticNs1026 := by
  intro p _ _ W _ D S U lam m hU hI ok o _ ι N N' hu hd hu' hd'
  have ne : Disjoint ({IsCoreArithmeticIffPred60 p m ι 1} : Finset CombinatoricsGraphNs16) {IsCoreArithmeticIffPred60 p o ι 0} := by
    refine Finset.disjoint_singleton.2 fun e => ?_
    have := ι.injective (congrArg Prod.snd e)
    exact one_ne_zero this
  have bu := core_arithmetic_prop_lem_918 S ok m ι 1
  have IsMvpolyPolyCardExistsPred10 := core_arithmetic_prop_lem_80 S hU hI ok m ι 1
  have h_eq_hyp_2376 := core_arithmetic_prop_lem_918 S ok o ι 0
  have norm_sum_le_of_compact_lem_2 := core_arithmetic_prop_lem_80 S hU hI ok o ι 0
  rw [← hu, ← hd] at *
  rw [← hu', ← hd'] at *
  refine ⟨fun b => ?_, fun i j => ?_⟩
  · cases b
    exacts [N'.matrix_linear_eq_lem_3368, N.matrix_linear_eq_lem_3368]
  · cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨N'.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640, N'.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1652⟩
    · exact ⟨core_arithmetic_prop_of_disjoint_lem_6 ne.symm N' h_eq_hyp_2376.2 norm_sum_le_of_compact_lem_2.2 bu.1 bu.2,
          core_arithmetic_prop_of_disjoint_lem_6 ne.symm N' h_eq_hyp_2376.2 norm_sum_le_of_compact_lem_2.2 IsMvpolyPolyCardExistsPred10.1 IsMvpolyPolyCardExistsPred10.2⟩
    · exact ⟨core_arithmetic_prop_of_disjoint_lem_6 ne N bu.2 IsMvpolyPolyCardExistsPred10.2 h_eq_hyp_2376.1 h_eq_hyp_2376.2,
          core_arithmetic_prop_of_disjoint_lem_6 ne N bu.2 IsMvpolyPolyCardExistsPred10.2 norm_sum_le_of_compact_lem_2.1 norm_sum_le_of_compact_lem_2.2⟩
    · exact ⟨N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640, N.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1652⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

open MatrixLinearNs370 MatrixLinearNs2396 MatrixLinearNs2036 in
theorem matrix_linear_eq_lem_9278 : IsZmodLePred8 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c IsArtinGaloisEqPred2082 N N' _ h_step_hyp_26672 hunif h_le_hyp_1094 h_tot_deg_le_hyp_6 h_le_hyp_6818 h_step_hyp_33090
  have hγ := ok.pf
  have hγ' : CombinatoricsGraphNs812 p (lam • primeDef_52 p - artinGaloisDef_1432 U) := (convex_measure_subset_lem_40.smul lam).core_arithmetic_prop_lem_12 hγ.1.1
  have hj : o + 1 ≤ m + 1 := ho
  set V := polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)
  set E := polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)
  set I₀ := injDef_114 (p ^ (o + 1)) ι {0}
  set I₁ := injDef_114 (p ^ (m + 1)) ι {1}
  have hd : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]
    intro a h₁ h₂
    simp only [I₀, I₁, Finset.image_singleton, Finset.mem_singleton] at h₁ h₂
    rw [h₁, val_iff_lem_8, val_iff_lem_8] at h₂
    exact absurd (ι.injective (Prod.ext_iff.1 h₂).2) (by decide)
  have IsMvpolyPolyDerivEqPred2 : DependsOn V (I₀ : Set CombinatoricsGraphNs16) := matrix_linear_prop_of_supp_zmod_lem ι Finsupp.support_single_subset
  have IsConvexMeasureEqPred148 : DependsOn E (I₁ : Set CombinatoricsGraphNs16) := matrix_linear_prop_of_supp_zmod_lem ι Finsupp.support_single_subset
  have hV : MatrixLinearNs1134 V := matrix_linear_eq_lem_8334 0
  have hE : MatrixLinearNs1134 E := matrix_linear_eq_lem_8334 1
  have h_step_hyp_10698 : Indep V E := convex_measure_prop_of_disjoint_lem_2 IsMvpolyPolyDerivEqPred2 IsConvexMeasureEqPred148 hd
  have zmodDef_72 : N'.up = S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) V := by
    rw [h_le_hyp_6818, S.matrix_linear_eq_lem_7706 (Submodule.fg_span_singleton _), ← matrix_linear_eq_lem_1652,
      S.matrix_linear_eq_lem_13140 hγ (show IsPrimeIffPred22 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) from zmod_iff_lem_54 1 0) le_rfl]
  have IsInjLePred4 : N.up = S.G (artinGaloisDef_1432 U) (m + 1) (m + 1) E := by
    rw [h_le_hyp_1094, S.matrix_linear_eq_lem_7706 (Submodule.fg_span_singleton _), ← matrix_linear_eq_lem_1652,
      S.matrix_linear_eq_lem_13140 hγ (show IsPrimeIffPred22 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) from zmod_iff_lem_54 1 1) le_rfl]
  have h_step_hyp_45148 : N'.deriv_norm_integral_le_lem_2 = S.co (artinGaloisDef_1432 U) lam (o + 1) V ⊞₂ lam • convexMeasureDef_424 W I₀ :=
    h_step_hyp_33090.trans (matrix_linear_eq_lem_934 p W Dg S U lam o ι 0 hU hI ok).1
  have h_step_hyp_48174 : N.deriv_norm_integral_le_lem_2 = S.co (artinGaloisDef_1432 U) lam (m + 1) E ⊞₂ lam • convexMeasureDef_424 W I₁ :=
    h_tot_deg_le_hyp_6.trans (matrix_linear_eq_lem_934 p W Dg S U lam m ι 1 hU hI ok).1
  have coreArithmeticDef_800 := matrix_linear_mem_of_submodule_matrix_lem_6 S hγ hV lam
  have IsSumEqPred54 := matrix_linear_mem_of_submodule_matrix_lem_6 S hγ hE lam
  have h_step_hyp_49058 := zmod_eq_lem_256 S hγ hV
  have mvpolyPolyDef_420 := zmod_eq_lem_256 S hγ hE
  have deriv_norm_integral_le_lem_2 : N'.deriv_norm_integral_le_lem_2 ⊞₂ N.deriv_norm_integral_le_lem_2 =
      (S.co (artinGaloisDef_1432 U) lam (o + 1) V ⊞₂ S.co (artinGaloisDef_1432 U) lam (m + 1) E) ⊞₂ lam • convexMeasureDef_424 W (I₀ ∪ I₁) := by
    rw [h_step_hyp_45148, h_step_hyp_48174, CoreArithmeticConeNs.core_arithmetic_eq_of_disjoint_lem_14 hd (coreArithmeticDef_800.2.convex_measure_prop_lem_1182 IsMvpolyPolyDerivEqPred2) (IsSumEqPred54.2.convex_measure_prop_lem_1182 IsConvexMeasureEqPred148)]
  have top : (S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) V ⊞₂ S.G (artinGaloisDef_1432 U) (m + 1) (m + 1) E) ⊞₂
      (S.co (artinGaloisDef_1432 U) lam (o + 1) V ⊞₂ S.co (artinGaloisDef_1432 U) lam (m + 1) E) = lam • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (I₀ ∪ I₁)) := by
    have h_eq_hyp_6230 := matrix_linear_prop_of_zmod_lem S hγ ok.le hV
    rw [(convex_measure_eq_lem_7626 h_step_hyp_10698 h_step_hyp_49058.1 coreArithmeticDef_800.1 h_eq_hyp_6230.box h_step_hyp_49058.2 coreArithmeticDef_800.2 mvpolyPolyDef_420.2 IsSumEqPred54.2).2.2, S.convex_measure_eq_lem_1078 hγ ok.le hV,
      S.convex_measure_eq_lem_1078 hγ ok.le hE, ← convex_measure_eq_lem_5054, matrix_linear_eq_lem_4528, matrix_linear_eq_lem_4528, ← disjoint_eq_lem_12 hd]
  have h_step_hyp_29334 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 IsArtinGaloisEqPred2082 E) := by
    have e : zmodZmodDef_158 IsArtinGaloisEqPred2082 E 0 false = IsArtinGaloisEqPred2082 := funext fun ω => by simp [zmodZmodDef_158]
    have := MatrixLinearNs2036.prime_integral_eq_lem hunif (a := false) (b := true) (by decide)
    rwa [e] at this
  set κ : ZMod (p ^ (m + 1)) := (p : ZMod (p ^ (m + 1))) ^ c
  set Y : towerBound → ZMod (p ^ (m + 1)) := fun ω => IsArtinGaloisEqPred2082 ω + κ * E ω
  set h_zmod_hyp_10 : towerBound → ZMod (p ^ (o + 1)) := fun ω => zmodZmodDef p (o + 1) (Y ω)
  have hYE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y E) := CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 h_step_hyp_29334 κ
  have hY : MatrixLinearNs1134 Y := (convex_measure_iff_lem_102.1 hYE).1
  have h_step_hyp_23804 : MatrixLinearNs1134 h_zmod_hyp_10 := ConvexMeasureNs1282.convex_measure_le_lem_882 hj hY
  have split : ∀ ω, h_zmod_hyp_10 ω = V ω + zmodZmodDef p (o + 1) κ * zmodZmodDef p (o + 1) (E ω) := fun ω => by
    simp only [h_zmod_hyp_10, Y]
    rw [zmod_le_lem_42 hj, zmod_le_lem_74 hj, ← congrFun h_step_hyp_26672 ω]
  have h_step_hyp_18714 : Indep h_zmod_hyp_10 E :=
    (convex_measure_iff_lem_102.1 hYE).2.2.mono (fun ω ω' e => congrArg (zmodZmodDef p (o + 1)) e) fun _ _ e => e
  have h_step_hyp_1622 : S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) h_zmod_hyp_10 = S.G (artinGaloisDef_1432 U) (m + 1) (o + 1) Y := by
    rw [S.convex_measure_le_lem_4182]
    rfl
  have low : ∀ γ, S.G γ (m + 1) (o + 1) IsArtinGaloisEqPred2082 = S.G γ (o + 1) (o + 1) V := fun γ => by
    rw [← S.convex_measure_eq_zero_lem_166 le_rfl hj]
    exact congrArg _ h_step_hyp_26672
  have wittSubspaceDef_454 : ∀ γ, CombinatoricsGraphNs812 p γ → S.G γ (o + 1) (o + 1) V ⊞₂ S.G γ (m + 1) (m + 1) E =
      S.G γ (m + 1) (o + 1) Y ⊞₂ S.G γ (m + 1) (m + 1) E := fun γ h_step_hyp_46566 => by
    have sh := S.zmod_prop_lem_66 h_step_hyp_46566 hj le_rfl (by omega : o + 1 ≤ m + 1 + c) 1 IsArtinGaloisEqPred2082 E h_step_hyp_29334
    simp only [mul_one] at sh
    rw [← low γ]
    exact sh.symm
  have h_step_hyp_60784 : ∀ n (Z : towerBound → ZMod (p ^ n)),
      S.co (artinGaloisDef_1432 U) lam n Z = S.G (lam • primeDef_52 p - artinGaloisDef_1432 U) n n Z ⊞₂ lam • IsCombinatoricsGraphLtPred14 Dg n Z := fun n Z => by
    rw [S.convex_measure_le_lem_4182]
    rfl
  have h_step_hyp_58512 : ConvexMeasureConeNs14 (lam • IsCombinatoricsGraphLtPred14 Dg (o + 1) V) ∧ ConvexMeasureConeNs2 V (lam • IsCombinatoricsGraphLtPred14 Dg (o + 1) V) :=
    ⟨((WittSubspaceNs1120.sum_le_lem_1262 (D := Dg) _).coreArithmeticDef_824 _ hV).smul lam,
        (closed_abs_eq_lem_2 _).1.smul lam _ ((WittSubspaceNs1120.sum_le_lem_1262 (D := Dg) _).eqv.polynomial_rings_exists_lem hV)⟩
  have prod_eq_lem_152 : ConvexMeasureConeNs14 (lam • IsCombinatoricsGraphLtPred14 Dg (m + 1) E) ∧ ConvexMeasureConeNs2 E (lam • IsCombinatoricsGraphLtPred14 Dg (m + 1) E) :=
    ⟨((WittSubspaceNs1120.sum_le_lem_1262 (D := Dg) _).coreArithmeticDef_824 _ hE).smul lam,
        (closed_abs_eq_lem_2 _).1.smul lam _ ((WittSubspaceNs1120.sum_le_lem_1262 (D := Dg) _).eqv.polynomial_rings_exists_lem hE)⟩
  have h_eq_hyp_492 := zmod_eq_lem_256 S hγ' hV
  have h_eq_hyp_1968 := zmod_eq_lem_256 S hγ' hE
  have IsMvpolyPolyEqPred34 : S.co (artinGaloisDef_1432 U) lam (o + 1) V ⊞₂ S.co (artinGaloisDef_1432 U) lam (m + 1) E =
      (S.G (lam • primeDef_52 p - artinGaloisDef_1432 U) (o + 1) (o + 1) V ⊞₂ S.G (lam • primeDef_52 p - artinGaloisDef_1432 U) (m + 1)
          (m + 1) E) ⊞₂
        (lam • IsCombinatoricsGraphLtPred14 Dg (o + 1) V ⊞₂ lam • IsCombinatoricsGraphLtPred14 Dg (m + 1) E) := by
    rw [h_step_hyp_60784, h_step_hyp_60784, (convex_measure_eq_lem_7626 h_step_hyp_10698 h_eq_hyp_492.1 h_step_hyp_58512.1 (h_step_hyp_60784 _ V ▸ coreArithmeticDef_800.1) h_eq_hyp_492.2 h_step_hyp_58512.2 h_eq_hyp_1968.2 prod_eq_lem_152.2).2.2]
  have h_subset_hyp_208 : (I₀ : Set CombinatoricsGraphNs16) ⊆ (I₀ ∪ I₁ : Finset CombinatoricsGraphNs16) :=
      Finset.coe_subset.2 Finset.subset_union_left
  have h_subset_hyp_168 : (I₁ : Set CombinatoricsGraphNs16) ⊆ (I₀ ∪ I₁ : Finset CombinatoricsGraphNs16) :=
      Finset.coe_subset.2 Finset.subset_union_right
  have hx : ConvexMeasureConeNs26 (I₀ ∪ I₁) (S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) V ⊞₂ S.G (artinGaloisDef_1432 U) (m + 1) (m + 1) E) :=
    (closed_disjoint_abs_exists_lem _).1.box _ (h_step_hyp_49058.2.convex_measure_prop_lem_1182 (IsMvpolyPolyDerivEqPred2.mono h_subset_hyp_208)) _ (mvpolyPolyDef_420.2.convex_measure_prop_lem_1182 (IsConvexMeasureEqPred148.mono h_subset_hyp_168))
  have hxc : ConvexMeasureConeNs14 (S.co (artinGaloisDef_1432 U) lam (o + 1) V ⊞₂ S.co (artinGaloisDef_1432 U) lam (m + 1) E) ∧
      ConvexMeasureConeNs26 (I₀ ∪ I₁) (S.co (artinGaloisDef_1432 U) lam (o + 1) V ⊞₂ S.co (artinGaloisDef_1432 U) lam (m + 1) E) :=
    ⟨CoreArithmeticNs74.core_arithmetic_eq_lem_20798 (S.convex_measure_le_lem_4352 hγ lam (o + 1)) (S.convex_measure_le_lem_4352 hγ lam (m + 1))
        (convex_measure_iff_lem_102.2 ⟨hV, hE, h_step_hyp_10698⟩),
      (closed_disjoint_abs_exists_lem _).1.box _ (coreArithmeticDef_800.2.convex_measure_prop_lem_1182 (IsMvpolyPolyDerivEqPred2.mono h_subset_hyp_208)) _ (IsSumEqPred54.2.convex_measure_prop_lem_1182 (IsConvexMeasureEqPred148.mono h_subset_hyp_168))⟩
  obtain ⟨-, -, -, polynomial_rings_prop_lem_2038⟩ := convex_measure_le_lem_1380 (B := WittSubspaceNs122.core_arithmetic_le_lem_6 (I₀ ∪ I₁)) ⟨hxc.1, matrix_linear_iff_lem_1192.2 hxc.2⟩
      (matrix_linear_iff_lem_1192.2 hx)
    (by rw [matrix_linear_eq_lem_13914]; exact top)
  rw [zmodDef_72, IsInjLePred4, deriv_norm_integral_le_lem_2, ← matrix_linear_iff_lem_1050]
  have h_eq_hyp_3076 := (zmod_eq_lem_256 S hγ h_step_hyp_23804).2
  refine polynomial_rings_prop_lem_2038 _ (matrix_linear_iff_lem_1192.2 (h_eq_hyp_3076.convex_measure_prop_lem_1182 fun ω ω' h => ?_)) ?_
  · rw [split, split, IsMvpolyPolyDerivEqPred2 fun n hn => h n (h_subset_hyp_208 hn), IsConvexMeasureEqPred148 fun n hn => h n (h_subset_hyp_168 hn)]
  have mass : CoreArithmeticNs3666.tensorLiouvilleDef_126 (S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) h_zmod_hyp_10) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (I₀ ∪ I₁))) =
      ((o + 1 : ℕ) : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) := by
    have coreArithmeticDef_2818 : IsMvpolyPolyIdealEqZeroPred12 W V = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀) := matrix_linear_eq_lem_4528 0
    have coreArithmeticDef_222 : IsMvpolyPolyIdealEqZeroPred12 W E = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₁) := matrix_linear_eq_lem_4528 1
    have e : IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (I₀ ∪ I₁)) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 h_zmod_hyp_10 E) := by
      rw [disjoint_eq_lem_12 hd, ← coreArithmeticDef_2818, ← coreArithmeticDef_222, ← (convex_measure_eq_zero_lem_1022 h_step_hyp_10698).1]
      refine convex_measure_eq_lem_5488 (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        have h₁ := split ω
        have h₂ := split ω'
        rw [show h_zmod_hyp_10 ω = h_zmod_hyp_10 ω' from e₁, show E ω = E ω' from e₂] at h₁
        exact add_right_cancel (h₁.symm.trans h₂)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        show h_zmod_hyp_10 ω = h_zmod_hyp_10 ω'
        rw [split, split, show V ω = V ω' from e₁, show E ω = E ω' from e₂]
    rw [e, (convex_measure_eq_zero_lem_106 h_step_hyp_18714 h_eq_hyp_3076).1, convex_measure_eq_lem_500, S.convex_measure_eq_lem_2468 hγ le_rfl h_step_hyp_23804]
  rw [matrix_linear_eq_lem_13914, mass, h_step_hyp_1622, wittSubspaceDef_454 _ hγ, IsMvpolyPolyEqPred34, wittSubspaceDef_454 _ hγ']
  have pos : ∀ u, ConvexMeasureNs956 u → 0 ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 (S.G (artinGaloisDef_1432 U) (m + 1) (o + 1) Y) u := fun u hu =>
    convex_measure_le_lem_1746 (S.convex_measure_le_lem_3974 hγ hj) (S.convex_measure_prop_lem_922 hγ hγ le_rfl le_rfl hj) hY hu
  have n₁ := pos _ ⟨I₁, mvpolyPolyDef_420.2.mono (combinatorics_graph_eq_lem_6060 IsConvexMeasureEqPred148)⟩
  have n₂ := pos _ ⟨I₁, h_eq_hyp_1968.2.mono (combinatorics_graph_eq_lem_6060 IsConvexMeasureEqPred148)⟩
  have n₃ := pos _ ⟨I₀ ∪ I₁, (closed_abs_eq_lem_2 _).1.box _ (h_step_hyp_58512.2.mono (combinatorics_graph_eq_lem_6060 (IsMvpolyPolyDerivEqPred2.mono h_subset_hyp_208))) _
    (prod_eq_lem_152.2.mono (combinatorics_graph_eq_lem_6060 (IsConvexMeasureEqPred148.mono h_subset_hyp_168)))⟩
  have b₁ := convex_measure_le_lem_3684 (S.G (artinGaloisDef_1432 U) (m + 1) (o + 1) Y) (S.G (artinGaloisDef_1432 U) (m + 1) (o + 1) Y)
    (S.G (artinGaloisDef_1432 U) (m + 1) (m + 1) E)
  have b₂ := convex_measure_le_lem_3684 (S.G (artinGaloisDef_1432 U) (m + 1) (o + 1) Y)
    (S.G (lam • primeDef_52 p - artinGaloisDef_1432 U) (m + 1) (o + 1) Y ⊞₂ S.G (lam • primeDef_52 p - artinGaloisDef_1432 U) (m + 1) (m + 1) E)
    (lam • IsCombinatoricsGraphLtPred14 Dg (o + 1) V ⊞₂ lam • IsCombinatoricsGraphLtPred14 Dg (m + 1) E)
  have b₃ := convex_measure_le_lem_3684 (S.G (artinGaloisDef_1432 U) (m + 1) (o + 1) Y) (S.G (lam • primeDef_52 p - artinGaloisDef_1432 U) (m + 1) (o + 1) Y)
    (S.G (lam • primeDef_52 p - artinGaloisDef_1432 U) (m + 1) (m + 1) E)
  have g₁ := S.gram (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) (m + 1) (o + 1) (o + 1) Y hγ hγ hj hj hY
  have g₂ := S.gram (artinGaloisDef_1432 U) (lam • primeDef_52 p - artinGaloisDef_1432 U) (m + 1) (o + 1) (o + 1) Y hγ hγ' hj hj hY
  rw [min_self] at g₁ g₂
  have key : (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U)) =
      ((o + 1 : ℕ) : ℝ) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) + ((o + 1 : ℕ) : ℝ) * primeIntegralPrimeDef p (artinGaloisDef_1432 U)
          (lam • primeDef_52 p - artinGaloisDef_1432 U) := by
    rw [← mul_add, matrix_linear_eq_lem_9798 hγ ok.le]
    ring
  change (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U)) ≤ _
  linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace MatrixLinearNs1038
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem combinatorics_graph_eq_lem_3244 (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : MatrixLinearNs370.convexMeasureDef_312) {a : IsSubmoduleIffPred42 p m}
    (ha : IsPrimeIffPred22 a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 a i) = S.G (artinGaloisDef_1432 U) (m + 1) i (MatrixLinearNs370.convex_measure_eq_lem_1760 g (polynomial_rings_iff_lem_218 ι a)) := by
  rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 a i), S.matrix_linear_eq_lem_13140 ok.pf ha hi, (S.convex_measure_le_lem_3974 ok.pf hi).eqv g _ (matrix_linear_eq_lem_4522 ha)]

theorem matrix_linear_eventually_lem_180 (hU : IsOpen U) (hI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {o : ℕ} (ι : ℕ ↪ ℕ)
    {a : IsSubmoduleIffPred42 p o}
    (ha : a 0 = 1) (N' : ConvexMeasureCellNs8 W.M) (hu : N'.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)))
    (hd : N'.deriv_norm_integral_le_lem_2 = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.WittSubspaceNs26 p D c (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.matrix_linear_prop_lem_788 hU hI ok o ι
  have hN : N' = (X.matrixLinearDef_216 0).map hφ := ConvexMeasureCellNs8.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.matrix_linear_eq_lem_11110]; rfl)
    (by rw [hd, ← e _ (.inr (submodule_eq_lem_464 _ _)), ← X.matrix_linear_mem_lem_578]; rfl)
  obtain ⟨c, hc⟩ := X.matrix_linear_ne_zero_lem_622 ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (ConvexMeasureCellNs8.WittSubspaceNs26.convex_measure_iff_lem_4 hφ).2 (hD ())

end MatrixLinearNs1038

open MatrixLinearNs1038 in
theorem matrix_linear_le_lem_1242 : MatrixLinearNs1038 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c IsArtinGaloisEqPred2082 N' _ h_step_hyp_26672 _ h_le_hyp_6818 h_step_hyp_33090
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({IsCoreArithmeticIffPred60 p o ι 1, IsCoreArithmeticIffPred60 p m ι 1} : Finset _)
  have h_step_hyp_48468 : MatrixLinearNs370.MatrixLinearNs1134 fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ω) := by
    have := (matrix_linear_eq_lem_8334 (ι := ι) (l := 1) (m := m)).comp
      (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [MatrixLinearNs370.zmod_eq_lem_752 hle]
    exact this
  obtain ⟨g, hg, h_step_hyp_15664⟩ := MatrixLinearNs370.conj (Z := polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o))
    (Z' := fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ω)) (I := I)
    (prime_eq_zero_lem_4 (by simp [I]))
    (fun _ _ h => congrArg (MatrixLinearNs370.zmodZmodDef p (o + 1)) (prime_eq_zero_lem_4 (by simp [I]) h))
    (MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 matrix_linear_eq_lem_8334 h_step_hyp_48468)
  have hd : Disjoint {IsCoreArithmeticIffPred60 p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have h_step_hyp_60748 : MatrixLinearNs370.convex_measure_eq_lem_1760 g (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0) :=
    CoreArithmeticNs12.CoreArithmeticNs2404.core_arithmetic_eq_of_disjoint_lem_10 hg hd (prime_eq_zero_lem_4 (Finset.mem_singleton_self _))
  set a : IsSubmoduleIffPred42 p o := convexMeasureDef_40 0 + (p : ZMod (p ^ (o + 1))) ^ c • convexMeasureDef_40 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) (fun ω =>
      MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω + (p : ZMod (p ^ (m + 1))) ^ c *
      polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ω)) = g • S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 a) := by
    rw [show coreArithmeticDef_62 a = mvpolyPolyDef_42 a (o + 1) from (matrix_linear_eq_lem_1652 a).symm,
        combinatorics_graph_eq_lem_3244 S ok ι g (zmod_eq_lem_702 ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun h_step_hyp_60748 ω
    have e1 := congrFun h_step_hyp_15664 ω
    have complexAnalyticDef_58 := congrFun h_step_hyp_26672 ω
    simp only [MatrixLinearNs370.convex_measure_eq_lem_1760, Function.comp_apply] at e0 e1 complexAnalyticDef_58 ⊢
    simp only [a, polynomial_rings_iff_lem_218, MatrixLinearNs370.zmod_eq_lem_1160, MatrixLinearNs370.norm_eq_lem_112] at e0 e1 ⊢
    have hp : MatrixLinearNs370.zmodZmodDef p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) =
        (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [MatrixLinearNs370.zmod_eq_lem_752 hle, map_pow, map_natCast]
    rw [MatrixLinearNs370.zmod_le_lem_42 hle, MatrixLinearNs370.zmod_le_lem_74 hle, complexAnalyticDef_58, e0, e1, hp]
  have up := (CoreArithmeticNs12.core_arithmetic_eq_lem_24030 p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have deriv_norm_integral_le_lem_2 := (matrix_linear_eq_lem_934 p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.prop_fld_1460 g) = N' := ConvexMeasureCellNs8.ext (by show g • N'.up = N'.up; rw [h_le_hyp_6818]; exact up)
    (by show g • N'.deriv_norm_integral_le_lem_2 = N'.deriv_norm_integral_le_lem_2; rw [h_step_hyp_33090]; exact deriv_norm_integral_le_lem_2)
  obtain ⟨c', hc'⟩ := matrix_linear_eventually_lem_180 S hU hI ok ι ha N' h_le_hyp_6818 h_step_hyp_33090
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (ConvexMeasureCellNs8.WittSubspaceNs26.convex_measure_iff_lem_4 (W.prop_fld_1460 g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace WittSubspaceNs650
variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_eq_lem_660 [NeZero p] (y : WittSubspaceNs46 p) : IsFrame (matrixZmodDef_6 y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixZmodDef_6] at this

end WittSubspaceNs650

end Arithmetic2.AllDegreesForm.WittSubspaceNs702

end

end
