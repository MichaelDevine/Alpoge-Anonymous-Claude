module

public import Proofs.CoreArithmetic.CoreArithmeticNs12MatrixLinearNs2168Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace WittSubspaceNs1106
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem witt_subspace_eq_lem_472 (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) :
    wittSubspaceDef_1040 g v = Finsupp.linearCombination (WittSubspaceNs46 p) (fun l => mvpolyPolyMvpolyDef_18 (g.1 (convexMeasureDef_40 l))) v :=
  (Finsupp.linearCombination_apply _ _).symm

theorem witt_subspace_eq_zero_lem_132 (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (convexMeasureDef_40 l) i = 0) : wittSubspaceDef_1040 g v i = 0 := by
  unfold wittSubspaceDef_1040
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [mvpolyPolyMvpolyDef_18, h l (Finsupp.mem_support_iff.1 hl)]

omit [Fact p.Prime] in
theorem witt_subspace_eq_zero_lem_38 {a : IsSubmoduleIffPred42 p m} (ha : a ∈ MatrixLinearNs1650.hyp (1 : MatrixLinearNs806 p m) 0) : a 0 = 0 := by
  have hle : MatrixLinearNs1650.hyp (1 : MatrixLinearNs806 p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha

def zmodPrimeDef_4 (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* AlgClosureLoc6 p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (AlgClosureLoc6 p)

def combinatoricsGraphDef_30 : WittSubspaceAbstractNs p →+ (ℕ →₀ AlgClosureLoc6 p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := AlgClosureLoc6 p)).toAddMonoidHom

def reduce (g : MatrixLinearNs806 p m) : (ℕ →₀ AlgClosureLoc6 p) →ₗ[AlgClosureLoc6 p] (ℕ →₀ AlgClosureLoc6 p) :=
  Finsupp.linearCombination (AlgClosureLoc6 p) fun l => (g.1 (convexMeasureDef_40 l)).mapRange (zmodPrimeDef_4 p m) (map_zero _)

theorem witt_eq_of_zmod_lem_2 (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : WittSubspaceNs46 p)) = zmodPrimeDef_4 p m x := by
  rw [map_natCast, zmodPrimeDef_4, ZMod.castHom_apply, ZMod.natCast_val]

theorem witt_eq_lem_28 (x : WittSubspaceNs46 p) (a : IsSubmoduleIffPred42 p m) :
    combinatoricsGraphDef_30 (x • mvpolyPolyMvpolyDef_18 a) = WittVector.constantCoeff x • a.mapRange (zmodPrimeDef_4 p m) (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : WittSubspaceNs46 p)) = WittVector.constantCoeff x * zmodPrimeDef_4 p m (a i)
  rw [map_mul, witt_eq_of_zmod_lem_2]

theorem abs_eq_lem_72 (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) : combinatoricsGraphDef_30 (wittSubspaceDef_1040 g v) = reduce g (combinatoricsGraphDef_30 v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [witt_subspace_eq_lem_472]
  | add v w core_arithmetic_eq_lem_15176 hw =>
    rw [witt_subspace_eq_lem_472, map_add, ← witt_subspace_eq_lem_472,
      ← witt_subspace_eq_lem_472, map_add, core_arithmetic_eq_lem_15176, hw, map_add, map_add]
  | single l x =>
    rw [wittSubspaceDef_1040, Finsupp.sum_single_index (by rw [zero_smul]), witt_eq_lem_28]
    simp [combinatoricsGraphDef_30, reduce, Finsupp.linearCombination_single]

theorem witt_subspace_eq_lem_1828 (g : MatrixLinearNs806 p m) (a : IsSubmoduleIffPred42 p m) :
    reduce g (a.mapRange (zmodPrimeDef_4 p m) (map_zero _)) = (g.1 a).mapRange (zmodPrimeDef_4 p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have h_prod_hyp_2 : (Finsupp.single l r : IsSubmoduleIffPred42 p m) = r • convexMeasureDef_40 l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, h_prod_hyp_2, map_smul]
    ext i
    simp

theorem inj_eq_lem_410 (g : MatrixLinearNs806 p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have h_step_hyp_16948 : (g⁻¹).1 (g.1 (convexMeasureDef_40 l)) = convexMeasureDef_40 l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have h_prod_hyp_2 : reduce g (Finsupp.single l b) = b • (g.1 (convexMeasureDef_40 l)).mapRange (zmodPrimeDef_4 p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, h_prod_hyp_2, map_smul, witt_subspace_eq_lem_1828, h_step_hyp_16948, Finsupp.mapRange_single, map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem witt_coeff_iff_lem (x : WittSubspaceNs46 p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x (by simpa using h)⟩

theorem witt_subspace_eq_lem_972 (g : MatrixLinearNs806 p m) {v : WittSubspaceAbstractNs p} (core_arithmetic_eq_lem_15176 : v.IsWittSubspaceExistsPred4) : (wittSubspaceDef_1040 g v).IsWittSubspaceExistsPred4 := by
  obtain ⟨l, hl⟩ := core_arithmetic_eq_lem_15176
  have coeff_ne_zero_of_val_lem : combinatoricsGraphDef_30 v ≠ 0 := fun h =>
    (witt_coeff_iff_lem _).1 hl (by simpa [combinatoricsGraphDef_30] using DFunLike.congr_fun h l)
  have hne' : combinatoricsGraphDef_30 (wittSubspaceDef_1040 g v) ≠ 0 := by
    rw [abs_eq_lem_72]
    exact fun h => coeff_ne_zero_of_val_lem (inj_eq_lem_410 g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (witt_coeff_iff_lem _).2 (by simpa [combinatoricsGraphDef_30] using hi)⟩

end WittSubspaceNs1106

open WittSubspaceNs1106 in
theorem witt_subspace_ne_zero_lem_132 : WittSubspaceNs1106 := by
  intro p _ m g v i abs_sum_le_lem_246 _ h_cont_hyp_126 core_arithmetic_eq_lem_15176
  refine ⟨witt_subspace_eq_zero_lem_132 g v 0 fun l hl => ?_, witt_subspace_eq_lem_972 g core_arithmetic_eq_lem_15176,
    witt_subspace_eq_zero_lem_132 g v i, fun c => ?_⟩
  · have h_ne_zero_hyp_608 : l ≠ 0 := by
      rintro rfl
      exact hl abs_sum_le_lem_246
    have hmem : convexMeasureDef_40 l ∈ MatrixLinearNs1650.hyp (1 : MatrixLinearNs806 p m) 0 := Submodule.subset_span ⟨l, h_ne_zero_hyp_608, rfl⟩
    refine witt_subspace_eq_zero_lem_38 ?_
    rw [← h_cont_hyp_126]
    exact Submodule.mem_map_of_mem hmem
  · simp only [witt_subspace_eq_lem_472, map_smul]

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
