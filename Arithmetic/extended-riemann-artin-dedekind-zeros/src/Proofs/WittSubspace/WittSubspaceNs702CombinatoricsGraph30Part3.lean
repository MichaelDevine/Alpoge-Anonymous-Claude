module

public import Proofs.CoreArithmetic.WittSubspaceNs702ZmodEqPred34Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureExistsPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370Zmod30Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def combinatoricsGraphDef_30 (v : WittSubspaceAbstractNs p) : ℕ →₀ AlgClosureLoc6 p := v.mapRange WittVector.constantCoeff (map_zero _)

private def core_arithmetic_le_lem_82 (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* AlgClosureLoc6 p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (AlgClosureLoc6 p)

private def zmodDef_246 (g : MatrixLinearNs806 p m) : (ℕ →₀ AlgClosureLoc6 p) →ₗ[AlgClosureLoc6 p] (ℕ →₀ AlgClosureLoc6 p) :=
  Finsupp.linearCombination (AlgClosureLoc6 p) fun l => (g.1 (convexMeasureDef_40 l)).mapRange (core_arithmetic_le_lem_82 p m) (map_zero _)

private theorem zmod_eq_lem_234 (x : ZMod (p ^ (m + 1))) : core_arithmetic_le_lem_82 p m x = (x.val : AlgClosureLoc6 p) := by
  rw [core_arithmetic_le_lem_82, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem witt_subspace_eq_lem_3290 (g : MatrixLinearNs806 p m) (a : IsSubmoduleIffPred42 p m) :
    zmodDef_246 g (a.mapRange (core_arithmetic_le_lem_82 p m) (map_zero _)) = (g.1 a).mapRange (core_arithmetic_le_lem_82 p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hx, hy, map_add, Finsupp.mapRange_add (map_add _)]
  | single l c =>
    rw [Finsupp.mapRange_single, zmodDef_246, Finsupp.linearCombination_single]
    have : (Finsupp.single l c : IsSubmoduleIffPred42 p m) = c • convexMeasureDef_40 l := by simp
    rw [this, map_smul]
    ext k
    simp [map_mul]

private theorem witt_subspace_eq_lem_1308 (g : MatrixLinearNs806 p m) (x : ℕ →₀ AlgClosureLoc6 p) : zmodDef_246 g⁻¹ (zmodDef_246 g x) = x := by
  have : (zmodDef_246 g⁻¹).comp (zmodDef_246 g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l c => ?_
    have e : zmodDef_246 g (Finsupp.single l c) = c • (g.1 (convexMeasureDef_40 l)).mapRange (core_arithmetic_le_lem_82 p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, LinearMap.id_apply, e, map_smul, witt_subspace_eq_lem_3290]
    have : (g⁻¹).1 (g.1 (convexMeasureDef_40 l)) = convexMeasureDef_40 l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    rw [this]
    ext k
    simp [Finsupp.single_apply]
  exact congrArg (fun f : (ℕ →₀ AlgClosureLoc6 p) →ₗ[AlgClosureLoc6 p] (ℕ →₀ AlgClosureLoc6 p) => f x) this

private theorem abs_eq_lem_72 (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) : combinatoricsGraphDef_30 (wittSubspaceDef_1040 g v) = zmodDef_246 g (combinatoricsGraphDef_30 v) := by
  unfold combinatoricsGraphDef_30
  rw [zmodDef_246, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intros; simp),
    wittSubspaceDef_1040]
  ext k
  simp only [Finsupp.mapRange_apply, Finsupp.sum_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mvpolyPolyMvpolyDef_18, Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, map_mul, map_natCast, zmod_eq_lem_234]

private theorem witt_subspace_iff_lem_96 (v : WittSubspaceAbstractNs p) : v.IsWittSubspaceExistsPred4 ↔ combinatoricsGraphDef_30 v ≠ 0 := by
  constructor
  · rintro ⟨l, hl⟩ h
    have := (hl.map (WittVector.constantCoeff : WittSubspaceNs46 p →+* AlgClosureLoc6 p)).ne_zero
    exact this (by simpa [combinatoricsGraphDef_30] using DFunLike.congr_fun h l)
  · intro h
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 h
    exact ⟨l, WittVector.isUnit_of_coeff_zero_ne_zero _ (by simpa [combinatoricsGraphDef_30] using hl)⟩

private theorem witt_subspace_eq_lem_972 (g : MatrixLinearNs806 p m) {v : WittSubspaceAbstractNs p} (core_arithmetic_eq_lem_15176 : v.IsWittSubspaceExistsPred4) : (wittSubspaceDef_1040 g v).IsWittSubspaceExistsPred4 := by
  rw [witt_subspace_iff_lem_96] at core_arithmetic_eq_lem_15176 ⊢
  intro h
  rw [abs_eq_lem_72] at h
  exact core_arithmetic_eq_lem_15176 (by rw [← witt_subspace_eq_lem_1308 g (combinatoricsGraphDef_30 v), h, map_zero])

private theorem sum_zmod_ne_zero_lem_2 {A : Type} [Fintype A] (k : A) : IsCoreArithmeticExistsPred320 A k ≠ 0 := Nat.succ_ne_zero _

private theorem witt_subspace_exists_lem_146 {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) (k : A) : sumZmodDef_2 r (IsCoreArithmeticExistsPred320 A k) = r k := by
  classical
  simp [sumZmodDef_2, Finsupp.finsetSum_apply, Finsupp.single_apply, (IsCoreArithmeticExistsPred320 A).injective.eq_iff]

private theorem witt_subspace_ne_zero_lem_276 {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) {l : ℕ} (hl : ∀ k, IsCoreArithmeticExistsPred320 A k ≠ l) :
    sumZmodDef_2 r l = 0 := by
  classical
  simp [sumZmodDef_2, Finsupp.finsetSum_apply, hl]

private theorem witt_subspace_prop_of_matrix_lem_36 {A σ : Type} [Fintype A] {w : Matrix σ A (WittSubspaceNs46 p)} (hw : IsFrame w) (α : σ) :
    (sumZmodDef_2 (w α)).IsWittSubspaceExistsPred4 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (hw.ne_zero α)
  exact ⟨IsCoreArithmeticExistsPred320 A k, by rw [witt_subspace_exists_lem_146]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hk⟩

private theorem zmod_dvd_lem_2 (n : ℤ) :
    (p : WittSubspaceNs46 p) ^ (m + 1) ∣ (((n : ZMod (p ^ (m + 1))).val : ℕ) : WittSubspaceNs46 p) - (n : WittSubspaceNs46 p) := by
  have e : (((n : ZMod (p ^ (m + 1))).val : ℕ) : WittSubspaceNs46 p) = (((n : ZMod (p ^ (m + 1))).val : ℤ) : WittSubspaceNs46 p) := by
    norm_cast
  refine ⟨-((n / ((p ^ (m + 1) : ℕ) : ℤ) : ℤ) : WittSubspaceNs46 p), ?_⟩
  rw [e, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem sum_eq_of_zmod_lem_16 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (β : A) :
    (∑ γ, c γ • (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A γ) : IsSubmoduleIffPred42 p m)) (IsCoreArithmeticExistsPred320 A β) = c β := by
  classical
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, (IsCoreArithmeticExistsPred320 A).injective.eq_iff]

omit [Fact p.Prime] in
private theorem sum_eq_zero_of_zmod_lem_2 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) {l : ℕ} (hl : ∀ β, IsCoreArithmeticExistsPred320 A β ≠ l) :
    (∑ γ, c γ • (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A γ) : IsSubmoduleIffPred42 p m)) l = 0 := by
  classical
  simp [Finsupp.finsetSum_apply, hl]

private theorem sum_eq_lem_1088 (g : MatrixLinearNs806 p m) {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) :
    wittSubspaceDef_1040 g (sumZmodDef_2 r) = ∑ k, r k • mvpolyPolyMvpolyDef_18 (g.1 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k))) := by
  rw [wittSubspaceDef_1040, sumZmodDef_2, ← Finsupp.sum_finsetSum_index (h := fun l x => x • mvpolyPolyMvpolyDef_18 (g.1 (convexMeasureDef_40 l))) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index (zero_smul _ _)

section CombinatoricsGraphNs704
variable {A A' σ : Type} [Fintype A] [Fintype A'] (g : MatrixLinearNs806 p m) (L : Matrix A A' ℤ)
  (hg : ∀ k, g.1 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A' β) : IsSubmoduleIffPred42 p m))
include hg

private theorem matrix_eq_zero_lem_66 (r : A → WittSubspaceNs46 p) {l : ℕ} (hl : ∀ β, IsCoreArithmeticExistsPred320 A' β ≠ l) : wittSubspaceDef_1040 g (sumZmodDef_2 r) l = 0 := by
  rw [sum_eq_lem_1088, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.smul_apply, mvpolyPolyMvpolyDef_18, Finsupp.mapRange_apply, hg, sum_eq_zero_of_zmod_lem_2 _ hl]
  simp

private theorem witt_subspace_prop_of_matrix_lem_38 (w : Matrix σ A (WittSubspaceNs46 p)) (α : σ) :
    (wittSubspaceDef_1040 g (sumZmodDef_2 (w α))).IsAbsEqPred2 (m + 1) (sumZmodDef_2 ((w * L.map (Int.cast : ℤ → WittSubspaceNs46 p)) α)) := by
  intro l
  by_cases hl : ∃ β, IsCoreArithmeticExistsPred320 A' β = l
  · obtain ⟨β, rfl⟩ := hl
    rw [witt_subspace_exists_lem_146, Matrix.mul_apply, sum_eq_lem_1088, Finsupp.finsetSum_apply, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, mvpolyPolyMvpolyDef_18, Finsupp.mapRange_apply, hg, sum_eq_of_zmod_lem_16, Matrix.map_apply, ← mul_sub]
    exact Dvd.dvd.mul_left (zmod_dvd_lem_2 _) _
  · simp only [not_exists] at hl
    rw [matrix_eq_zero_lem_66 g L hg _ hl, witt_subspace_ne_zero_lem_276 _ hl, sub_zero]
    exact dvd_zero _
end CombinatoricsGraphNs704

theorem witt_subspace_eq_lem_2524 : IsMatrixSumZmodEqPred := by
  intro spec move names p _ _ W _ D S U lam m hU hI ok R A A' σ _ _ _ _ _ Z L w a IsConvexMeasureExistsPred82 h_mem_hyp_862 hw
  obtain ⟨g, matrixLinearDef_936, polyDef_88, hg⟩ := names p m Z L IsConvexMeasureExistsPred82 h_mem_hyp_862
  have image : ∀ k, convex_measure_eq_lem_1760 (matrix_linear_prop_lem_30 m Z) (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (g.1 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k)))) =
      fun ω => ∑ β, (L k β : ZMod (p ^ (m + 1))) * Z β ω := by
    intro k
    rw [hg k, polynomial_rings_iff_lem_218, MatrixLinearNs370.MatrixLinearNs2036.sum_mem_lem_1086]
    funext ω
    simp only [convex_measure_eq_lem_1760, Function.comp_apply, MatrixLinearNs370.matrix_linear_prop_of_mvpoly_poly_lem_16]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← spec p m Z IsConvexMeasureExistsPred82 β]
    rfl
  unfold coreArithmeticDef_1760
  rw [MatrixLinearNs370.abs_eq_lem_178, MatrixLinearNs370.abs_eq_lem_178]
  refine congrArg _ (funext fun α => ?_)
  rw [MatrixLinearNs370.abs_eq_lem_178, MatrixLinearNs370.abs_eq_lem_178]
  refine congrArg _ (funext fun j => ?_)
  rw [smul_comm _ (a (α, j)), smul_comm _ (a (α, j))]
  congr 1
  have abs_sum_le_lem_246 : sumZmodDef_2 (w α) 0 = 0 := witt_subspace_ne_zero_lem_276 _ sum_zmod_ne_zero_lem_2
  have hvU := witt_subspace_prop_of_matrix_lem_36 hw α
  have hj : (j : ℕ) + 1 ≤ m + 1 := by omega
  have compat : ∀ l, sumZmodDef_2 (w α) l ≠ 0 →
      convex_measure_eq_lem_1760 (matrix_linear_prop_lem_30 m fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω)
              (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) =
        convex_measure_eq_lem_1760 (matrix_linear_prop_lem_30 m Z) (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (g.1 (convexMeasureDef_40 l))) := by
    intro l hl
    obtain ⟨k, rfl⟩ : ∃ k, IsCoreArithmeticExistsPred320 A k = l := by
      by_contra hn
      exact hl (witt_subspace_ne_zero_lem_276 _ fun k hk => hn ⟨k, hk⟩)
    rw [spec p m _ h_mem_hyp_862 k, image k]
  rw [move p W D S U lam m hU hI ok R (matrix_linear_prop_lem_30 m Z) _ g (sumZmodDef_2 (w α)) _ abs_sum_le_lem_246 hvU hj matrixLinearDef_936 polyDef_88 compat,
    R.Λ.congr _ _ _ (matrix_eq_zero_lem_66 g L hg _ sum_zmod_ne_zero_lem_2) (witt_subspace_ne_zero_lem_276 _ sum_zmod_ne_zero_lem_2)
      (witt_subspace_eq_lem_972 g hvU) hj (witt_subspace_prop_of_matrix_lem_38 g L hg w α)]

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
