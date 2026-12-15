module

public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62
import Proofs.MatrixLinear.MatrixLinearLatticeNsLatticeMatrixLinearLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

namespace MatrixLinearNs850
def Over (𝒩 : Set (CoreArithmeticNs3798 p m)) (x : Ω.F) : Prop :=
  ∀ (M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (Φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (n : ConvexMeasureCellNs8 M),
    (∀ N ∈ 𝒩, n.WittSubspacePointsNs4 (artin_galois_eq_lem_1890 h (X.ζ N))) → n.WittSubspacePointsNs4 (artin_galois_eq_lem_1890 h x)
def MatrixLinearNs2312 (𝒩 : Set (CoreArithmeticNs3798 p m)) (φ : TensorLiouvilleTellNs Ω) : Prop :=
  ∀ (M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (Φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (n : ConvexMeasureCellNs8 M),
    (∀ N ∈ 𝒩, n.WittSubspacePointsNs4 (artin_galois_eq_lem_1890 h (X.ζ N))) → n.ConvexMeasureCellNs6 (convexMeasureDef_478 Φ φ)
variable {X} {𝒩 h_step_hyp_40838 : Set (CoreArithmeticNs3798 p m)} {x y : Ω.F} {φ ψ : TensorLiouvilleTellNs Ω} {c : ℝ}
theorem Over.zeta {N : CoreArithmeticNs3798 p m} (h : N ∈ 𝒩) : X.Over 𝒩 (X.ζ N) := fun _ _ _ _ hn => hn N h
theorem Over.box (h : X.Over 𝒩 x) (h' : X.Over 𝒩 y) : X.Over 𝒩 (x ⊞₂ y) := fun M Φ l n hn => by
  rw [artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_lem_1150]
  exact n.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (h M Φ l n hn) (h' M Φ l n hn)
theorem Over.mvpoly_poly_eq_lem_20 : X.Over 𝒩 0 := fun M Φ l n _ => by
  rw [artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_zero_lem_734, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 n.up]
  exact n.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 n.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640 0
theorem Over.tensor_liouville_prop_lem_2 {u : (TensorLiouvilleTellNs Ω)ˣ} (hu : X.MatrixLinearNs2312 𝒩 u.1) (h : X.Over 𝒩 x) : X.Over 𝒩 (convexMeasureDef_274 u • x) :=
  fun M Φ l n hn => by
    rw [convex_measure_eq_lem_1438]
    exact ConvexMeasureCellNs8.ConvexMeasureCellNs6.polynomial_rings_prop_lem_2038 (hu M Φ l n hn) (h M Φ l n hn)
theorem MatrixLinearNs2312.mvpoly_poly_eq_lem : X.MatrixLinearNs2312 𝒩 1 := fun M Φ l n _ f => by
  rw [map_one]
  exact Commute.one_right _
theorem MatrixLinearNs2312.mul (h : X.MatrixLinearNs2312 𝒩 φ) (h' : X.MatrixLinearNs2312 𝒩 ψ) : X.MatrixLinearNs2312 𝒩 (φ * ψ) := fun M Φ l n hn => by
  rw [map_mul]
  exact (h M Φ l n hn).mul (h' M Φ l n hn)
theorem MatrixLinearNs2312.core_arithmetic_eq_lem_90 {u : (TensorLiouvilleTellNs Ω)ˣ} (h : X.MatrixLinearNs2312 𝒩 u.1) : X.MatrixLinearNs2312 𝒩 u⁻¹.1 :=
  fun M Φ l n hn => ConvexMeasureCellNs8.ConvexMeasureCellNs6.core_arithmetic_eq_lem_90 (u := Units.map (convexMeasureDef_478 Φ).toMonoidHom u) (h M Φ l n hn)
theorem MatrixLinearNs2312.polynomial_rings_eq_lem_74 {N : ConvexMeasureCellNs8 Ω} (h : X.Over 𝒩 N.up) (h' : X.Over 𝒩 N.deriv_norm_integral_le_lem_2) (f : ℝ → AlgClosureLoc6 p) : X.MatrixLinearNs2312 𝒩 (N.polynomial_rings_eq_lem_74 f) :=
  fun M Φ l n hn => by
    rw [N.convex_measure_eq_lem_1686 l]
    exact ConvexMeasureCellNs8.convex_measure_eq_lem_7444 (m := N.map l) (h M Φ l n hn) (h' M Φ l n hn) f
private theorem matrix_linear_eq_lem_4664 (k k' : ℕ →₀ ℤ) : (X.core_arithmetic_le_lem_114 (k + k')).up = (X.core_arithmetic_le_lem_114 k).up ⊞₂ (X.core_arithmetic_le_lem_114 k').up := by
  have add : matrix_linear_prop_of_mvpoly_poly_lem_16 (k + k') = matrix_linear_prop_of_mvpoly_poly_lem_16 k + matrix_linear_prop_of_mvpoly_poly_lem_16 k' := funext fun v =>
    Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [Int.cast_add, add_mul]
  refine .trans (congrArg X.C.core_arithmetic_eq_of_matrix_lem_476 ?_) (X.C.convex_measure_eq_lem_2026 _ _)
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (.of_eq add)
private theorem matrix_linear_eq_zero_lem_1224 : (X.core_arithmetic_le_lem_114 0).up = 0 := by
  refine .trans (congrArg X.C.core_arithmetic_eq_of_matrix_lem_476 ?_) X.C.convex_measure_eq_zero_lem_44
  have zero : matrix_linear_prop_of_mvpoly_poly_lem_16 0 = 0 := funext fun v => Finsupp.sum_zero_index
  exact Lp.ext ((MemLp.coeFn_toLp _).trans ((EventuallyEq.of_eq zero).trans (Lp.coeFn_zero ℝ 2 X.C.ν).symm))
private theorem matrix_linear_eq_lem_9846 (k : ℕ →₀ ℤ) : (X.core_arithmetic_le_lem_114 (-k)).up = (X.core_arithmetic_le_lem_114 k).deriv_norm_integral_le_lem_2 := by rw [matrix_linear_eq_lem_6400]; rfl
private def matrixLinearDef_840 (X : MatrixLinearNs850 m Ω κ) (𝒩 : Set (CoreArithmeticNs3798 p m)) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | X.Over 𝒩 (X.core_arithmetic_le_lem_114 k).up ∧ X.Over 𝒩 (X.core_arithmetic_le_lem_114 (-k)).up}
  zero_mem' := by rw [Set.mem_ofPred_eq, neg_zero, matrix_linear_eq_zero_lem_1224]; exact ⟨.mvpoly_poly_eq_lem_20, .mvpoly_poly_eq_lem_20⟩
  add_mem' h h' := by rw [Set.mem_ofPred_eq, neg_add, matrix_linear_eq_lem_4664, matrix_linear_eq_lem_4664]; exact ⟨h.1.box h'.1, h.2.box h'.2⟩
  neg_mem' h := by rw [Set.mem_ofPred_eq, neg_neg]; exact h.symm
theorem matrix_linear_prop_lem_1550 {k : ℕ →₀ ℤ} (h : ∀ l, k l ≠ 0 → coreArithmeticDef_62 (convexMeasureDef_40 l) ∈ 𝒩 ∧ hyp 1 l ∈ 𝒩) :
    X.Over 𝒩 (X.core_arithmetic_le_lem_114 k).up ∧ X.Over 𝒩 (X.core_arithmetic_le_lem_114 k).deriv_norm_integral_le_lem_2 := by
  rw [← matrix_linear_eq_lem_9846]
  change k ∈ matrixLinearDef_840 X 𝒩
  rw [← Finsupp.sum_single k]
  refine sum_mem fun l hl => ?_
  obtain ⟨line, off⟩ := h l (Finsupp.mem_support_iff.1 hl)
  rw [← mul_one (k l), ← smul_eq_mul, ← Finsupp.smul_single]
  refine (matrixLinearDef_840 X 𝒩).zsmul_mem ⟨?_, ?_⟩ _
  · exact X.matrix_linear_eq_lem_11110 l ▸ Over.zeta line
  · rw [matrix_linear_eq_lem_9846]
    exact X.matrix_linear_mem_lem_578 l ▸ Over.zeta off

private theorem abs_exists_lem_142 (X : MatrixLinearNs850 m Ω κ) (g : MatrixLinearNs806 p m) (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ (M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (Φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (n : ConvexMeasureCellNs8 M),
      (∀ N ∈ {N | MatrixLinearNs2552 g l N}, n.WittSubspacePointsNs4 (artin_galois_eq_lem_1890 h (X.ζ N))) ∧
      ∀ {N : CoreArithmeticNs3798 p m} {x : Ω.F}, N.FG → N ≤ hyp g l → X.Over {N | MatrixLinearNs2552 g l N} x → n.WittSubspacePointsNs4 (artin_galois_eq_lem_1890 h (x ⊞₂ X.ζ N)) ∧
        artin_galois_eq_lem_1890 h (x ⊞₂ X.ζ (N ⊔ mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j)) = artin_galois_eq_lem_1890 h (x ⊞₂ X.ζ N) ⊞₂ n.up := by
  obtain ⟨M, Φ, h, o, matrix_linear_eq_lem_3368, polynomial_rings_prop_lem_2038⟩ := X.core_arithmetic_eq_lem_13686 g l j hj
  let n : ConvexMeasureCellNs8 M := ⟨artin_galois_eq_lem_1890 h (X.ζ (mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j)), o, matrix_linear_eq_lem_3368⟩
  have off : ∀ N ∈ {N | MatrixLinearNs2552 g l N}, n.WittSubspacePointsNs4 (artin_galois_eq_lem_1890 h (X.ζ N)) := fun N hN => polynomial_rings_prop_lem_2038 N (.inr hN)
  refine ⟨M, Φ, h, n, off, fun {N x} hN hN' hx => ⟨(hx.box (.zeta (.inl ⟨hN, hN'⟩))) M Φ h n off, ?_⟩⟩
  rw [X.witt_subspace_eq_lem_1744 (.inl hN) (.inl (submodule_eq_lem_286 _ _)) (MatrixLinearLatticeNs.disjoint_zmod_eq_lem hN' j)]
  simp only [artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_lem_1150]
  exact (n.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1594 (hx M Φ h n off) (off N (.inl ⟨hN, hN'⟩))).symm
section CombinatoricsGraphNs470
variable {g : MatrixLinearNs806 p m} {l j : ℕ} (hj : j ≤ m + 1) {N : CoreArithmeticNs3798 p m} (hN : N.FG) (hN' : N ≤ hyp g l)
  (hx : X.Over {N | MatrixLinearNs2552 g l N} x) (hy : X.Over {N | MatrixLinearNs2552 g l N} y)
include hj hN hN' hx hy
theorem matrix_linear_prop_lem_444 (h : MatrixLinearExpansionNs (x ⊞₂ X.ζ (N ⊔ mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j)) (y ⊞₂ X.ζ (N ⊔ mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j)) c) :
    MatrixLinearExpansionNs (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, matrixLinearDef_900, n, -, add⟩ := abs_exists_lem_142 X g l hj
  rw [← convex_measure_iff_lem_46 matrixLinearDef_900, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (convex_measure_iff_lem_46 matrixLinearDef_900).1 (h.witt_subspace_prop_lem_2 n.matrix_linear_eq_lem_3368 (add hN hN' hx).1 (add hN hN' hy).1)
theorem matrix_linear_prop_of_abs_lem_12 (hφ : X.MatrixLinearNs2312 {N | MatrixLinearNs2552 g l N} φ)
    (h : HasHasseSchmidtDerivationKernel φ (x ⊞₂ X.ζ (N ⊔ mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j)) (y ⊞₂ X.ζ (N ⊔ mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j)) c) :
    HasHasseSchmidtDerivationKernel φ (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, matrixLinearDef_900, n, off, add⟩ := abs_exists_lem_142 X g l hj
  rw [← convex_measure_iff_lem_90 matrixLinearDef_900, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (convex_measure_iff_lem_90 matrixLinearDef_900).1
    (h.witt_subspace_prop_lem_2 n.matrix_linear_eq_lem_3368 (add hN hN' hx).1 (add hN hN' hy).1 (ConvexMeasureCellNs8.convex_measure_iff_lem_92.1 (hφ M Φ matrixLinearDef_900 n off)).2)
end CombinatoricsGraphNs470
theorem matrix_linear_prop_of_abs_lem (g : MatrixLinearNs806 p m) (s : Finset ℕ) {j : ℕ → ℕ} (hj : ∀ l ∈ s, j l ≤ m + 1)
    (hx : ∀ l ∈ s, X.Over {N | MatrixLinearNs2552 g l N} x) (hy : ∀ l ∈ s, X.Over {N | MatrixLinearNs2552 g l N} y)
    (h : MatrixLinearExpansionNs (x ⊞₂ X.ζ (⨆ l ∈ s, mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) (j l))) (y ⊞₂ X.ζ (⨆ l ∈ s, mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) (j l))) c) :
    MatrixLinearExpansionNs x y c := by
  induction s using Finset.induction_on with
  | empty => simpa [X.witt_subspace_eq_of_mvpoly_poly_lem_350.bot] using h
  | insert l s hl ih =>
    have mem := Finset.mem_insert_self l s
    rw [Finset.iSup_insert, sup_comm] at h
    refine ih (fun a ha => hj a (Finset.mem_insert_of_mem ha)) (fun a ha => hx a (Finset.mem_insert_of_mem ha))
      (fun a ha => hy a (Finset.mem_insert_of_mem ha)) (matrix_linear_prop_lem_444 (hj l mem) ?_ ?_ (hx l mem) (hy l mem) h)
    · exact Submodule.fg_biSup _ _ fun a _ => submodule_eq_lem_286 _ _
    · exact iSup₂_le fun a ha => (MatrixLinearLatticeNs.submodule_disjoint_le_lem_2 _ _).trans (MatrixLinearLatticeNs.submodule_ne_lem g fun e => hl (e ▸ ha))

variable (X) in
def MatrixLinearNs1816 (k : ℕ →₀ ℤ) (B : CoreArithmeticNs3798 p m) : Prop := ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p fun _ (_ : Unit) => X.ζ B
namespace MatrixLinearNs1816
variable {k k' : ℕ →₀ ℤ} {B B' : CoreArithmeticNs3798 p m}
theorem matrix_linear_eq_lem_820 (h : MatrixLinearNs1468 B) (e : WittSubspaceNs908 k B) : X.MatrixLinearNs1816 k B := ConvexMeasureCellNs4.convex_measure_le_lem_2492 fun _ _ => X.sum_mem_lem_1840 h e
theorem add (h : X.MatrixLinearNs1816 k B) (h' : X.MatrixLinearNs1816 k' B) : X.MatrixLinearNs1816 (k + k') B := matrix_linear_eq_lem_4122 h h'
theorem matrix_linear_prop_of_matrix_det_lem_2 (e : ℕ) (h : X.MatrixLinearNs1816 ((p ^ e : ℤ) • k) B) : X.MatrixLinearNs1816 k B := matrix_linear_eq_lem_1492 e h
theorem map {g : MatrixLinearNs806 p m} (hg : MatrixLinearNs614 g k k') (hB : MatrixLinearNs1468 B) (h : X.MatrixLinearNs1816 k B) : X.MatrixLinearNs1816 k' (matrix_linear_eq_lem_120 g B) := by
  have IsSumEqZeroPred6 := X.matrix_linear_eq_lem_860 (g := g) h
  simp only [X.sum_mem_lem_1464 hg, X.matrix_linear_eq_lem_3236 g hB] at IsSumEqZeroPred6
  exact IsSumEqZeroPred6
theorem abs_eq_lem_14 (hB : MatrixLinearNs1468 B) (hB' : MatrixLinearNs1468 B') (d : Disjoint B B') (h : X.MatrixLinearNs1816 k B) (h' : X.MatrixLinearNs1816 k B') :
    X.MatrixLinearNs1816 k (B ⊔ B') := by
  rw [MatrixLinearNs1816, X.witt_subspace_eq_lem_1744 hB hB' d]
  exact ConvexMeasureCellNs4.box h h'
private theorem swap {A : CoreArithmeticNs3798 p m} (n : ConvexMeasureCellNs8 Ω) (hn : n.up = X.ζ A) (hA : MatrixLinearNs1468 A) (hB : MatrixLinearNs1468 B) (hB' : MatrixLinearNs1468 B')
    (sup : B' ⊔ A = B ⊔ A) (inf : B' ⊓ A = B ⊓ A) (polynomial_rings_prop_lem_2038 : n.WittSubspacePointsNs4 (X.ζ B')) (up : (X.core_arithmetic_le_lem_114 k).WittSubspacePointsNs4 n.up)
    (polynomialRingsDef_124 : n.WittSubspacePointsNs4 (X.core_arithmetic_le_lem_114 k).up ∧ n.WittSubspacePointsNs4 (X.core_arithmetic_le_lem_114 k).deriv_norm_integral_le_lem_2) (h : X.MatrixLinearNs1816 k B) : X.MatrixLinearNs1816 k B' := by
  obtain ⟨c, hc⟩ := ConvexMeasureCellNs4.box h (ConvexMeasureCellNs4.convex_measure_le_lem_2492 fun _ _ => up)
  have artin_galois_le_lem_818 : X.ζ B ⊞₂ n.up = X.ζ B' ⊞₂ n.up := by rw [hn, X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod _ _ hB hA, X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod _ _ hB' hA, sup, inf]
  exact ⟨c, hc.mono fun D hD i => ConvexMeasureCellNs8.WittSubspaceNs26.witt_subspace_prop_lem_2 polynomial_rings_prop_lem_2038 polynomialRingsDef_124.1 polynomialRingsDef_124.2 (artin_galois_le_lem_818 ▸ hD i)⟩
private theorem matrix_linear_prop_lem_548 {a : ℕ} (hB : B.FG) (off : B ≤ hyp 1 a) (line : B' ≤ coreArithmeticDef_62 (convexMeasureDef_40 a)) (h : X.MatrixLinearNs1816 k (B ⊔ B')) :
    X.MatrixLinearNs1816 (k.erase a) B := by
  obtain ⟨j, hj, rfl⟩ := MatrixLinearLatticeNs.matrix_linear_exists_lem_1360 line
  have erase : k.erase a = k + Finsupp.single a (-k a) := by
    rw [Finsupp.single_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  obtain ⟨c, hc⟩ := h.add (matrix_linear_eq_lem_820 (.inl (hB.sup (submodule_eq_lem_286 _ _))) (MatrixLinearLatticeNs.supp_eq_lem_22 off line (-k a)))
  rw [← erase] at hc
  have abs_eq_zero_fld := matrix_linear_prop_lem_1550 (X := X) (𝒩 := {N | MatrixLinearNs2552 1 a N}) (k := k.erase a) fun l hl =>
    MatrixLinearLatticeNs.submodule_eq_lem_204 fun e => hl (e ▸ Finsupp.erase_same)
  refine ⟨c, hc.mono fun D hD i f hf convex_measure_exists_lem_240 => ?_⟩
  have h_submodule_eq_zero_hyp := matrix_linear_prop_of_abs_lem_12 (g := 1) hj hB off .mvpoly_poly_eq_lem_20 .mvpoly_poly_eq_lem_20 (.polynomial_rings_eq_lem_74 abs_eq_zero_fld.1 abs_eq_zero_fld.2 f)
    (by rw [convex_measure_eq_lem_2438]; exact hD i f hf convex_measure_exists_lem_240)
  simpa only [convex_measure_eq_lem_2438] using h_submodule_eq_zero_hyp
theorem proj (hB : B.FG) (a : ℕ) (h : X.MatrixLinearNs1816 k B) : X.MatrixLinearNs1816 (k.erase a) (B.map (matrix_linear_iff_of_submodule_lem_24 a)) := by
  have line : (coreArithmeticDef_62 (convexMeasureDef_40 a) : CoreArithmeticNs3798 p m).FG := Submodule.fg_span_singleton _
  have fg : ((B ⊔ coreArithmeticDef_62 (convexMeasureDef_40 a)) ⊓ hyp 1 a).FG := matrix_linear_eq_lem_13260 (hB.sup line) inf_le_left
  have adm : MatrixLinearNs1468 ((B ⊔ coreArithmeticDef_62 (convexMeasureDef_40 a)) ⊓ hyp 1 a ⊔ B ⊓ coreArithmeticDef_62 (convexMeasureDef_40 a)) := .inl (fg.sup (matrix_linear_eq_lem_13260 hB inf_le_left))
  rw [MatrixLinearLatticeNs.matrix_linear_eq_lem_11944]
  refine matrix_linear_prop_lem_548 fg inf_le_right (B' := B ⊓ coreArithmeticDef_62 (convexMeasureDef_40 a)) inf_le_right ?_
  exact swap (X.matrixLinearDef_216 a) (X.matrix_linear_eq_lem_11110 a) (.inl line) (.inl hB) adm (MatrixLinearLatticeNs.matrix_linear_le_lem_2066 (MatrixLinearLatticeNs.matrix_linear_eq_lem_11624 a) B)
    (MatrixLinearLatticeNs.ideal_prime_zmod_exists_lem (MatrixLinearLatticeNs.matrix_linear_eq_lem_11624 a) B) (X.sum_mem_lem_1840 adm (MatrixLinearLatticeNs.supp_eq_lem_22 inf_le_right inf_le_right 1))
    (X.abs_ne_zero_lem_298 k _).1 (X.abs_ne_zero_lem_298 _ k) h
theorem convex_measure_prop_lem_8 (hB : B.FG) (a : ℕ) (h : X.MatrixLinearNs1816 k B) : X.MatrixLinearNs1816 (k.erase a) (B ⊓ hyp 1 a) := by
  have fg : (B ⊓ hyp 1 a).FG := matrix_linear_eq_lem_13260 hB inf_le_left
  have adm : MatrixLinearNs1468 (B ⊓ hyp 1 a ⊔ (B ⊔ hyp 1 a) ⊓ coreArithmeticDef_62 (convexMeasureDef_40 a)) :=
    .inl (fg.sup (matrix_linear_eq_lem_13260 (Submodule.fg_span_singleton _) inf_le_right))
  refine matrix_linear_prop_lem_548 fg inf_le_right (B' := (B ⊔ hyp 1 a) ⊓ coreArithmeticDef_62 (convexMeasureDef_40 a)) inf_le_right ?_
  refine swap (X.matrixLinearDef_216 a).mvpoly_poly_eq_lem_14 (X.matrix_linear_mem_lem_578 a) (.inr (submodule_eq_lem_464 1 a)) (.inl hB) adm ?_ ?_
    (X.sum_mem_lem_1840 adm (MatrixLinearLatticeNs.supp_eq_lem_22 inf_le_right inf_le_right 1)).symm (X.abs_ne_zero_lem_298 k _).2
    ⟨(X.abs_ne_zero_lem_298 _ k).1.symm, (X.abs_ne_zero_lem_298 _ k).2.symm⟩ h
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact MatrixLinearLatticeNs.matrix_linear_le_lem_2066 (MatrixLinearLatticeNs.matrix_linear_eq_lem_11624 a).symm B
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact MatrixLinearLatticeNs.ideal_prime_zmod_exists_lem (MatrixLinearLatticeNs.matrix_linear_eq_lem_11624 a).symm B
theorem lin_indep_exists_lem (h : X.MatrixLinearNs1816 k B) (ι : Type) : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p fun _ (_ : ι) => X.ζ B := h.comp fun _ _ => ()
end MatrixLinearNs1816
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
