module

public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62Part2
import Proofs.MatrixLinear.MatrixLinearLatticeNsLatticeMatrixLinearLePart2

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
theorem Over.zeta {N : CoreArithmeticNs3798 p m} (h : N ∈ 𝒩) : X.Over 𝒩 (X.ζ N) := fun _ _ _ _ hN => hN N h
theorem Over.box (h : X.Over 𝒩 x) (h' : X.Over 𝒩 y) : X.Over 𝒩 (x ⊞₂ y) := fun M Φ hΦ n hN => by
  rw [artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_lem_1150]; exact n.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (h M Φ hΦ n hN) (h' M Φ hΦ n hN)
theorem Over.mvpoly_poly_eq_lem_20 : X.Over 𝒩 0 := fun _ Φ hΦ n _ => by
  rw [artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_zero_lem_734, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 n.up]; exact n.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 n.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640 0
theorem Over.tensor_liouville_prop_lem_2 {u : (TensorLiouvilleTellNs Ω)ˣ} (hu : X.MatrixLinearNs2312 𝒩 u.1) (h : X.Over 𝒩 x) : X.Over 𝒩 (convexMeasureDef_274 u • x) :=
  fun M Φ hΦ n hN => by rw [convex_measure_eq_lem_1438]; exact (hu M Φ hΦ n hN).polynomial_rings_prop_lem_2038 (h M Φ hΦ n hN)
theorem MatrixLinearNs2312.mvpoly_poly_eq_lem : X.MatrixLinearNs2312 𝒩 1 := fun _ _ _ _ _ _ => by rw [map_one]; exact .one_right _
theorem MatrixLinearNs2312.mul (h : X.MatrixLinearNs2312 𝒩 φ) (h' : X.MatrixLinearNs2312 𝒩 ψ) : X.MatrixLinearNs2312 𝒩 (φ * ψ) :=
  fun M Φ hΦ n hN => by rw [map_mul]; exact (h M Φ hΦ n hN).mul (h' M Φ hΦ n hN)
theorem MatrixLinearNs2312.core_arithmetic_eq_lem_90 {u : (TensorLiouvilleTellNs Ω)ˣ} (h : X.MatrixLinearNs2312 𝒩 u.1) : X.MatrixLinearNs2312 𝒩 u⁻¹.1 :=
  fun M Φ hΦ n hN => ConvexMeasureCellNs8.ConvexMeasureCellNs6.core_arithmetic_eq_lem_90 (u := Units.map (convexMeasureDef_478 Φ).toMonoidHom u) (h M Φ hΦ n hN)
theorem MatrixLinearNs2312.polynomial_rings_eq_lem_74 {N : ConvexMeasureCellNs8 Ω} (h : X.Over 𝒩 N.up) (h' : X.Over 𝒩 N.deriv_norm_integral_le_lem_2) (f : ℝ → AlgClosureLoc6 p) :
    X.MatrixLinearNs2312 𝒩 (N.polynomial_rings_eq_lem_74 f) := fun M Φ hΦ n hN => by
  rw [N.convex_measure_eq_lem_1686 hΦ]; exact ConvexMeasureCellNs8.convex_measure_eq_lem_7444 (m := N.map hΦ) (h M Φ hΦ n hN) (h' M Φ hΦ n hN) f
private theorem matrix_linear_eq_lem_4664 (k k' : ℕ →₀ ℤ) : (X.core_arithmetic_le_lem_114 (k + k')).up = (X.core_arithmetic_le_lem_114 k).up ⊞₂ (X.core_arithmetic_le_lem_114 k').up := by
  have e : matrix_linear_prop_of_mvpoly_poly_lem_16 (k + k') = matrix_linear_prop_of_mvpoly_poly_lem_16 k + matrix_linear_prop_of_mvpoly_poly_lem_16 k' :=
    funext fun _ => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Finsupp.sum_add_index', add_mul]
  unfold MatrixLinearNs850.core_arithmetic_le_lem_114 IsAbsLePred24
  dsimp only
  rw [← ConvexMeasureNs992.convex_measure_eq_lem_2026, ← MemLp.toLp_add]
  exact congrArg _ (MemLp.toLp_congr _ _ (.of_forall (congrFun e)))
private theorem matrix_linear_eq_zero_lem_1224 : (X.core_arithmetic_le_lem_114 0).up = 0 := by
  have e : matrix_linear_prop_of_mvpoly_poly_lem_16 (0 : ℕ →₀ ℤ) = 0 := funext fun _ => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
  unfold MatrixLinearNs850.core_arithmetic_le_lem_114 IsAbsLePred24
  dsimp only
  rw [MemLp.toLp_congr (X.matrix_linear_eq_lem_7132 0).mem MemLp.zero (.of_forall (congrFun e)), MemLp.toLp_zero,
    ConvexMeasureNs992.convex_measure_eq_zero_lem_44]
private def matrixLinearDef_840 (X : MatrixLinearNs850 m Ω κ) (𝒩 : Set (CoreArithmeticNs3798 p m)) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | X.Over 𝒩 (X.core_arithmetic_le_lem_114 k).up ∧ X.Over 𝒩 (X.core_arithmetic_le_lem_114 (-k)).up}
  zero_mem' := by rw [Set.mem_ofPred_eq, neg_zero, matrix_linear_eq_zero_lem_1224]; exact ⟨.mvpoly_poly_eq_lem_20, .mvpoly_poly_eq_lem_20⟩
  add_mem' h h' := by
    rw [Set.mem_ofPred_eq, neg_add, matrix_linear_eq_lem_4664, matrix_linear_eq_lem_4664]; exact ⟨h.1.box h'.1, h.2.box h'.2⟩
  neg_mem' h := by rw [Set.mem_ofPred_eq, neg_neg]; exact h.symm
theorem matrix_linear_prop_lem_1550 {k : ℕ →₀ ℤ} (h : ∀ l, k l ≠ 0 → coreArithmeticDef_62 (convexMeasureDef_40 l) ∈ 𝒩 ∧ hyp 1 l ∈ 𝒩) :
    X.Over 𝒩 (X.core_arithmetic_le_lem_114 k).up ∧ X.Over 𝒩 (X.core_arithmetic_le_lem_114 k).deriv_norm_integral_le_lem_2 := by
  have hk : k ∈ matrixLinearDef_840 X 𝒩 := by
    rw [← Finsupp.sum_single k]
    refine (matrixLinearDef_840 X 𝒩).sum_mem fun l hl => ?_
    rw [← Finsupp.smul_single_one]
    obtain ⟨h1, h2⟩ := h l (Finsupp.mem_support_iff.1 hl)
    refine zsmul_mem (?_ : _ ∧ _) _
    rw [X.matrix_linear_eq_lem_6400]
    show X.Over 𝒩 (X.matrixLinearDef_216 l).up ∧ X.Over 𝒩 (X.matrixLinearDef_216 l).deriv_norm_integral_le_lem_2
    rw [X.matrix_linear_eq_lem_11110, X.matrix_linear_mem_lem_578]; exact ⟨.zeta h1, .zeta h2⟩
  exact ⟨hk.1, by simpa [X.matrix_linear_eq_lem_6400, ConvexMeasureCellNs8.mvpoly_poly_eq_lem_14] using hk.2⟩

private theorem abs_exists_lem_142 (X : MatrixLinearNs850 m Ω κ) (g : MatrixLinearNs806 p m) (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ (M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (Φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (n : ConvexMeasureCellNs8 M),
      (∀ N ∈ {N | MatrixLinearNs2552 g l N}, n.WittSubspacePointsNs4 (artin_galois_eq_lem_1890 h (X.ζ N))) ∧
      ∀ {N : CoreArithmeticNs3798 p m} {x : Ω.F}, N.FG → N ≤ hyp g l → X.Over {N | MatrixLinearNs2552 g l N} x →
        n.WittSubspacePointsNs4 (artin_galois_eq_lem_1890 h (x ⊞₂ X.ζ N)) ∧
        artin_galois_eq_lem_1890 h (x ⊞₂ X.ζ (N ⊔ mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j)) = artin_galois_eq_lem_1890 h (x ⊞₂ X.ζ N) ⊞₂ n.up := by
  obtain ⟨M, Φ, hΦ, o, matrix_linear_eq_lem_3368, polynomial_rings_prop_lem_2038⟩ := X.core_arithmetic_eq_lem_13686 g l j hj
  let n : ConvexMeasureCellNs8 M := ⟨_, o, matrix_linear_eq_lem_3368⟩
  have off : ∀ N ∈ {N | MatrixLinearNs2552 g l N}, n.WittSubspacePointsNs4 (artin_galois_eq_lem_1890 hΦ (X.ζ N)) := fun N hN => polynomial_rings_prop_lem_2038 N (.inr hN)
  refine ⟨M, Φ, hΦ, n, off, fun {N x} hN hN' hx =>
    ⟨(hx.box (.zeta (.inl ⟨hN, hN'⟩))) M Φ hΦ n off, ?_⟩⟩
  rw [X.witt_subspace_eq_lem_1744 (.inl hN) (.inl (submodule_eq_lem_286 _ _)) (MatrixLinearLatticeNs.disjoint_zmod_eq_lem hN' j)]
  simp only [artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_lem_1150]
  exact (n.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1594 (hx M Φ hΦ n off) (off N (.inl ⟨hN, hN'⟩))).symm
section CombinatoricsGraphNs470
variable {g : MatrixLinearNs806 p m} {l j : ℕ} (hj : j ≤ m + 1) {N : CoreArithmeticNs3798 p m} (hN : N.FG) (hN' : N ≤ hyp g l)
  (hx : X.Over {N | MatrixLinearNs2552 g l N} x) (hy : X.Over {N | MatrixLinearNs2552 g l N} y)
include hj hN hN' hx hy
theorem matrix_linear_prop_lem_444
    (h : MatrixLinearExpansionNs (x ⊞₂ X.ζ (N ⊔ mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j)) (y ⊞₂ X.ζ (N ⊔ mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j)) c) :
    MatrixLinearExpansionNs (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, hΦ, n, -, e⟩ := abs_exists_lem_142 X g l hj
  rw [← convex_measure_iff_lem_46 hΦ, (e hN hN' hx).2, (e hN hN' hy).2] at h
  exact (convex_measure_iff_lem_46 hΦ).1 (h.witt_subspace_prop_lem_2 n.matrix_linear_eq_lem_3368 (e hN hN' hx).1 (e hN hN' hy).1)
theorem matrix_linear_prop_of_abs_lem_12 (hφ : X.MatrixLinearNs2312 {N | MatrixLinearNs2552 g l N} φ)
    (h : HasHasseSchmidtDerivationKernel φ (x ⊞₂ X.ζ (N ⊔ mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j))
      (y ⊞₂ X.ζ (N ⊔ mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j)) c) :
    HasHasseSchmidtDerivationKernel φ (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, hΦ, n, off, e⟩ := abs_exists_lem_142 X g l hj
  rw [← convex_measure_iff_lem_90 hΦ, (e hN hN' hx).2, (e hN hN' hy).2] at h
  exact (convex_measure_iff_lem_90 hΦ).1
    (h.witt_subspace_prop_lem_2 n.matrix_linear_eq_lem_3368 (e hN hN' hx).1 (e hN hN' hy).1 (ConvexMeasureCellNs8.convex_measure_iff_lem_92.1 (hφ M Φ hΦ n off)).2)
end CombinatoricsGraphNs470
theorem matrix_linear_prop_of_abs_lem (g : MatrixLinearNs806 p m) (s : Finset ℕ) {j : ℕ → ℕ} (hj : ∀ l ∈ s, j l ≤ m + 1)
    (hx : ∀ l ∈ s, X.Over {N | MatrixLinearNs2552 g l N} x) (hy : ∀ l ∈ s, X.Over {N | MatrixLinearNs2552 g l N} y)
    (h : MatrixLinearExpansionNs (x ⊞₂ X.ζ (⨆ l ∈ s, mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) (j l)))
      (y ⊞₂ X.ζ (⨆ l ∈ s, mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) (j l))) c) :
    MatrixLinearExpansionNs x y c := by
  induction s using Finset.induction_on with
  | empty => simpa [X.witt_subspace_eq_of_mvpoly_poly_lem_350.bot] using h
  | insert l s hl ih =>
    have hl' := Finset.mem_insert_self l s
    have sub {P : ℕ → Prop} (hP : ∀ a ∈ insert l s, P a) : ∀ a ∈ s, P a :=
      fun a ha => hP a (Finset.mem_insert_of_mem ha)
    rw [Finset.iSup_insert, sup_comm] at h
    refine ih (sub hj) (sub hx) (sub hy) (matrix_linear_prop_lem_444 (hj l hl') ?_ ?_ (hx l hl') (hy l hl') h)
    · exact Submodule.fg_biSup _ _ fun a _ => submodule_eq_lem_286 _ _
    · exact iSup₂_le fun a ha =>
        (MatrixLinearLatticeNs.submodule_disjoint_le_lem_2 _ _).trans (MatrixLinearLatticeNs.submodule_ne_lem g fun e => hl (e ▸ ha))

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
  rw [MatrixLinearNs1816, X.witt_subspace_eq_lem_1744 hB hB' d]; exact h.box h'
private theorem swap {A : CoreArithmeticNs3798 p m} (n : ConvexMeasureCellNs8 Ω) (hn : n.up = X.ζ A) (hA : MatrixLinearNs1468 A) (hB : MatrixLinearNs1468 B)
    (hB' : MatrixLinearNs1468 B') (sup : B' ⊔ A = B ⊔ A) (inf : B' ⊓ A = B ⊓ A) (polynomial_rings_prop_lem_2038 : n.WittSubspacePointsNs4 (X.ζ B'))
    (up : (X.core_arithmetic_le_lem_114 k).WittSubspacePointsNs4 n.up)
    (polynomialRingsDef_124 : n.WittSubspacePointsNs4 (X.core_arithmetic_le_lem_114 k).up ∧ n.WittSubspacePointsNs4 (X.core_arithmetic_le_lem_114 k).deriv_norm_integral_le_lem_2) (h : X.MatrixLinearNs1816 k B) : X.MatrixLinearNs1816 k B' := by
  obtain ⟨c, hc⟩ := h.box (ConvexMeasureCellNs4.convex_measure_le_lem_2492 fun _ _ => up)
  have e : X.ζ B ⊞₂ n.up = X.ζ B' ⊞₂ n.up := by
    rw [hn, X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod _ _ hB hA, X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod _ _ hB' hA, sup, inf]
  exact ⟨c, hc.mono fun D hD i => ConvexMeasureCellNs8.WittSubspaceNs26.witt_subspace_prop_lem_2 polynomial_rings_prop_lem_2038 polynomialRingsDef_124.1 polynomialRingsDef_124.2 (e ▸ hD i)⟩
private theorem matrix_linear_prop_lem_548 {a : ℕ} (hB : B.FG) (off : B ≤ hyp 1 a) (line : B' ≤ coreArithmeticDef_62 (convexMeasureDef_40 a))
    (h : X.MatrixLinearNs1816 k (B ⊔ B')) :
    X.MatrixLinearNs1816 (k.erase a) B := by
  obtain ⟨j, hj, rfl⟩ := MatrixLinearLatticeNs.matrix_linear_exists_lem_1360 line
  have e : k + Finsupp.single a (-k a) = k.erase a := by
    rw [Finsupp.single_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add, Finsupp.erase_add_single]
  obtain ⟨c, hc⟩ := e ▸ h.add (matrix_linear_eq_lem_820 (.inl (hB.sup (submodule_eq_lem_286 _ _)))
    (MatrixLinearLatticeNs.supp_eq_lem_22 off line (-k a)))
  have w := matrix_linear_prop_lem_1550 (X := X) (𝒩 := {N | MatrixLinearNs2552 1 a N}) (k := k.erase a) fun l hl =>
    MatrixLinearLatticeNs.submodule_eq_lem_204 fun e => hl (e ▸ Finsupp.erase_same)
  refine ⟨c, hc.mono fun D hD i f hf convex_measure_exists_lem_240 => ?_⟩
  simpa only [convex_measure_eq_lem_2438] using matrix_linear_prop_of_abs_lem_12 (g := 1) hj hB off .mvpoly_poly_eq_lem_20 .mvpoly_poly_eq_lem_20 (.polynomial_rings_eq_lem_74 w.1 w.2 f)
    (by rw [convex_measure_eq_lem_2438]; exact hD i f hf convex_measure_exists_lem_240)
theorem proj (hB : B.FG) (a : ℕ) (h : X.MatrixLinearNs1816 k B) : X.MatrixLinearNs1816 (k.erase a) (B.map (matrix_linear_iff_of_submodule_lem_24 a)) := by
  have line : (coreArithmeticDef_62 (convexMeasureDef_40 a) : CoreArithmeticNs3798 p m).FG := Submodule.fg_span_singleton _
  have fg : ((B ⊔ coreArithmeticDef_62 (convexMeasureDef_40 a)) ⊓ hyp 1 a).FG := matrix_linear_eq_lem_13260 (hB.sup line) inf_le_left
  have adm : MatrixLinearNs1468 ((B ⊔ coreArithmeticDef_62 (convexMeasureDef_40 a)) ⊓ hyp 1 a ⊔ B ⊓ coreArithmeticDef_62 (convexMeasureDef_40 a)) :=
    .inl (fg.sup (matrix_linear_eq_lem_13260 hB inf_le_left))
  have hc := MatrixLinearLatticeNs.matrix_linear_eq_lem_11624 (p := p) (m := m) a
  rw [MatrixLinearLatticeNs.matrix_linear_eq_lem_11944]
  refine matrix_linear_prop_lem_548 fg inf_le_right (B' := B ⊓ coreArithmeticDef_62 (convexMeasureDef_40 a)) inf_le_right ?_
  exact swap (X.matrixLinearDef_216 a) (X.matrix_linear_eq_lem_11110 a) (.inl line) (.inl hB) adm (MatrixLinearLatticeNs.matrix_linear_le_lem_2066 hc B)
    (MatrixLinearLatticeNs.ideal_prime_zmod_exists_lem hc B)
    (X.sum_mem_lem_1840 adm (MatrixLinearLatticeNs.supp_eq_lem_22 inf_le_right inf_le_right 1)) (X.abs_ne_zero_lem_298 k _).1
    (X.abs_ne_zero_lem_298 _ k) h
theorem convex_measure_prop_lem_8 (hB : B.FG) (a : ℕ) (h : X.MatrixLinearNs1816 k B) : X.MatrixLinearNs1816 (k.erase a) (B ⊓ hyp 1 a) := by
  have fg : (B ⊓ hyp 1 a).FG := matrix_linear_eq_lem_13260 hB inf_le_left
  have adm : MatrixLinearNs1468 (B ⊓ hyp 1 a ⊔ (B ⊔ hyp 1 a) ⊓ coreArithmeticDef_62 (convexMeasureDef_40 a)) :=
    .inl (fg.sup (matrix_linear_eq_lem_13260 (Submodule.fg_span_singleton _) inf_le_right))
  have hc := (MatrixLinearLatticeNs.matrix_linear_eq_lem_11624 (p := p) (m := m) a).symm
  refine matrix_linear_prop_lem_548 fg inf_le_right (B' := (B ⊔ hyp 1 a) ⊓ coreArithmeticDef_62 (convexMeasureDef_40 a)) inf_le_right ?_
  refine swap (X.matrixLinearDef_216 a).mvpoly_poly_eq_lem_14 (X.matrix_linear_mem_lem_578 a) (.inr (submodule_eq_lem_464 1 a)) (.inl hB) adm ?_ ?_
    (X.sum_mem_lem_1840 adm (MatrixLinearLatticeNs.supp_eq_lem_22 inf_le_right inf_le_right 1)).symm
    (X.abs_ne_zero_lem_298 k _).2
    ⟨(X.abs_ne_zero_lem_298 _ k).1.symm, (X.abs_ne_zero_lem_298 _ k).2.symm⟩ h
  all_goals rw [sup_comm (B ⊓ hyp 1 a)]
  exacts [MatrixLinearLatticeNs.matrix_linear_le_lem_2066 hc B, MatrixLinearLatticeNs.ideal_prime_zmod_exists_lem hc B]
theorem lin_indep_exists_lem (h : X.MatrixLinearNs1816 k B) (ι : Type) : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p fun _ (_ : ι) => X.ζ B :=
  h.comp fun _ _ => ()
end MatrixLinearNs1816
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
