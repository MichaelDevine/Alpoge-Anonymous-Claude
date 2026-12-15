module

public import Proofs.MatrixLinear.ConvexMeasureNs1770ProofMatrixLinearNs2108
public import Proofs.MatrixLinear.MatrixLinearConstructionConstructionMatrixLinearNs59
public import Proofs.ConvexMeasure.MatrixLinearConstructionConvexMeasureIff

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearConstructionNs
open ConvexMeasureNs826 CoreArithmeticNs170

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem polynomial_rings_eq_lem_4196 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (x x' : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W) : IsMvpolyPolySumEqZeroPred ξ (x - x') = IsMvpolyPolySumEqZeroPred ξ x - IsMvpolyPolySumEqZeroPred ξ x' := by
  simp only [IsMvpolyPolySumEqZeroPred, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem polynomial_rings_eq_lem_4598 {x x' : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W} (h : ∀ ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p), IsMvpolyPolySumEqZeroPred ξ x = IsMvpolyPolySumEqZeroPred ξ x') : x = x' :=
  sub_eq_zero.1 (matrix_linear_eq_zero_lem_956 fun ξ => by rw [polynomial_rings_eq_lem_4196, h, sub_self])

theorem polynomial_rings_eq_lem_7118 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (x : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W) :
    IsMvpolyPolySumEqZeroPred ξ (fun I => f.1 (x I)) = f.1 (IsMvpolyPolySumEqZeroPred ξ x) := by
  simp only [IsMvpolyPolySumEqZeroPred, map_sum, map_smul]

theorem polynomial_rings_mem_lem_354 {S : M.Sub Unit} {x : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) : (fun _ : Unit => IsMvpolyPolySumEqZeroPred ξ x) ∈ S.1 := by
  have sum := S.1.sum_mem (t := Finset.univ) fun I _ =>
    S.1.smul_mem (WittSubspaceNs1048.ev (CoreArithmeticNs2718 p) (convexMeasureDef_112 j) ξ (MvPolynomial.monomial I.1 1)) (h I)
  exact Set.mem_of_eq_of_mem (funext fun _ => by simp only [IsMvpolyPolySumEqZeroPred, Finset.sum_apply, Pi.smul_apply]) sum

theorem polynomial_rings_mem_lem_502 {ι : Type} (G : MatrixLinearNs1280 M ι) {H : Set ι} {x : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W}
    (h : ∀ ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p), (fun _ : Unit => IsMvpolyPolySumEqZeroPred ξ x) ∈ (G.core_arithmetic_prop_lem_12 H).1) (I : MatrixLinearNs2108 p j s) :
    (fun _ : Unit => x I) ∈ (G.core_arithmetic_prop_lem_12 H).1 :=
  (convex_measure_iff_lem_6 G).2 (congrFun (polynomial_rings_eq_lem_4598 fun ξ => (polynomial_rings_eq_lem_7118 ξ (G.card_abs_prod_le_lem H) x).trans ((convex_measure_iff_lem_6 G).1 (h ξ))) I)
end Values

section Degree
variable (w : CoreArithmeticNs106 M j c) {s : B → ℕ}

theorem abs_eq_lem_256 (d : B → ℕ) (x : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W) (I : MatrixLinearNs2108 p j s) : matrixSumMatrixDef_36 (w.matrix_linear_le_lem_12 s d) x I =
    (w.G.card_abs_prod_le_lem {h | ∀ β, h β * p ^ j β + s β = d β + WittSubspaceNs1048.absDef_436 p I.1 β}).1 (x I) := by
  classical
  rw [matrix_sum_iff_lem_4, Finset.sum_eq_single I (fun I' _ hI => ?_) fun h => absurd (Finset.mem_univ I) h]
  · rw [CoreArithmeticNs106.matrix_linear_le_lem_12, Matrix.diagonal_apply_eq]
  · rw [CoreArithmeticNs106.matrix_linear_le_lem_12, Matrix.diagonal_apply_ne _ hI.symm]
    rfl

def absDef_156 (I : MatrixLinearNs2108 p j s) (h : B → ℕ) : B → ℕ := fun β => h β * p ^ j β + s β - WittSubspaceNs1048.absDef_436 p I.1 β

theorem abs_eq_lem_1378 (d : B → ℕ) (x : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W) (I : MatrixLinearNs2108 p j s) :
    matrixSumMatrixDef_36 (w.matrix_linear_le_lem_12 s d) x I = (w.G.card_abs_prod_le_lem {h | absDef_156 I h = d}).1 (x I) := by
  have statement_type_bridge : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + WittSubspaceNs1048.absDef_436 p I.1 β} = {h | absDef_156 I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, absDef_156, funext_iff]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [abs_eq_lem_256, statement_type_bridge]

omit [Fintype B] [Fact p.Prime] in
theorem polynomial_rings_le_lem_550 (I : MatrixLinearNs2108 p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ absDef_156 I h β ∧ absDef_156 I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  simp only [absDef_156]
  omega

variable {A : M.Sub (MatrixLinearNs2108 p j s)} {r : ℝ} (Z : MatrixLinearNs598 A r)

theorem polynomial_rings_eq_lem_3312 (hA : ∀ d, A.matrixMatrixDef_174 (w.matrix_linear_le_lem_12 s d) ≤ A) :
    ∃ G : MatrixLinearNs1280 Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = matrixSumMatrixDef_36 (w.matrix_linear_le_lem_12 s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op (w.matrix_linear_le_lem_12 s d) (hA d)
  let D : Finset (B → ℕ) := Finset.image₂ absDef_156 (Finset.univ : Finset (MatrixLinearNs2108 p j s)) w.G.π.support
  have off : ∀ d, g d ≠ 0 → d ∈ D := fun d => Not.imp_symm fun hd => Z.card_le_lem_842 fun y => funext fun I => by
    have zero : w.G.card_abs_prod_le_lem {h | absDef_156 I h = d} = 0 := convex_measure_eq_zero_of_supp_lem_12 w.G fun h hh (e : absDef_156 I h = d) =>
      hd (e ▸ Finset.mem_image₂_of_mem (Finset.mem_univ I) hh)
    rw [hg, abs_eq_lem_1378, zero]
    exact (congrFun Z.rep.map_zero I).symm
  have mul : ∀ d d' y I, Z.rep ((g d * g d').1 y) I =
      (w.G.card_abs_prod_le_lem ({h | absDef_156 I h = d} ∩ {h | absDef_156 I h = d'})).1 (Z.rep y I) := fun d d' y I => by
    rw [← convex_measure_iff_lem_260, ← abs_eq_lem_1378, ← abs_eq_lem_1378, ← hg, ← hg]
    rfl
  refine ⟨⟨Finsupp.onFinset D g off, fun d => Z.card_le_lem_842 fun y => funext fun I => ?_,
    fun d d' hd => Z.card_le_lem_842 fun y => funext fun I => ?_, Z.card_le_lem_842 fun y => funext fun I => ?_⟩, hg⟩
  · rw [Finsupp.onFinset_apply, mul, Set.inter_self, hg, abs_eq_lem_1378]
  · have empty : {h | absDef_156 I h = d} ∩ {h | absDef_156 I h = d'} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h hh => hd (hh.1.symm.trans hh.2)
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul, empty, matrix_linear_eq_zero_lem_1066]
    exact (congrFun Z.rep.map_zero I).symm
  · have total := abs_sum_mem_of_supp_lem w.G (absDef_156 I) (D := D) fun h hh => Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
    rw [Finsupp.onFinset_sum _ fun _ => rfl, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum,
      Finset.sum_apply]
    simp only [hg, abs_eq_lem_1378]
    rw [← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, total]
    rfl
end Degree

variable {w : CoreArithmeticNs106 M j c} {s : B → ℕ} (C : ArtinGaloisNs4 w s) {r : ℝ} (Z : MatrixLinearNs598 C.𝕄 r)

structure ConvexMeasureNs84 (a : ConvexMeasureStruct138 Z.N j) : Prop where
  convexMeasureDef_422 : ∀ d y, Z.rep ((a.G.π d).1 y) = matrixSumMatrixDef_36 (w.matrix_linear_le_lem_12 _ d) (Z.rep y)
  val : ∀ (ξ ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) y,
    IsMvpolyPolySumEqZeroPred ξ (Z.rep ((coreArithmeticDef_584 a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (IsMvpolyPolySumEqZeroPred (ξ + ε) (Z.rep y))

theorem abelian_heights_exists_of_prime_spectrum_lem_2 : ∃ T : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ Z.N.toCoreArithmeticNs170.matrixLinearDef_1282,
    (∀ J y, Z.rep ((T J).1 y) = matrixSumMatrixDef_36 (C.τ J) (Z.rep y)) ∧ ∀ (ξ ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) y,
      IsMvpolyPolySumEqZeroPred ξ (Z.rep ((coreArithmeticDef_584 T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (IsMvpolyPolySumEqZeroPred (ξ + ε) (Z.rep y)) := by
  choose g hg using fun J => Z.op (C.τ J) (C.artin_galois_exists_of_submodule_lem J)
  have off : ∀ J, g J ≠ 0 → J ∈ C.τ.support := fun J => Not.imp_symm fun matrix_eq_zero_lem_168 => Z.card_le_lem_842 fun y => by
    rw [hg, Finsupp.notMem_support_iff.1 matrix_eq_zero_lem_168]
    exact funext fun I => by simp [matrix_sum_iff_lem_4]
  refine ⟨Finsupp.onFinset _ g off, hg, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y), coreArithmeticDef_584, WittSubspaceNs1048.val, Finsupp.onFinset_sum _ fun _ => smul_zero _,
    AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finsupp.sum]
  refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
  rw [← hg, ← map_smul]
  rfl

theorem polynomial_rings_eq_lem_1816 : ∃ a : ConvexMeasureStruct138 Z.N j, ConvexMeasureNs84 C Z a := by
  obtain ⟨G, hG⟩ := polynomial_rings_eq_lem_3312 w Z C.IsMatrixLinearIffPred80
  obtain ⟨T, hT, val⟩ := abelian_heights_exists_of_prime_spectrum_lem_2 C Z
  refine ⟨⟨G, T, ⟨Z.card_le_lem_842 fun y => (hT 0 y).trans (C.zero _ (Z.rep_mem y)), fun ε ε' => ?_⟩, fun J d => ?_⟩,
    hG, val⟩
  · refine Z.card_le_lem_842 fun y => polynomial_rings_eq_lem_4598 fun ξ => (val ξ _ y).trans (Eq.symm ?_)
    have cocycle : (w.U ξ)⁻¹ * w.U (ξ + ε) * ((w.U (ξ + ε))⁻¹ * w.U (ξ + ε + ε')) =
        (w.U ξ)⁻¹ * w.U (ξ + ε + ε') := by group
    refine (val ξ ε ((coreArithmeticDef_584 T ε').1 y)).trans ?_
    rw [val, ← add_assoc, ← cocycle]
    rfl
  · refine Z.card_le_lem_842 fun y => ((hT J _).trans ?_).trans (hG _ _).symm
    rw [hG, hT]
    exact C.hom _ (Z.rep_mem y) J d

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearConstructionNs
