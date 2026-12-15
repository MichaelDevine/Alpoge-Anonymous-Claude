module

public import Proofs.MatrixLinear.ConvexMeasureNs1770ProofMatrixLinearNs2108Part2
public import Proofs.MatrixLinear.MatrixLinearConstructionConstructionMatrixLinearNs59Part2
public import Proofs.ConvexMeasure.MatrixLinearConstructionConvexMeasureIffPart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearConstructionNs
open ConvexMeasureNs826 CoreArithmeticNs170

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem polynomial_rings_eq_lem_4598 {x x' : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W}
    (h : ∀ ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p), IsMvpolyPolySumEqZeroPred ξ x = IsMvpolyPolySumEqZeroPred ξ x') : x = x' :=
  sub_eq_zero.1 <| matrix_linear_eq_zero_lem_956 fun ξ => by simpa [IsMvpolyPolySumEqZeroPred, smul_sub, sub_eq_zero] using h ξ

theorem polynomial_rings_eq_lem_7118 (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) (f : M.toCoreArithmeticNs170.matrixLinearDef_1282)
    (x : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W) :
    IsMvpolyPolySumEqZeroPred ξ (fun I => f.1 (x I)) = f.1 (IsMvpolyPolySumEqZeroPred ξ x) := by
  simp [IsMvpolyPolySumEqZeroPred, map_sum]

theorem polynomial_rings_mem_lem_354 {S : M.Sub Unit} {x : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) : (fun _ : Unit => IsMvpolyPolySumEqZeroPred ξ x) ∈ S.1 := by
  convert S.1.sum_mem fun I (_ : I ∈ Finset.univ) =>
    S.1.smul_mem (WittSubspaceNs1048.ev (CoreArithmeticNs2718 p) (convexMeasureDef_112 j) ξ (MvPolynomial.monomial I.1 1)) (h I) using 1
  funext
  simp [IsMvpolyPolySumEqZeroPred]

theorem polynomial_rings_mem_lem_502 {ι : Type} (G : MatrixLinearNs1280 M ι) {H : Set ι} {x : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W}
    (h : ∀ ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p), (fun _ : Unit => IsMvpolyPolySumEqZeroPred ξ x) ∈ (G.core_arithmetic_prop_lem_12 H).1)
    (I : MatrixLinearNs2108 p j s) :
    (fun _ : Unit => x I) ∈ (G.core_arithmetic_prop_lem_12 H).1 := by
  rw [convex_measure_iff_lem_6 G]
  exact congrFun (polynomial_rings_eq_lem_4598 (x := fun I => (G.card_abs_prod_le_lem H).1 (x I)) fun ξ => by
    rw [polynomial_rings_eq_lem_7118, (convex_measure_iff_lem_6 G).1 (h ξ)]) I
end Values

section Degree
variable (w : CoreArithmeticNs106 M j c) {s : B → ℕ}

def absDef_156 (I : MatrixLinearNs2108 p j s) (h : B → ℕ) : B → ℕ :=
  fun β => h β * p ^ j β + s β - WittSubspaceNs1048.absDef_436 p I.1 β

theorem abs_eq_lem_1378 (d : B → ℕ) (x : MatrixLinearNs2108 p j s → M.toCoreArithmeticNs170.W) (I : MatrixLinearNs2108 p j s) :
    matrixSumMatrixDef_36 (w.matrix_linear_le_lem_12 s d) x I = (w.G.card_abs_prod_le_lem {h | absDef_156 I h = d}).1 (x I) := by
  classical
  have e : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + WittSubspaceNs1048.absDef_436 p I.1 β} =
      {h | absDef_156 I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, funext_iff, absDef_156]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [matrix_sum_iff_lem_4, Finset.sum_eq_single I
    (fun I' _ hI => by simp [CoreArithmeticNs106.matrix_linear_le_lem_12, Matrix.diagonal_apply_ne _ hI.symm]) (by simp),
    CoreArithmeticNs106.matrix_linear_le_lem_12, Matrix.diagonal_apply_eq, e]

omit [Fintype B] [Fact p.Prime] in
theorem polynomial_rings_le_lem_550 (I : MatrixLinearNs2108 p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ absDef_156 I h β ∧ absDef_156 I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  constructor <;> simp only [absDef_156] <;> omega

variable {A : M.Sub (MatrixLinearNs2108 p j s)} {r : ℝ} (Z : MatrixLinearNs598 A r)

theorem polynomial_rings_eq_lem_3312 (hA : ∀ d, A.matrixMatrixDef_174 (w.matrix_linear_le_lem_12 s d) ≤ A) :
    ∃ G : MatrixLinearNs1280 Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = matrixSumMatrixDef_36 (w.matrix_linear_le_lem_12 s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op _ (hA d)
  let D := Finset.image₂ (absDef_156 (p := p) (j := j) (s := s)) Finset.univ w.G.π.support
  have h_step_hyp_56580 I h (hh : h ∈ w.G.π.support) : absDef_156 I h ∈ D :=
    Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
  have core_arithmetic_mem_lem_676 d y I : Z.rep ((g d).1 y) I = (w.G.card_abs_prod_le_lem {h | absDef_156 I h = d}).1 (Z.rep y I) := by
    rw [hg, abs_eq_lem_1378]
  have mul d d' y I : Z.rep ((g d * g d').1 y) I =
      (w.G.card_abs_prod_le_lem ({h | absDef_156 I h = d} ∩ {h | absDef_156 I h = d'})).1 (Z.rep y I) := by
    show Z.rep ((g d).1 ((g d').1 y)) I = _
    rw [core_arithmetic_mem_lem_676, core_arithmetic_mem_lem_676, convex_measure_iff_lem_260]
  have off d (hd : d ∉ D) : g d = 0 := Z.card_le_lem_842 fun y => funext fun I => by
    rw [core_arithmetic_mem_lem_676, convex_measure_eq_zero_of_supp_lem_12 (s := {h | absDef_156 I h = d}) _ fun h hh e => hd (e ▸ h_step_hyp_56580 I h hh)]
    simp
  refine ⟨{ π := Finsupp.onFinset D g fun d hd => by_contra fun h => hd (off d h)
            idem := fun d => ?_, matrix_linear_eq_zero_lem_1342 := fun d d' hdd' => ?_, total := ?_ }, hg⟩
  · exact Z.card_le_lem_842 fun y => funext fun I => by
      rw [Finsupp.onFinset_apply, mul, Set.inter_self, core_arithmetic_mem_lem_676]
  · refine Z.card_le_lem_842 fun y => funext fun I => ?_
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul,
      Set.eq_empty_of_forall_notMem (s := {h | absDef_156 I h = d} ∩ {h | absDef_156 I h = d'})
        fun h e => hdd' (e.1.symm.trans e.2), matrix_linear_eq_zero_lem_1066]
    simp
  · rw [Finsupp.onFinset_sum _ fun _ => rfl]
    refine Z.card_le_lem_842 fun y => funext fun I => ?_
    have e := LinearMap.congr_fun (congrArg Subtype.val (abs_sum_mem_of_supp_lem w.G _ (h_step_hyp_56580 I))) (Z.rep y I)
    simp only [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finset.sum_apply,
      core_arithmetic_mem_lem_676] at e ⊢
    simp [e]
end Degree

variable {w : CoreArithmeticNs106 M j c} {s : B → ℕ} (C : ArtinGaloisNs4 w s) {r : ℝ} (Z : MatrixLinearNs598 C.𝕄 r)

structure ConvexMeasureNs84 (a : ConvexMeasureStruct138 Z.N j) : Prop where
  convexMeasureDef_422 : ∀ d y, Z.rep ((a.G.π d).1 y) = matrixSumMatrixDef_36 (w.matrix_linear_le_lem_12 _ d) (Z.rep y)
  val : ∀ (ξ ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) y,
    IsMvpolyPolySumEqZeroPred ξ (Z.rep ((coreArithmeticDef_584 a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (IsMvpolyPolySumEqZeroPred (ξ + ε) (Z.rep y))

theorem abelian_heights_exists_of_prime_spectrum_lem_2 : ∃ T : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ Z.N.toCoreArithmeticNs170.matrixLinearDef_1282,
    (∀ J y, Z.rep ((T J).1 y) = matrixSumMatrixDef_36 (C.τ J) (Z.rep y)) ∧
      ∀ (ξ ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) y,
      IsMvpolyPolySumEqZeroPred ξ (Z.rep ((coreArithmeticDef_584 T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (IsMvpolyPolySumEqZeroPred (ξ + ε) (Z.rep y)) := by
  classical
  choose t ht using fun J => Z.op (C.τ J) (C.artin_galois_exists_of_submodule_lem J)
  have hT J (matrix_eq_zero_lem_168 : t J ≠ 0) : J ∈ C.τ.support := Finsupp.mem_support_iff.2 fun h0 =>
    matrix_eq_zero_lem_168 (Z.card_le_lem_842 fun y => by rw [ht, h0]; funext I; simp [matrix_sum_iff_lem_4])
  refine ⟨Finsupp.onFinset _ t hT, ht, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y) ξ ε, coreArithmeticDef_584, WittSubspaceNs1048.val,
    Finsupp.onFinset_sum _ fun _ => smul_zero _]
  simp [Finsupp.sum, map_sum, ht]

theorem polynomial_rings_eq_lem_1816 : ∃ a : ConvexMeasureStruct138 Z.N j, ConvexMeasureNs84 C Z a := by
  obtain ⟨G, hG⟩ := polynomial_rings_eq_lem_3312 w Z C.IsMatrixLinearIffPred80
  obtain ⟨T, val_fld_5822, val_fld_6406⟩ := abelian_heights_exists_of_prime_spectrum_lem_2 C Z
  refine ⟨⟨G, T, ⟨?_, fun ε ε' => ?_⟩, fun I d => ?_⟩, ⟨hG, val_fld_6406⟩⟩
  · exact Z.card_le_lem_842 fun y => by rw [val_fld_5822, C.zero _ (Z.rep_mem y)]; rfl
  · refine Z.card_le_lem_842 fun y => polynomial_rings_eq_lem_4598 fun ξ => ?_
    change IsMvpolyPolySumEqZeroPred ξ (Z.rep ((coreArithmeticDef_584 T (ε + ε')).1 y)) = IsMvpolyPolySumEqZeroPred ξ (Z.rep ((coreArithmeticDef_584 T ε).1 ((coreArithmeticDef_584 T ε').1 y)))
    rw [val_fld_6406, val_fld_6406, val_fld_6406, ← add_assoc]
    conv_lhs => rw [← mul_inv_cancel_left (w.U (ξ + ε)) (w.U (ξ + ε + ε')), ← mul_assoc]
    rfl
  · refine Z.card_le_lem_842 fun y => ?_
    change Z.rep ((T I).1 ((G.π d).1 y)) = Z.rep ((G.π _).1 ((T I).1 y))
    simp only [val_fld_5822, hG]
    exact C.hom _ (Z.rep_mem y) I d

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearConstructionNs
