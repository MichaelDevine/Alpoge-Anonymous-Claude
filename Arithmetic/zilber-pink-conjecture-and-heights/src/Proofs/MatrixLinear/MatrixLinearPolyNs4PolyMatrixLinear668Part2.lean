module

public import Proofs.MatrixLinear.ConvexMeasureNs1770ProofMatrixLinearNs2108Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
import Proofs.MatrixLinear.WittSubspaceNs714SuppSumMem

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearPolyNs4
open ConvexMeasureNs826 CoreArithmeticNs170

section ConvexMeasureNs1594
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {b a : M.Sub Unit} (h : b ≤ a)

def matrixLinearDef_668 : matrixLinearDef_1238 b a →ₐ[K] (M.sumDef_48 b a h).toCoreArithmeticNs170.matrixLinearDef_1282 := (matrix_linear_iff_lem_624 h).choose

open Classical in
def arithmeticAction (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : (M.sumDef_48 b a h).toCoreArithmeticNs170.matrixLinearDef_1282 :=
  if hf : f ∈ matrixLinearDef_1238 b a then matrixLinearDef_668 h ⟨f, hf⟩ else 0

variable {h} {f g : M.toCoreArithmeticNs170.matrixLinearDef_1282}

theorem matrix_linear_eq_lem_6006 (hf : f ∈ matrixLinearDef_1238 b a) : arithmeticAction h f = matrixLinearDef_668 h ⟨f, hf⟩ := dif_pos hf

theorem core_arithmetic_eq_lem_248 : arithmeticAction h 1 = 1 := (matrix_linear_eq_lem_6006 (one_mem _)).trans (map_one _)

theorem matrix_eq_zero_lem_84 : arithmeticAction h 0 = 0 := (matrix_linear_eq_lem_6006 (zero_mem _)).trans (map_zero _)

theorem core_arithmetic_eq_lem_24950 (hf : f ∈ matrixLinearDef_1238 b a) (hg : g ∈ matrixLinearDef_1238 b a) :
    arithmeticAction h (f * g) = arithmeticAction h f * arithmeticAction h g := by
  rw [matrix_linear_eq_lem_6006 hf, matrix_linear_eq_lem_6006 hg, matrix_linear_eq_lem_6006 (mul_mem hf hg), ← map_mul]; rfl

theorem matrix_eq_zero_lem_80 (hf : f ∈ matrixLinearDef_1238 b a) (hg : g ∈ matrixLinearDef_1238 b a) :
    arithmeticAction h (f + g) = arithmeticAction h f + arithmeticAction h g := by
  rw [matrix_linear_eq_lem_6006 hf, matrix_linear_eq_lem_6006 hg, matrix_linear_eq_lem_6006 (add_mem hf hg), ← map_add]; rfl

theorem convex_measure_eq_lem_5700 (r : K) (hf : f ∈ matrixLinearDef_1238 b a) : arithmeticAction h (r • f) = r • arithmeticAction h f := by
  rw [matrix_linear_eq_lem_6006 hf, matrix_linear_eq_lem_6006 (Subalgebra.smul_mem _ hf r), ← map_smul]; rfl

theorem sum_mem_of_matrix_lem_2 {ι : Type} (s : Finset ι) {F : ι → M.toCoreArithmeticNs170.matrixLinearDef_1282}
    (hF : ∀ i ∈ s, F i ∈ matrixLinearDef_1238 b a) :
    arithmeticAction h (∑ i ∈ s, F i) = ∑ i ∈ s, arithmeticAction h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrix_eq_zero_lem_84]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hF
    rw [Finset.sum_insert hi, Finset.sum_insert hi, matrix_eq_zero_lem_80 hF.1 (Subalgebra.sum_mem _ hF.2),
      ih hF.2]

theorem matrix_linear_eq_lem_13390 (hf : f ∈ matrixLinearDef_1238 b a) {S : M.Sub Unit} (hS : S ≤ a) :
    (convexMeasureDef_906 h Unit S).matrixLinearDef_58 (arithmeticAction h f) = convexMeasureDef_906 h Unit (S.matrixLinearDef_58 f) := by
  rw [matrix_linear_eq_lem_6006 hf]; exact (matrix_linear_iff_lem_624 h).choose_spec.1 _ S hS

def matrixLinearDef_358 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (hu : u.1 ∈ matrixLinearDef_1238 b a) (hu' : u⁻¹.1 ∈ matrixLinearDef_1238 b a) :
    (M.sumDef_48 b a h).toCoreArithmeticNs170.matrixLinearDef_1282ˣ :=
  Units.mk (arithmeticAction h u.1) (arithmeticAction h u⁻¹.1) (by rw [← core_arithmetic_eq_lem_24950 hu hu', Units.mul_inv, core_arithmetic_eq_lem_248])
    (by rw [← core_arithmetic_eq_lem_24950 hu' hu, Units.inv_mul, core_arithmetic_eq_lem_248])

variable (h)
theorem matrix_linear_iff_lem_606 {S T : M.Sub Unit} :
    convexMeasureDef_906 h Unit S ≤ convexMeasureDef_906 h Unit T ↔ S ⊓ a ≤ T ⊓ a ⊔ b := by
  simp only [convex_measure_iff_lem_56, CoreArithmeticNs170.Sub.matrix_mem_lem_262]

theorem matrix_linear_eq_lem_10688 : convexMeasureDef_906 h Unit a = ⊤ := by
  obtain ⟨S, hS⟩ := surj_iff_lem_30 (ι := Unit) h ⊤
  rw [eq_top_iff, ← hS, matrix_linear_iff_lem_606, inf_idem]
  exact le_sup_of_le_left inf_le_right

theorem matrix_linear_eq_lem_5164 (S : M.Sub Unit) : convexMeasureDef_906 h Unit (S ⊓ a ⊔ b) = convexMeasureDef_906 h Unit S :=
  le_antisymm ((matrix_linear_iff_lem_606 h).2 inf_le_left)
    ((matrix_linear_iff_lem_606 h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))

theorem tensor_liouville_eq_lem_782 (S : M.Sub Unit) : matrixLinearDef_900 (convexMeasureDef_906 h Unit S) = matrixLinearDef_900 (S ⊓ a) - matrixLinearDef_900 (S ⊓ b) := by
  simp only [convex_measure_eq_lem_1638, CoreArithmeticNs170.Sub.matrix_mem_lem_262]
end ConvexMeasureNs1594

section Poly
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

theorem witt_subspace_mem_of_submodule_lem {A : Type} [Ring A] [Algebra (CoreArithmeticNs2718 p) A]
    (T : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ A) (V : Submodule (CoreArithmeticNs2718 p) A)
    (h : ∀ ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p), coreArithmeticDef_584 T ξ ∈ V) (I : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)) :
    T I ∈ V :=
  WittSubspaceNs714.witt_subspace_mem_of_submodule_lem (p := p) (N := V) (x := T) LinearMap.id h I

omit [Fintype B] [DecidableEq B] in
theorem sum_mem_lem_1520 {A ι : Type} [Ring A] [Algebra (CoreArithmeticNs2718 p) A] (s : Finset ι)
    (T : ι → WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ A) (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) :
    coreArithmeticDef_584 (∑ i ∈ s, T i) ξ = ∑ i ∈ s, coreArithmeticDef_584 (T i) ξ :=
  map_sum (WittSubspaceNs714.polynomial_rings_eq_lem_1228 ξ) T s

omit [Fintype B] [DecidableEq B] in
theorem matrix_linear_eq_lem_492 {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {b a : M.Sub Unit} (h : b ≤ a)
    (T : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ M.toCoreArithmeticNs170.matrixLinearDef_1282)
    (hT : ∀ I, T I ∈ matrixLinearDef_1238 b a) (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) :
    coreArithmeticDef_584 (T.mapRange (arithmeticAction h) matrix_eq_zero_lem_84) ξ = arithmeticAction h (coreArithmeticDef_584 T ξ) := by
  simp only [coreArithmeticDef_584, WittSubspaceNs1048.val]
  rw [Finsupp.sum_mapRange_index fun _ => smul_zero _, Finsupp.sum, Finsupp.sum,
    sum_mem_of_matrix_lem_2 _ fun I _ => Subalgebra.smul_mem _ (hT I) _]
  exact Finset.sum_congr rfl fun I _ => (convex_measure_eq_lem_5700 _ (hT I)).symm

theorem matrix_linear_eq_lem_3080 {A : Type} [Ring A] [Algebra (CoreArithmeticNs2718 p) A]
    {T T' : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ A} {x y : A}
    (h : ∀ ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p), x * coreArithmeticDef_584 T ξ * y = coreArithmeticDef_584 T' ξ)
    (I : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)) : x * T I * y = T' I := by
  exact DFunLike.congr_fun (WittSubspaceNs714.witt_subspace_eq_lem_2560 (p := p) (x := T.mapRange
    (LinearMap.mulRight (CoreArithmeticNs2718 p) y ∘ₗ LinearMap.mulLeft (CoreArithmeticNs2718 p) x) (map_zero _))
    fun ξ => by rw [← WittSubspaceNs714.witt_subspace_eq_lem_1114]; exact h ξ) I

theorem witt_poly_coeff_eq_lem_2 {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {ι : Type} (G : MatrixLinearNs1280 M ι)
    (F : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p) → M.toCoreArithmeticNs170.matrixLinearDef_1282)
    (Q : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) → ι → ι → Prop)
    (hF : ∀ h h', ∃ co : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ M.toCoreArithmeticNs170.matrixLinearDef_1282,
      (∀ I ∈ co.support, Q I h h') ∧ ∀ ξ, G.π h' * F ξ * G.π h = coreArithmeticDef_584 co ξ) :
    ∃ co : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ M.toCoreArithmeticNs170.matrixLinearDef_1282, (∀ ξ, F ξ = coreArithmeticDef_584 co ξ) ∧
      ∀ I h h', G.π h' * co I * G.π h ≠ 0 → Q I h h' := by
  choose co hQ core_arithmetic_eq_lem_15176 using hF
  have hb : ∀ k k' I, G.π k' * co k k' I * G.π k = co k k' I := fun k k' =>
    matrix_linear_eq_lem_3080 fun ξ => by
      rw [← core_arithmetic_eq_lem_15176 k k' ξ, ← mul_assoc, ← mul_assoc, G.idem, mul_assoc _ (G.π k), G.idem]
  refine ⟨∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, co h h', fun ξ => ?_,
    fun I h h' coeff_ne_zero_of_val_lem => ?_⟩
  · rw [WittSubspaceNs714.supp_sum_mem_lem_30 G (F ξ), sum_mem_lem_1520]
    exact Finset.sum_congr rfl fun h' _ => by
      rw [sum_mem_lem_1520]; exact Finset.sum_congr rfl fun h _ => core_arithmetic_eq_lem_15176 h h' ξ
  · contrapose! coeff_ne_zero_of_val_lem
    simp only [Finsupp.finset_sum_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun k _ => ?_
    rw [← hb k k' I]
    by_cases hk' : h' = k'
    · by_cases hk : h = k
      · subst hk hk'; simp [Finsupp.notMem_support_iff.1 (mt (hQ h h' I) coeff_ne_zero_of_val_lem)]
      · simp [mul_assoc, G.matrix_linear_eq_zero_lem_1342 k h (Ne.symm hk)]
    · simp [← mul_assoc, G.matrix_linear_eq_zero_lem_1342 h' k' hk']
end Poly

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearPolyNs4
