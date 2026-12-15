module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticIff
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableEqSumPart2
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}
def IsSubmoduleAbsExistsPred2 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : M.Sub Unit := CoreArithmeticNs170.Sub.matrixLinearDef_58 f ⊤
def Stab (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (S : M.Sub Unit) : Prop := S.matrixLinearDef_58 f ≤ S
theorem convex_measure_prop_lem_414 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S.matrixLinearDef_58 u.1) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  obtain ⟨φ, hφ, happ⟩ := ConvexMeasureNs826.convex_measure_eq_lem_2804 u; rw [← happ]; exact hφ ι S
theorem convex_measure_eq_lem_4228 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) : ∃ φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.matrixLinearDef_58 u.1 := by
  obtain ⟨φ, -, happ⟩ := ConvexMeasureNs826.convex_measure_eq_lem_2804 u; exact ⟨φ, fun ι _ S => happ ι S⟩
def convexMeasureDef_872 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170 := (convex_measure_eq_lem_4228 u).choose
theorem convex_measure_eq_lem_1370 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (convexMeasureDef_872 u).app ι S =
    S.matrixLinearDef_58 u.1 := (convex_measure_eq_lem_4228 u).choose_spec ι S
theorem convex_measure_eq_lem_4436 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (S : M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((convexMeasureDef_872 u).app Unit S)
    = ConvexMeasureNs826.matrixLinearDef_900 S := by
  rw [convex_measure_eq_lem_1370]; exact convex_measure_prop_lem_414 u S
def convexMeasureDef_570 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (x : M.F) : M.F := ConvexMeasureNs826.matrix_linear_prop_lem_2170 (convexMeasureDef_872 u) (convex_measure_eq_lem_4436 u) x
theorem convex_measure_eq_lem_3418 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (x : M.F) (a : ℝ) : (convexMeasureDef_570 u x).step a = (x.step a).matrixLinearDef_58
    u.1 := convex_measure_eq_lem_1370 u Unit (x.step a)
theorem convex_measure_eq_lem_4206 (u u' : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (x : M.F) : convexMeasureDef_570 (u * u') x = convexMeasureDef_570 u (convexMeasureDef_570 u' x) := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [convex_measure_eq_lem_3418, convex_measure_eq_lem_3418, convex_measure_eq_lem_3418, Units.val_mul, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128]
theorem convex_measure_eq_lem_6478 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (x y : M.F) : convexMeasureDef_570 u (x ⊞₂ y) = convexMeasureDef_570 u x ⊞₂ convexMeasureDef_570 u y :=
  ConvexMeasureNs826.convex_measure_eq_lem_1150 _ _ x y
theorem convex_measure_eq_lem_5990 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (c : ℝ≥0) (x : M.F) : convexMeasureDef_570 u (c • x) = c • convexMeasureDef_570 u x :=
  ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 _ _ c x
theorem convex_measure_eq_lem_5900 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (x y : M.F) : tensorLiouvilleDef_126 (convexMeasureDef_570 u x) (convexMeasureDef_570 u y) = tensorLiouvilleDef_126 x y :=
  convex_measure_eq_lem_5552 (ConvexMeasureNs826.convex_measure_eq_lem_3730 _ _) (ConvexMeasureNs826.convex_measure_eq_zero_lem_734 _ _) x y
theorem convex_measure_eq_lem_4248 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : convexMeasureDef_570 u x = x := by
  refine FilteredRingGrading.ext (funext fun a => ?_); rw [convex_measure_eq_lem_3418]
  exact ConvexMeasureNs826.core_arithmetic_le_lem_3452 (h a) (convex_measure_prop_lem_414 u _).ge
section Calculus
variable {e f g : M.toCoreArithmeticNs170.matrixLinearDef_1282} {S : M.Sub Unit}
theorem convex_measure_le_lem_2714 (f g : M.toCoreArithmeticNs170.matrixLinearDef_1282) : IsSubmoduleAbsExistsPred2 (f * g) = (IsSubmoduleAbsExistsPred2 g).matrixLinearDef_58 f := CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128 f g ⊤
theorem convex_measure_le_lem_3014 (f g : M.toCoreArithmeticNs170.matrixLinearDef_1282) : IsSubmoduleAbsExistsPred2 (f * g) ≤ IsSubmoduleAbsExistsPred2 f := CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_656 f g
theorem convex_measure_iff_lem_110 (f g : M.toCoreArithmeticNs170.matrixLinearDef_1282) : IsSubmoduleAbsExistsPred2 (f + g) ≤ IsSubmoduleAbsExistsPred2 f ⊔ IsSubmoduleAbsExistsPred2 g := CoreArithmeticNs170.Sub.submodule_matrix_le_lem_6 f g ⊤
theorem convex_measure_iff_lem_114 : IsSubmoduleAbsExistsPred2 f = ⊥ ↔ f = 0 := CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_976
theorem convex_measure_iff_lem_86 (he : e * e = e) : IsSubmoduleAbsExistsPred2 f ≤ IsSubmoduleAbsExistsPred2 e ↔ e * f = f := CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_878 he
theorem convex_measure_le_lem_1290 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (S : M.Sub Unit) : S.matrixLinearDef_58 f ≤ IsSubmoduleAbsExistsPred2 f :=
  CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 f le_top
theorem convex_measure_eq_lem_6448 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 f) = ConvexMeasureNs826.artinGaloisDef_56 f := rfl
theorem Stab.mvpoly_poly_eq_lem_20 (S : M.Sub Unit) : Stab 0 S := (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1668 S).trans_le bot_le
theorem Stab.mvpoly_poly_eq_lem (S : M.Sub Unit) : Stab 1 S := (CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11784 S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128 f g S).trans_le ((CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S :=
  (CoreArithmeticNs170.Sub.submodule_matrix_le_lem_6 f g S).trans (sup_le hf hg)
theorem Stab.core_arithmetic_prop_lem_12 (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S :=
  (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1798 f g S).trans (sup_le hf hg)
theorem Stab.smul (c : K) (hf : Stab f S) : Stab (c • f) S := (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1816 c f S).trans hf
theorem Stab.core_arithmetic_prop_lem_8 {J : Type*} {s : Finset J} {a : J → M.toCoreArithmeticNs170.matrixLinearDef_1282} (h : ∀ j ∈ s, Stab (a j) S) :
    Stab (∑ j ∈ s, a j) S := CoreArithmeticNs170.Sub.sum_le_lem_1514 h
theorem convex_measure_eq_zero_of_tendsto_lem_4 {α : Type*} {l : Filter α} [l.NeBot] {r : α → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ n in l, ConvexMeasureNs826.artinGaloisDef_56 f ≤ r n) : f = 0 :=
  ConvexMeasureNs826.convex_measure_iff_lem_308.1 (le_antisymm (ge_of_tendsto hr h) (ConvexMeasureNs826.convex_measure_le_lem_1960 f))
end Calculus
structure CoreArithmeticNs506 (M : ConvexMeasureNs826.{0} K) where
  π : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282
  idem : ∀ i, π i * π i = π i
  matrix_linear_eq_zero_lem_1342 : ∀ i j, i ≠ j → π i * π j = 0
  total : ⨆ i, IsSubmoduleAbsExistsPred2 (π i) = ⊤
  sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (π i))
namespace CoreArithmeticNs506
variable (G : CoreArithmeticNs506 M)
def suppSumProdDef (i : ℤ) : M.Sub Unit := ⨆ l ≥ i, IsSubmoduleAbsExistsPred2 (G.π l)
def core_arithmetic_le_lem_36 (i : ℤ) : M.Sub Unit := ⨆ l < i, IsSubmoduleAbsExistsPred2 (G.π l)
def ConvexMeasureCalculusNs (n : ℕ) : Prop := ∀ i : ℤ, i < -n ∨ n ≤ i → G.π i = 0
theorem sum_mem_lem_870 (i j : ℤ) : G.π i * G.π j = if i = j then G.π i else 0 := by
  split_ifs with h
  · subst h; exact G.idem i
  · exact G.matrix_linear_eq_zero_lem_1342 i j h
theorem sum_mem_lem_236 (a : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282) {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
  · rw [mul_assoc, G.idem]
  · intro j _ hj; rw [mul_assoc, G.matrix_linear_eq_zero_lem_1342 j i hj, mul_zero]
theorem sum_mem_lem_552 {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.sum_mem_lem_236 (fun _ => 1) hi
theorem tendsto_sum_mem_lem_8 {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s,
    G.π j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => G.sum_mem_lem_552 (h hi)
private theorem sum_mem_lem_2152 (s : Finset ℤ) :
    ConvexMeasureNs826.artinGaloisDef_56 (∑ i ∈ s, G.π i) = ∑ i ∈ s, ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.π i)) := by
  induction s using Finset.induction_on with
  | empty => simp [ConvexMeasureNs826.convex_measure_iff_lem_308]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    refine ConvexMeasureNs826.convex_measure_eq_lem_5170 (G.idem a) (G.tendsto_sum_mem_lem_8 subset_rfl) ?_ ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => G.matrix_linear_eq_zero_lem_1342 a j (by rintro rfl; exact ha hj)
    · rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => G.matrix_linear_eq_zero_lem_1342 j a (by rintro rfl; exact ha hj)
theorem convex_measure_eq_lem_4814 : Summable fun i : ℤ => ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.π i)) := by
  refine summable_of_sum_le (c := M.mass_2) (fun _ => ConvexMeasureNs826.matrix_le_lem_220 _) fun s => ?_; rw [← G.sum_mem_lem_2152]
  exact ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top
theorem tendsto_sum_mem_lem_16 : Tendsto (fun s : Finset ℤ => ConvexMeasureNs826.artinGaloisDef_56 (1 - ∑ i ∈ s, G.π i)) atTop (𝓝
    0) := by
  have htop : M.mass_2 ≤ ∑' i, ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.π i)) := by
    have := CoreArithmeticExtendNs4.sum_le_lem_212 (L := M.Sub Unit) (a := fun i => IsSubmoduleAbsExistsPred2 (G.π i)) G.convex_measure_eq_lem_4814
    rwa [G.total] at this
  have hle : ∑' i, ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.π i)) ≤ M.mass_2 :=
    G.convex_measure_eq_lem_4814.tsum_le_of_sum_le fun s => by rw [← G.sum_mem_lem_2152]; exact ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top
  have key : ∀ s : Finset ℤ,
      ConvexMeasureNs826.artinGaloisDef_56 (1 - ∑ i ∈ s, G.π i) = M.mass_2 - ∑ i ∈ s, ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.π i)) := fun s => by
    have h := ConvexMeasureNs826.tendsto_eventually_lem_20
      (CoreArithmeticNs170.Sub.core_arithmetic_prop_lem_2242 (ι := Unit) (G.tendsto_sum_mem_lem_8 (subset_refl s)))
    rw [← G.sum_mem_lem_2152]; simp only [ConvexMeasureNs826.artinGaloisDef_56]; linarith
  simp_rw [key]
  have := (tendsto_const_nhds (x := M.mass_2)).sub G.convex_measure_eq_lem_4814.hasSum
  rwa [le_antisymm hle htop, sub_self] at this
theorem convex_measure_eq_lem_692 (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.π i)) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 _))
    (fun i => ?_) ((G.sq.mul_left 2).add (G.convex_measure_eq_lem_4814.mul_left (2 * t ^ 2)))
  have := ConvexMeasureNs826.matrix_le_lem_220 (IsSubmoduleAbsExistsPred2 (G.π i)); nlinarith [sq_nonneg ((i : ℝ) - t)]
theorem convex_measure_eq_lem_2832 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : IsSubmoduleAbsExistsPred2 f = ⨆ i, IsSubmoduleAbsExistsPred2 (f * G.π i) := by
  refine le_antisymm ?_ (iSup_le fun i => convex_measure_le_lem_3014 f _)
  refine ConvexMeasureNs826.core_arithmetic_le_of_tendsto_lem_6 (l := atTop)
    (T := fun s : Finset ℤ => IsSubmoduleAbsExistsPred2 (f * (1 - ∑ i ∈ s, G.π i))) ?_ (Eventually.of_forall fun s => ?_)
  · exact squeeze_zero (fun _ => ConvexMeasureNs826.matrix_le_lem_220 _) (fun s => (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).2)
      G.tendsto_sum_mem_lem_16
  · calc IsSubmoduleAbsExistsPred2 f = IsSubmoduleAbsExistsPred2 (∑ i ∈ s, f * G.π i + f * (1 - ∑ i ∈ s, G.π i)) := by
          rw [← Finset.mul_sum, ← mul_add, add_sub_cancel, mul_one]
      _ ≤ IsSubmoduleAbsExistsPred2 (∑ i ∈ s, f * G.π i) ⊔ IsSubmoduleAbsExistsPred2 (f * (1 - ∑ i ∈ s, G.π i)) := convex_measure_iff_lem_110 _ _
      _ ≤ (⨆ i, IsSubmoduleAbsExistsPred2 (f * G.π i)) ⊔ IsSubmoduleAbsExistsPred2 (f * (1 - ∑ i ∈ s, G.π i)) :=
          sup_le_sup_right (CoreArithmeticNs170.Sub.sum_le_lem_1514 fun i _ => le_iSup (fun i => IsSubmoduleAbsExistsPred2 (f * G.π i)) i) _
theorem convex_measure_eq_lem_644 {f g : M.toCoreArithmeticNs170.matrixLinearDef_1282} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero]
  refine convex_measure_eq_zero_of_tendsto_lem_4 G.tendsto_sum_mem_lem_16 (Eventually.of_forall fun s => ?_)
  have : f - g = (f - g) * (1 - ∑ i ∈ s, G.π i) := by
    rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    rw [sub_mul, h, sub_self]
  rw [this]; exact (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).2
theorem sum_mem_lem_186 {f g : M.toCoreArithmeticNs170.matrixLinearDef_1282} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  rw [← sub_eq_zero]
  refine convex_measure_eq_zero_of_tendsto_lem_4 G.tendsto_sum_mem_lem_16 (Eventually.of_forall fun s => ?_)
  have : f - g = (1 - ∑ i ∈ s, G.π i) * (f - g) := by
    rw [sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    rw [mul_sub, h, sub_self]
  rw [this]; exact (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).1
theorem sum_eq_zero_lem_4 (a : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282) : ∃ u : M.toCoreArithmeticNs170.matrixLinearDef_1282, ∀ i, u * G.π i = a i * G.π i := by
  obtain ⟨u, hu⟩ := ConvexMeasureNs826.tendsto_sum_mem_lem_4 (fun i => a i * G.π i)
    (Summable.of_nonneg_of_le (fun _ => ConvexMeasureNs826.convex_measure_le_lem_1960 _) (fun i => (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).2)
        G.convex_measure_eq_lem_4814)
  refine ⟨u, fun i => sub_eq_zero.1 (convex_measure_eq_zero_of_tendsto_lem_4 hu ?_)⟩
  filter_upwards [Filter.eventually_ge_atTop {i}] with s hs
  have : u * G.π i - a i * G.π i = -((∑ j ∈ s, a j * G.π j - u) * G.π i) := by
    rw [sub_mul, G.sum_mem_lem_236 a (hs (Finset.mem_singleton_self i))]; abel
  rw [this, ConvexMeasureNs826.convex_measure_le_lem_2446]; exact (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).1
def polynomial_rings_eq_lem_74 (f : ℤ → K) : M.toCoreArithmeticNs170.matrixLinearDef_1282 := (G.sum_eq_zero_lem_4 fun i => f i • 1).choose
theorem convex_measure_eq_lem_7614 (f : ℤ → K) (i : ℤ) : G.polynomial_rings_eq_lem_74 f * G.π i = f i • G.π i := by
  have := (G.sum_eq_zero_lem_4 fun i => f i • (1 : M.toCoreArithmeticNs170.matrixLinearDef_1282)).choose_spec i
  rw [smul_mul_assoc, one_mul] at this; exact this
theorem convex_measure_eq_lem_3544 (f : ℤ → K) (i : ℤ) : G.π i * G.polynomial_rings_eq_lem_74 f = f i • G.π i := by
  refine G.convex_measure_eq_lem_644 fun j => ?_
  rw [mul_assoc, G.convex_measure_eq_lem_7614, mul_smul_comm, smul_mul_assoc, G.sum_mem_lem_870]; split_ifs with h
  · rw [h]
  · simp
theorem convex_measure_eq_lem_974 (f g : ℤ → K) : G.polynomial_rings_eq_lem_74 (f * g) = G.polynomial_rings_eq_lem_74 f * G.polynomial_rings_eq_lem_74 g := by
  refine G.convex_measure_eq_lem_644 fun i => ?_
  rw [G.convex_measure_eq_lem_7614, mul_assoc, G.convex_measure_eq_lem_7614, mul_smul_comm, G.convex_measure_eq_lem_7614, smul_smul, Pi.mul_apply,
      mul_comm]
theorem convex_measure_eq_lem_2044 (f g : ℤ → K) : G.polynomial_rings_eq_lem_74 (f + g) = G.polynomial_rings_eq_lem_74 f + G.polynomial_rings_eq_lem_74 g := by
  refine G.convex_measure_eq_lem_644 fun i => ?_
  rw [G.convex_measure_eq_lem_7614, add_mul, G.convex_measure_eq_lem_7614, G.convex_measure_eq_lem_7614, Pi.add_apply, add_smul]
theorem convex_measure_eq_lem_6316 (c : K) (f : ℤ → K) : G.polynomial_rings_eq_lem_74 (c • f) = c • G.polynomial_rings_eq_lem_74 f := by
  refine G.convex_measure_eq_lem_644 fun i => ?_
  rw [G.convex_measure_eq_lem_7614, smul_mul_assoc, G.convex_measure_eq_lem_7614, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem convex_measure_eq_lem_1564 : G.polynomial_rings_eq_lem_74 1 = 1 := by
  refine G.convex_measure_eq_lem_644 fun i => ?_; rw [G.convex_measure_eq_lem_7614, one_mul, Pi.one_apply, one_smul]
theorem convex_measure_prop_lem_1374 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j)
    S) :
    Stab f S := by
  refine ConvexMeasureNs826.core_arithmetic_le_of_tendsto_lem_6 (l := atTop)
    (T := fun s : Finset ℤ => IsSubmoduleAbsExistsPred2 (f - (∑ i ∈ s, G.π i) * f * ∑ i ∈ s, G.π i)) ?_
    (Eventually.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => ConvexMeasureNs826.matrix_le_lem_220 _) (fun s => ?_)
      (by simpa using G.tendsto_sum_mem_lem_16.const_mul 2)
    set e := ∑ i ∈ s, G.π i; have : f - e * f * e = (1 - e) * f + e * f * (1 - e) := by noncomm_ring
    change ConvexMeasureNs826.artinGaloisDef_56 _ ≤ _; rw [this]
    linarith [ConvexMeasureNs826.convex_measure_le_lem_3422 ((1 - e) * f) (e * f * (1 - e)), (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 (1 - e) f).1,
      (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 (e * f) (1 - e)).2]
  · set e := ∑ i ∈ s, G.π i
    have hS : Stab (e * f * e) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.core_arithmetic_prop_lem_8 fun i _ => Stab.core_arithmetic_prop_lem_8 fun j _ => h _ _
    calc S.matrixLinearDef_58 f = S.matrixLinearDef_58 (e * f * e + (f - e * f * e)) := by rw [add_sub_cancel]
      _ ≤ S.matrixLinearDef_58 (e * f * e) ⊔ S.matrixLinearDef_58 (f - e * f * e) := CoreArithmeticNs170.Sub.submodule_matrix_le_lem_6 _ _ _
      _ ≤ S ⊔ IsSubmoduleAbsExistsPred2 (f - e * f * e) := sup_le_sup hS (convex_measure_le_lem_1290 _ _)
theorem convex_measure_prop_lem_908 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S)
    (h_step_hyp_38688 : ∀ i, Stab (G.π i) S) : Stab f S := G.convex_measure_prop_lem_1374 h
theorem convex_measure_iff_lem_206 {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.polynomial_rings_eq_lem_74 f) S := by
  refine G.convex_measure_prop_lem_1374 fun i j => ?_; rw [G.convex_measure_eq_lem_3544, smul_mul_assoc]
  exact ((hS i).mul (hS j)).smul _
def card_abs_prod_le_lem (s : Set ℤ) : M.toCoreArithmeticNs170.matrixLinearDef_1282 := G.polynomial_rings_eq_lem_74 (s.indicator 1)
open Classical in
theorem supp_mem_lem_88 (s : Set ℤ) (i : ℤ) : G.card_abs_prod_le_lem s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [card_abs_prod_le_lem, G.convex_measure_eq_lem_7614]; by_cases h : i ∈ s <;> simp [h]
theorem matrix_linear_lt_lem_34 (s t : Set ℤ) : G.card_abs_prod_le_lem s * G.card_abs_prod_le_lem t = G.card_abs_prod_le_lem (s ∩ t) := by
  rw [card_abs_prod_le_lem, card_abs_prod_le_lem, card_abs_prod_le_lem, ← G.convex_measure_eq_lem_974, Set.inter_indicator_one]
theorem convex_measure_eq_lem_302 (s : Set ℤ) : G.card_abs_prod_le_lem s * G.card_abs_prod_le_lem s = G.card_abs_prod_le_lem s := by rw [matrix_linear_lt_lem_34, Set.inter_self]
theorem convex_measure_eq_lem_4774 (s : Set ℤ) : 1 -                  G.card_abs_prod_le_lem s = G.card_abs_prod_le_lem sᶜ := by
  refine G.convex_measure_eq_lem_644 fun i => ?_; rw [sub_mul, one_mul, G.supp_mem_lem_88,             G.supp_mem_lem_88]
  by_cases h : i ∈ s <;> simp [h]
theorem supp_eq_lem_60 (i : ℤ) : G.card_abs_prod_le_lem {i} =                G.π i := by
  refine G.convex_measure_eq_lem_644 fun j => ?_; rw [G.supp_mem_lem_88, G.sum_mem_lem_870];                   by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]
theorem convex_measure_mem_lem_306 (i : ℤ) : G.card_abs_prod_le_lem (Set.Ici i) - G.card_abs_prod_le_lem (Set.Ici (i + 1)) = G.π i := by
  refine G.convex_measure_eq_lem_644 fun j => ?_; rw [sub_mul, G.supp_mem_lem_88, G.supp_mem_lem_88, G.sum_mem_lem_870]
  simp only [Set.mem_Ici]; by_cases h1 : i = j
  · subst h1; simp
  · by_cases h2 : i + 1 ≤ j
    · simp [h1, h2, show i ≤ j by omega]
    · simp [h1, h2, show ¬i ≤ j by omega]
theorem convex_measure_lt_lem_222 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (s : Set ℤ) : (IsSubmoduleAbsExistsPred2 (G.card_abs_prod_le_lem s)).matrixLinearDef_58 f = ⨆ l ∈ s, IsSubmoduleAbsExistsPred2 (f *
    G.π l) := by
  rw [← convex_measure_le_lem_2714, G.convex_measure_eq_lem_2832]; refine iSup_congr fun l => ?_; rw [mul_assoc, G.supp_mem_lem_88]
  by_cases h : l ∈ s
  · rw [iSup_pos h]; simp only [h, ↓reduceIte]
  · rw [iSup_neg h]; simp only [h, ↓reduceIte, mul_zero]; exact convex_measure_iff_lem_114.2 rfl
theorem convex_measure_ne_zero_lem_214 (s : Set ℤ) : IsSubmoduleAbsExistsPred2 (G.card_abs_prod_le_lem s) = ⨆ l ∈ s, IsSubmoduleAbsExistsPred2 (G.π l) := by
  simpa [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11784] using G.convex_measure_lt_lem_222 1 s
theorem convex_measure_eq_lem_3070 (i : ℤ) : G.suppSumProdDef i = IsSubmoduleAbsExistsPred2 (G.card_abs_prod_le_lem (Set.Ici i)) := (G.convex_measure_ne_zero_lem_214 _).symm
theorem convex_measure_eq_lem_46 (i : ℤ) : G.core_arithmetic_le_lem_36 i = IsSubmoduleAbsExistsPred2 (G.card_abs_prod_le_lem (Set.Iio i)) := (G.convex_measure_ne_zero_lem_214 _).symm
theorem mono_eq_lem_60 : Antitone G.suppSumProdDef := fun i j h => iSup₂_mono' fun l hl => ⟨l, h.trans hl, le_rfl⟩
theorem mono_le_lem_4 : Monotone G.core_arithmetic_le_lem_36 :=
  fun i j h => iSup₂_mono' fun l hl => ⟨l, lt_of_lt_of_le hl h, le_rfl⟩
theorem convex_measure_le_lem_3404 {i l : ℤ} (h : i ≤ l) : IsSubmoduleAbsExistsPred2 (G.π l) ≤ G.suppSumProdDef i := le_iSup₂_of_le l h le_rfl
theorem convex_measure_le_lem_3292 {i l : ℤ} (h : l < i) : IsSubmoduleAbsExistsPred2 (G.π l) ≤ G.core_arithmetic_le_lem_36 i := le_iSup₂_of_le l h le_rfl
theorem convex_measure_prop_lem_14 (i : ℤ) : IsCompl (G.suppSumProdDef i) (G.core_arithmetic_le_lem_36 i) := by
  rw [G.convex_measure_eq_lem_3070, G.convex_measure_eq_lem_46, ← Set.compl_Ici, ← G.convex_measure_eq_lem_4774]; exact CoreArithmeticNs170.Sub.core_arithmetic_prop_lem_2242 (G.convex_measure_eq_lem_302 _)
theorem convex_measure_lt_lem_160 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (i : ℤ) : (G.suppSumProdDef i).matrixLinearDef_58 f = ⨆ l ≥ i, IsSubmoduleAbsExistsPred2 (f * G.π l) := by
  rw [G.convex_measure_eq_lem_3070]; exact G.convex_measure_lt_lem_222 f _
theorem convex_measure_iff_lem_298 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (i : ℤ) : (G.core_arithmetic_le_lem_36 i).matrixLinearDef_58 f = ⨆ l < i, IsSubmoduleAbsExistsPred2 (f * G.π l) := by
  rw [G.convex_measure_eq_lem_46]; exact G.convex_measure_lt_lem_222 f _
theorem convex_measure_iff_lem_192 (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.suppSumProdDef i ⊔ S ⊓ G.core_arithmetic_le_lem_36 i
    := by
  have key : ∀ i, Stab (G.card_abs_prod_le_lem (Set.Ici i)) S ↔ S = S ⊓ G.suppSumProdDef i ⊔ S ⊓ G.core_arithmetic_le_lem_36 i := fun i => by
    rw [G.convex_measure_eq_lem_3070, G.convex_measure_eq_lem_46, ← Set.compl_Ici, ← G.convex_measure_eq_lem_4774]; exact CoreArithmeticNs170.matrix_linear_iff_lem_518 (G.convex_measure_eq_lem_302 _) S
  simp only [← key]
  exact ⟨fun h i => G.convex_measure_iff_lem_206 h _, fun h i => G.convex_measure_mem_lem_306 i ▸ (h i).core_arithmetic_prop_lem_12 (h (i + 1))⟩
def matrixLinearDef_60 : CoreArithmeticNs506 M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  matrix_linear_eq_zero_lem_1342 i j h := G.matrix_linear_eq_zero_lem_1342 _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.convex_measure_eq_lem_692 1).comp_injective inj
theorem sum_le_lem_582 (i : ℤ) : G.matrixLinearDef_60.suppSumProdDef i = G.core_arithmetic_le_lem_36 (-i) := by
  refine le_antisymm (iSup₂_le fun l hl => G.convex_measure_le_lem_3292 (by omega)) (iSup₂_le fun l hl => ?_)
  refine le_iSup₂_of_le (-l - 1) (by omega) ?_
  show IsSubmoduleAbsExistsPred2 (G.π l) ≤ IsSubmoduleAbsExistsPred2 (G.π (-(-l - 1) - 1)); rw [show -(-l - 1) - 1 = l by omega]
theorem sum_le_lem_852 (s : Set ℤ) : ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.card_abs_prod_le_lem s)) ≤ ∑' l, s.indicator (fun l => ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2
    (G.π l))) l := by
  have ha : ∀ l, ConvexMeasureNs826.matrixLinearDef_900 (⨆ (_ : l ∈ s), IsSubmoduleAbsExistsPred2 (G.π l)) = s.indicator (fun l => ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.π l)))
      l := by
    intro l; by_cases h : l ∈ s
    · rw [iSup_pos h, Set.indicator_of_mem h]
    · rw [iSup_neg h, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]; exact (Set.indicator_apply_eq_zero.2 fun h' => absurd h' h).symm
  have hs : Summable fun l => ConvexMeasureNs826.matrixLinearDef_900 (⨆ (_ : l ∈ s), IsSubmoduleAbsExistsPred2 (G.π l)) :=
    (G.convex_measure_eq_lem_4814.indicator s).congr fun l => (ha l).symm
  rw [G.convex_measure_ne_zero_lem_214, ← tsum_congr ha]
  exact CoreArithmeticExtendNs4.sum_le_lem_212 (L := M.Sub Unit) (a := fun l => ⨆ (_ : l ∈ s), IsSubmoduleAbsExistsPred2 (G.π l)) hs
theorem tendsto_eq_lem_504 : Tendsto (fun n : ℕ => (n : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (G.suppSumProdDef n)) atTop (𝓝 0) := by
  set c := fun l : ℤ => (l : ℝ) ^ 2 * ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.π l))
  have c0 : ∀ l, 0 ≤ c l := fun l => mul_nonneg (sq_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 _)
  have tail : Tendsto (fun n : ℕ => ∑' l, (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (n : ℕ) l => (Set.Ici (n : ℤ)).indicator c l) (g := fun _ => (0 : ℝ)) (bound := c)
          G.sq
      (fun l => tendsto_const_nhds.congr' ?_) (Eventually.of_forall fun n l => ?_)
    · simpa using this
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      exact (Set.indicator_apply_eq_zero.2 fun h => absurd (Set.mem_Ici.1 h) (by omega)).symm
    · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun l _ => c0 l) l)]
      exact Set.indicator_le_self' (fun l _ => c0 l) l
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (ConvexMeasureNs826.matrix_le_lem_220 _)) (fun n => ?_) tail
  rw [G.convex_measure_eq_lem_3070]; refine (mul_le_mul_of_nonneg_left (G.sum_le_lem_852 _) n.cast_nonneg).trans ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun l => ?_) ((G.convex_measure_eq_lem_4814.indicator _).mul_left _)
      (G.sq.indicator _)
  by_cases h : l ∈ Set.Ici (n : ℤ)
  · have hn : (n : ℤ) ≤ l ^ 2 := by
      rcases (show l = 0 ∨ 1 ≤ l by have := Set.mem_Ici.1 h; omega) with rfl | hl
      · have := Set.mem_Ici.1 h; simp; omega
      · nlinarith [Set.mem_Ici.1 h]
    simp only [Set.indicator_of_mem h, c]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (ConvexMeasureNs826.matrix_le_lem_220 _)
  · simp [h]
theorem convex_measure_eq_lem_5078 : ⨆ i, G.suppSumProdDef i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_le fun i => (G.convex_measure_le_lem_3404 le_rfl).trans (le_iSup G.suppSumProdDef i)))
theorem integrable_eq_lem_238 : ⨅ i, G.suppSumProdDef i = ⊥ := by
  have hl : Tendsto (fun n : ℕ => ConvexMeasureNs826.matrixLinearDef_900 (G.suppSumProdDef n)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => ConvexMeasureNs826.matrix_le_lem_220 _)
      ((eventually_ge_atTop 1).mono fun n hn =>
        le_mul_of_one_le_left (ConvexMeasureNs826.matrix_le_lem_220 _) (by exact_mod_cast hn)) G.tendsto_eq_lem_504
  have h0 : ConvexMeasureNs826.matrixLinearDef_900 (⨅ i, G.suppSumProdDef i) ≤ 0 :=
    ge_of_tendsto hl (Eventually.of_forall fun n => ConvexMeasureNs826.core_arithmetic_le_lem_1328 (iInf_le _ _))
  exact (ConvexMeasureNs826.core_arithmetic_le_lem_3452 bot_le (h0.trans ConvexMeasureNs826.convex_measure_eq_zero_lem_754.ge)).symm
private theorem integrable_eq_lem_236 : IntegrableOn (fun a : ℝ => a * ConvexMeasureNs826.matrixLinearDef_900 (G.suppSumProdDef ⌈a - 1 / 2⌉))
    (Set.Ioi 0) := by
  have anti : Antitone fun a : ℝ => ConvexMeasureNs826.matrixLinearDef_900 (G.suppSumProdDef ⌈a - 1 / 2⌉) := fun a b h =>
    ConvexMeasureNs826.core_arithmetic_le_lem_1328 (G.mono_eq_lem_60 (Int.ceil_mono (by linarith)))
  refine integrable_eq_of_sum_lem (r := fun l : ℤ => (l : ℝ) + 1 / 2) (fun l => ConvexMeasureNs826.matrix_le_lem_220 (IsSubmoduleAbsExistsPred2
      (G.π l)))
    (G.convex_measure_eq_lem_692 (1 / 2)) anti (fun _ => ConvexMeasureNs826.matrix_le_lem_220 _) fun a _ => ?_
  rw [G.convex_measure_eq_lem_3070]; refine (ENNReal.ofReal_le_ofReal (G.sum_le_lem_852 _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => ConvexMeasureNs826.matrix_le_lem_220 _) _)
    (G.convex_measure_eq_lem_4814.indicator _)]
  refine tsum_congr fun l => ?_; by_cases h : a ≤ (l : ℝ) + 1 / 2
  · have hl : l ∈ Set.Ici ⌈a - 1 / 2⌉ := Set.mem_Ici.2 (Int.ceil_le.2 (by linarith))
    rw [Set.indicator_of_mem hl, Set.indicator_of_mem (Set.mem_Iic.2 h)]
  · have hl : l ∉ Set.Ici ⌈a - 1 / 2⌉ := fun hl => h (by linarith [Int.ceil_le.1 (Set.mem_Ici.1
      hl)])
    rw [Set.indicator_apply_eq_zero.2 fun h' => absurd h' hl, ENNReal.ofReal_zero,
      Set.indicator_apply_eq_zero.2 fun h' => absurd (Set.mem_Iic.1 h') h]
theorem convex_measure_eq_lem_522 : ConvexMeasureRingNs fun a : ℝ => G.suppSumProdDef ⌈a - 1 / 2⌉ := by
  have anti : Antitone fun a : ℝ => G.suppSumProdDef ⌈a - 1 / 2⌉ := fun a b h =>
    G.mono_eq_lem_60 (Int.ceil_mono (by linarith))
  refine ⟨anti, fun a => ?_, ?_, ?_, G.integrable_eq_lem_236, ?_⟩
  · refine le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have hc : (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a := by linarith [Int.ceil_lt_add_one (a - 1 / 2)]
    obtain ⟨b, hb1, hb2⟩ := exists_between hc
    exact iInf₂_le_of_le b hb2 (G.mono_eq_lem_60 (Int.le_ceil_iff.2 (by linarith)))
  · refine top_le_iff.1 (G.convex_measure_eq_lem_5078.ge.trans (iSup_le fun i : ℤ => ?_))
    refine le_iSup_of_le ((i : ℝ) + 1 / 2) ?_
    simp only [add_sub_cancel_right, Int.ceil_intCast, le_refl]
  · refine le_bot_iff.1 ((le_iInf fun i : ℤ => ?_).trans G.integrable_eq_lem_238.le)
    refine iInf_le_of_le ((i : ℝ) + 1 / 2) ?_
    simp only [add_sub_cancel_right, Int.ceil_intCast, le_refl]
  ·
    have hr : IntegrableOn (fun a : ℝ => -a * ConvexMeasureNs826.matrixLinearDef_900 (G.matrixLinearDef_60.suppSumProdDef ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * ConvexMeasureNs826.matrixLinearDef_900 (G.matrixLinearDef_60.suppSumProdDef ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.matrixLinearDef_60.integrable_eq_lem_236)
    have prop_fld_626 : Antitone fun a : ℝ => val (G.suppSumProdDef ⌈a - 1 / 2⌉) := fun a b h => ConvexMeasureNs826.core_arithmetic_le_lem_1328 (anti h)
    refine hr.mono' (measurable_id.mul (measurable_const.sub prop_fld_626.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    have hc := ConvexMeasureNs826.tendsto_eventually_lem_20 (G.convex_measure_prop_lem_14 ⌈a - 1 / 2⌉)
    have hle : ConvexMeasureNs826.matrixLinearDef_900 (G.core_arithmetic_le_lem_36 ⌈a - 1 / 2⌉) ≤ ConvexMeasureNs826.matrixLinearDef_900 (G.matrixLinearDef_60.suppSumProdDef ⌈-a - 1 / 2⌉) := by
      rw [sum_le_lem_582]; refine ConvexMeasureNs826.core_arithmetic_le_lem_1328 (G.mono_le_lem_4 ?_); rw [le_neg, Int.ceil_le]; push_cast
      linarith [Int.ceil_lt_add_one (a - 1 / 2)]
    rw [ConvexMeasureNs826.sum_mem_lem_2074, ConvexMeasureNs826.convex_measure_eq_lem_1920, norm_mul, Real.norm_of_nonpos ha.le,
      Real.norm_of_nonneg (sub_nonneg.2 (show ConvexMeasureNs826.matrixLinearDef_900 _ ≤ M.mass_2 from ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top))]
    exact mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.2 ha.le)
theorem convex_measure_eq_lem_2550 : ConvexMeasureRingNs fun a : ℝ => G.core_arithmetic_le_lem_36 (-⌈a - 1 / 2⌉) := by
  simpa only [sum_le_lem_582] using G.matrixLinearDef_60.convex_measure_eq_lem_522
def convexMeasureDef_8 : M.F := G.convex_measure_eq_lem_522.convexMeasureDef_370
def w' : M.F := G.convex_measure_eq_lem_2550.convexMeasureDef_370
theorem convex_measure_eq_lem_3514 (a : ℝ) : G.convexMeasureDef_8.step a = G.suppSumProdDef ⌈a - 1 / 2⌉ := rfl
theorem convex_measure_eq_lem_2332 (a : ℝ) : G.w'.step a = G.core_arithmetic_le_lem_36 (-⌈a - 1 / 2⌉) := rfl
theorem convex_measure_ne_lem_58 : FilteredRingGrading.ConvexMeasureShiftNs G.convexMeasureDef_8 G.w' := by
  have dense : Dense (Set.range fun i : ℤ => (i : ℝ) + 1 / 2)ᶜ := (Set.countable_range
      _).dense_compl ℝ
  refine FilteredRingGrading.convex_measure_prop_lem_1336 dense fun a ha => ?_
  have coeff_ne_zero_of_val_lem : ∀ i : ℤ, a ≠ i + 1 / 2 := fun i h => ha ⟨i, h.symm⟩
  have key : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    have h1 := Int.ceil_lt_add_one (a - 1 / 2)
    have h2 : a - 1 / 2 < ⌈a - 1 / 2⌉ :=
      lt_of_le_of_ne (Int.le_ceil _) fun h => coeff_ne_zero_of_val_lem ⌈a - 1 / 2⌉ (by linarith)
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  rw [convex_measure_eq_lem_3514, convex_measure_eq_lem_2332, key, neg_neg]; exact G.convex_measure_prop_lem_14 _
theorem convex_measure_iff_lem_22 (S : M.Sub Unit) : FilteredRingGrading.ConvexMeasureShiftNs2 G.convexMeasureDef_8 G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [convex_measure_iff_lem_192]; constructor
  · intro h i; have hs := G.convex_measure_ne_lem_58.convex_measure_mem_lem_288 h ((i : ℝ) + 1 / 2)
    rw [convex_measure_eq_lem_3514, add_sub_cancel_right, Int.ceil_intCast] at hs
    refine le_antisymm (hs.le.trans (sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => ?_))
        _))
      (sup_le inf_le_left inf_le_left)
    rw [convex_measure_eq_lem_2332]; refine G.mono_le_lem_4 ?_; rw [neg_le, Int.le_ceil_iff]; push_cast
    linarith [Set.mem_Ioi.1 hb]
  · intro h
    refine (G.convex_measure_ne_lem_58.convex_measure_iff_lem_22 S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [convex_measure_eq_lem_3514, convex_measure_eq_lem_2332]
    refine (h ⌈a - 1 / 2⌉).le.trans (sup_le_sup_left (inf_le_inf_left S (G.mono_le_lem_4 ?_)) _)
    rw [le_neg, Int.ceil_le]; push_cast; linarith [Int.ceil_lt_add_one (a - 1 / 2)]
theorem ConvexMeasureCalculusNs.convex_measure_le_lem_1252 {G : CoreArithmeticNs506 M} {n : ℕ} (h : G.ConvexMeasureCalculusNs n) {i : ℤ} (hi : n ≤ i) : G.suppSumProdDef i = ⊥ :=
  iSup₂_eq_bot.2 fun l hl => by rw [h l (Or.inr (by omega)), convex_measure_iff_lem_114.2 rfl]
theorem ConvexMeasureCalculusNs.convex_measure_le_lem_3440 {G : CoreArithmeticNs506 M} {n : ℕ} (h : G.ConvexMeasureCalculusNs n) {i : ℤ} (hi : i ≤ -n) : G.core_arithmetic_le_lem_36 i = ⊥ :=
  iSup₂_eq_bot.2 fun l hl => by rw [h l (Or.inl (by omega)), convex_measure_iff_lem_114.2 rfl]
theorem ConvexMeasureCalculusNs.convex_measure_eq_lem_6528 {G : CoreArithmeticNs506 M} {n : ℕ} (h : G.ConvexMeasureCalculusNs n) {i : ℤ} (hi : i ≤ -n) : G.suppSumProdDef i = ⊤ := by
  simpa [h.convex_measure_le_lem_3440 hi] using (G.convex_measure_prop_lem_14 i).sup_eq_top
theorem ConvexMeasureCalculusNs.abs_lt_lem_104 {G : CoreArithmeticNs506 M} {n : ℕ} (h : G.ConvexMeasureCalculusNs n) (m : ℕ) : ConvexMeasureNs836 (((2 * m : ℕ) : ℝ≥0) • G.convexMeasureDef_8)
    (2 * m * n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using ConvexMeasureNs836.mvpoly_poly_eq_lem_20
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.convexMeasureDef_8).step a = G.suppSumProdDef ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 (by positivity), convex_measure_eq_lem_3514]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k =>
      by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]; push_cast
    constructor <;> intro h <;> linarith
  simp only [ConvexMeasureNs836, step]
  refine ⟨fun a => congrArg G.suppSumProdDef (eq_of_forall_ge_iff fun k => ?_), h.convex_measure_eq_lem_6528 ?_, h.convex_measure_le_lem_1252 ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]; push_cast; linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]; push_cast; linarith
section Chain
variable {A : Type*} [Ring A] {e : ℤ → A} (mul : ∀ i j, e i * e j = e (max i j))
include mul
private theorem convex_measure_le_lem_3982 (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1)
    else 0 := by
  rw [mul_sub, mul, mul]; split_ifs with h
  · rw [max_eq_right h, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
private theorem convex_measure_eq_lem_118 (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, convex_measure_le_lem_3982 mul, convex_measure_le_lem_3982 mul]; by_cases h : i = j
  · subst h; simp
  · by_cases h' : i ≤ j
    · simp [h, h', show i + 1 ≤ j by omega]
    · simp [h, h', show ¬i + 1 ≤ j by omega]
private theorem mono_exists_lem_4 (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by
  rw [sub_mul, mul, mul, max_eq_right (by omega), max_self, sub_self]
end Chain
private theorem matrix_exists_of_card_lem {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, IsSubmoduleAbsExistsPred2 (e i) = A i) ∧ ∀ i, IsSubmoduleAbsExistsPred2 (1 - e i) = C i := by
  choose e idem h_step_hyp_16514 imC using fun i => CoreArithmeticNs170.matrix_linear_eq_lem_374 (h i)
  refine ⟨e, fun i j => ?_, h_step_hyp_16514, imC⟩; rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (convex_measure_iff_lem_86 (idem i)).1 ((h_step_hyp_16514 j).trans_le ((hA hij).trans (h_step_hyp_16514 i).ge))
  · rw [max_eq_left hij]
    have h1 := (convex_measure_iff_lem_86 (f := 1 - e j) (IsIdempotentElem.one_sub (idem i))).1
      ((imC j).trans_le ((hC hij).trans (imC i).ge))
    have h2 : (1 - e i) * (1 - e j) = 1 - e j - e i + e i * e j := by noncomm_ring
    rw [h2] at h1
    calc e i * e j = (1 - e j - e i + e i * e j) - (1 - e j) + e i := by abel
      _ = e i := by rw [h1]; abel
private theorem convex_measure_le_of_tendsto_lem_40 {e : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282} (small : Tendsto (fun k => ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (e
    k))) atTop (𝓝 0))
    (i : ℤ) : IsSubmoduleAbsExistsPred2 (e i) ≤ ⨆ l ≥ i, IsSubmoduleAbsExistsPred2 (e l - e (l + 1)) := by
  refine ConvexMeasureNs826.core_arithmetic_le_of_tendsto_lem_6 small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hik ih =>
    have hk : IsSubmoduleAbsExistsPred2 (e k) ≤ IsSubmoduleAbsExistsPred2 (e k - e (k + 1)) ⊔ IsSubmoduleAbsExistsPred2 (e (k + 1)) := by
      simpa using convex_measure_iff_lem_110 (e k - e (k + 1)) (e (k + 1))
    exact ih.trans (sup_le le_sup_left (hk.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥
        i) => IsSubmoduleAbsExistsPred2 (e l - e (l + 1))) k hik) _)))
theorem convex_measure_eq_of_mono_lem_28 {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i,
    IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (ConvexMeasureNs826.matrixLinearDef_900 (A i) - ConvexMeasureNs826.matrixLinearDef_900 (A (i + 1)))) :
    ∃ G : CoreArithmeticNs506 M, (∀ i, G.suppSumProdDef i = A i) ∧ ∀ i, G.core_arithmetic_le_lem_36 i = C i := by
  obtain ⟨e, mul, h_step_hyp_16514, imC⟩ := matrix_exists_of_card_lem hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have h_step_hyp_39302 : ∀ i, (e i - e (i + 1)) * (e i - e (i + 1)) = e i - e (i + 1) := fun i =>
    (convex_measure_eq_lem_118 mul i i).trans (ite_eq_left rfl)
  have h_ne_hyp_166 : ∀ i j, i ≠ j → (e i - e (i + 1)) * (e j - e (j + 1)) = 0 := fun i j hij =>
    (convex_measure_eq_lem_118 mul i j).trans (ite_eq_right hij)
  have polynomial_rings_ne_zero_lem_122 : ∀ i, ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (e i - e (i + 1))) = ConvexMeasureNs826.matrixLinearDef_900 (A i) - ConvexMeasureNs826.matrixLinearDef_900 (A (i + 1)) := fun i =>
      by
    have := ConvexMeasureNs826.convex_measure_eq_lem_5170 (h_step_hyp_39302 i) (idem (i + 1)) (mono_exists_lem_4 mul i)
      ((convex_measure_le_lem_3982 mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this; rw [← h_step_hyp_16514 i, ← h_step_hyp_16514 (i + 1)]; simp only [ConvexMeasureNs826.artinGaloisDef_56] at this; unfold IsSubmoduleAbsExistsPred2
    linarith
  have small : Tendsto (fun k => ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (e k))) atTop (𝓝 0) := by
    simpa only [bot, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, h_step_hyp_16514] using CoreArithmeticExtendNs4.tendsto_eq_lem_404 hA
  have le : ∀ i, A i ≤ ⨆ l ≥ i, IsSubmoduleAbsExistsPred2 (e l - e (l + 1)) := fun i =>
    (h_step_hyp_16514 i).ge.trans (convex_measure_le_of_tendsto_lem_40 small i)
  let G : CoreArithmeticNs506 M := ⟨fun i => e i - e (i + 1), h_step_hyp_39302, h_ne_hyp_166,
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l
        le_rfl))),
    by simpa only [polynomial_rings_ne_zero_lem_122] using sq⟩
  have ge : ∀ i, G.suppSumProdDef i = A i := fun i => by
    refine le_antisymm (iSup₂_le fun l hl => ?_) (le i); rw [← h_step_hyp_16514 i]
    exact (convex_measure_iff_lem_86 (idem i)).2 ((convex_measure_le_lem_3982 mul i l).trans (ite_eq_left hl))
  refine ⟨G, ge, fun i => ConvexMeasureNs826.core_arithmetic_le_lem_3452 (iSup₂_le fun l hl => ?_) ?_⟩
  · rw [← imC i]; refine (convex_measure_iff_lem_86 (IsIdempotentElem.one_sub (idem i))).2 ?_
    rw [sub_mul, one_mul, sub_eq_self]
    exact (convex_measure_le_lem_3982 mul i l).trans (ite_eq_right (by omega))
  · have h1 := ConvexMeasureNs826.tendsto_eventually_lem_20 (h i); have h2 := ConvexMeasureNs826.tendsto_eventually_lem_20 (G.convex_measure_prop_lem_14 i)
    rw [ge] at h2; linarith
end CoreArithmeticNs506
theorem convex_measure_eq_lem_7204 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : CoreArithmeticNs506 M,
    (∀ i : ℤ, G.suppSumProdDef i = n.step (i * δ)) ∧ (∀ i : ℤ, n.schemes_curves_eq_lem_2 {i * δ} = 0 → G.core_arithmetic_le_lem_36 i = n'.step (-(i * δ)))
        ∧
      ∀ S, FilteredRingGrading.ConvexMeasureShiftNs2 n n' S → ∀ i, Stab (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  have top : ⨆ i : ℤ, n.step (i * δ) = ⊤ := by
    refine top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋ (n.anti ?_)))
    exact (le_div_iff₀ hδ).1 (Int.floor_le _)
  have bot : ⨅ i : ℤ, n.step (i * δ) = ⊥ := by
    refine le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉ (n.anti ?_)).trans n.bot.le)
    exact (div_le_iff₀ hδ).1 (Int.le_ceil _)
  obtain ⟨G, ge, lt⟩ := CoreArithmeticNs506.convex_measure_eq_of_mono_lem_28 (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i =>
        h.convex_measure_mem_lem_280 _)
    top bot (n.convex_measure_eq_lem_6446 hδ)
  refine ⟨G, ge, fun i hi => ConvexMeasureNs826.core_arithmetic_le_lem_3452 ?_ ?_, fun S hS => (G.convex_measure_iff_lem_192 S).2 fun i
      => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · have h1 := ConvexMeasureNs826.tendsto_eventually_lem_20 (h.convex_measure_prop_lem_14 hi)
    have h2 := ConvexMeasureNs826.tendsto_eventually_lem_20 (G.convex_measure_prop_lem_14 i); rw [ge] at h2; linarith
  · rw [ge, lt]; exact h.convex_measure_mem_lem_288 hS _
end PlacedTensorLiouville.MatrixLinearNs370
