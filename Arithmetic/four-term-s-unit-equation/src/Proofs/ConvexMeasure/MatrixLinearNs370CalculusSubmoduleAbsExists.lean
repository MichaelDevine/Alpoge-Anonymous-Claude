module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticIffPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableEqSum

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
  obtain ⟨φ, hφ, h⟩ := ConvexMeasureNs826.convex_measure_eq_lem_2804 u
  rw [← h, hφ ι S]
theorem convex_measure_eq_lem_4228 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) : ∃ φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.matrixLinearDef_58 u.1 := CoreArithmeticNs170.convex_measure_eq_lem_2804 u
def convexMeasureDef_872 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170 := (convex_measure_eq_lem_4228 u).choose
theorem convex_measure_eq_lem_1370 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (convexMeasureDef_872 u).app ι S = S.matrixLinearDef_58 u.1 :=
  (convex_measure_eq_lem_4228 u).choose_spec ι S
theorem convex_measure_eq_lem_4436 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (S : M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((convexMeasureDef_872 u).app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  rw [convex_measure_eq_lem_1370, convex_measure_prop_lem_414]
def convexMeasureDef_570 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (x : M.F) : M.F := ConvexMeasureNs826.matrix_linear_prop_lem_2170 (convexMeasureDef_872 u) (convex_measure_eq_lem_4436 u) x
theorem convex_measure_eq_lem_3418 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (x : M.F) (a : ℝ) : (convexMeasureDef_570 u x).step a = (x.step a).matrixLinearDef_58 u.1 :=
  convex_measure_eq_lem_1370 u Unit _
theorem convex_measure_eq_lem_4206 (u u' : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (x : M.F) : convexMeasureDef_570 (u * u') x = convexMeasureDef_570 u (convexMeasureDef_570 u' x) :=
  FilteredRingGrading.ext (funext fun a => by simp only [convex_measure_eq_lem_3418, Units.val_mul, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128])
theorem convex_measure_eq_lem_6478 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (x y : M.F) : convexMeasureDef_570 u (x ⊞₂ y) = convexMeasureDef_570 u x ⊞₂ convexMeasureDef_570 u y := ConvexMeasureNs826.convex_measure_eq_lem_1150 _ _ x y
theorem convex_measure_eq_lem_5990 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (c : ℝ≥0) (x : M.F) : convexMeasureDef_570 u (c • x) = c • convexMeasureDef_570 u x := ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 _ _ c x
theorem convex_measure_eq_lem_5900 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) (x y : M.F) : tensorLiouvilleDef_126 (convexMeasureDef_570 u x) (convexMeasureDef_570 u y) = tensorLiouvilleDef_126 x y := ConvexMeasureNs826.convex_measure_eq_lem_7356 _ _ x y
theorem convex_measure_eq_lem_4248 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : convexMeasureDef_570 u x = x :=
  FilteredRingGrading.ext (funext fun a => (convex_measure_eq_lem_3418 u x a).trans (ConvexMeasureNs826.core_arithmetic_le_lem_3452 (h a) (convex_measure_prop_lem_414 u _).ge))

section Calculus
variable {e f g : M.toCoreArithmeticNs170.matrixLinearDef_1282} {S : M.Sub Unit}
theorem convex_measure_le_lem_2714 (f g : M.toCoreArithmeticNs170.matrixLinearDef_1282) : IsSubmoduleAbsExistsPred2 (f * g) = (IsSubmoduleAbsExistsPred2 g).matrixLinearDef_58 f := CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128 f g ⊤
theorem convex_measure_le_lem_3014 (f g : M.toCoreArithmeticNs170.matrixLinearDef_1282) : IsSubmoduleAbsExistsPred2 (f * g) ≤ IsSubmoduleAbsExistsPred2 f := CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_656 f g
theorem convex_measure_iff_lem_110 (f g : M.toCoreArithmeticNs170.matrixLinearDef_1282) : IsSubmoduleAbsExistsPred2 (f + g) ≤ IsSubmoduleAbsExistsPred2 f ⊔ IsSubmoduleAbsExistsPred2 g := CoreArithmeticNs170.Sub.submodule_matrix_le_lem_6 f g ⊤
theorem convex_measure_iff_lem_114 : IsSubmoduleAbsExistsPred2 f = ⊥ ↔ f = 0 := CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_976
theorem convex_measure_iff_lem_86 (he : e * e = e) : IsSubmoduleAbsExistsPred2 f ≤ IsSubmoduleAbsExistsPred2 e ↔ e * f = f := CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_878 he
theorem convex_measure_le_lem_1290 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (S : M.Sub Unit) : S.matrixLinearDef_58 f ≤ IsSubmoduleAbsExistsPred2 f := CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 f le_top
theorem convex_measure_eq_lem_6448 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 f) = ConvexMeasureNs826.artinGaloisDef_56 f := rfl

theorem Stab.mvpoly_poly_eq_lem_20 (S : M.Sub Unit) : Stab 0 S := (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1668 S).trans_le bot_le
theorem Stab.mvpoly_poly_eq_lem (S : M.Sub Unit) : Stab 1 S := (CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11784 S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128 f g S).trans_le ((CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S := (CoreArithmeticNs170.Sub.submodule_matrix_le_lem_6 f g S).trans (sup_le hf hg)
theorem Stab.core_arithmetic_prop_lem_12 (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S := (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1798 f g S).trans (sup_le hf hg)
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
  exacts [h ▸ G.idem i, G.matrix_linear_eq_zero_lem_1342 i j h]

theorem sum_mem_lem_236 (a : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282) {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi fun j _ h => by rw [mul_assoc, G.matrix_linear_eq_zero_lem_1342 j i h, mul_zero],
    mul_assoc, G.idem]

theorem sum_mem_lem_552 {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.sum_mem_lem_236 1 hi

theorem tendsto_sum_mem_lem_8 {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => G.sum_mem_lem_552 (h hi)

theorem tendsto_sum_mem_lem_16 : Tendsto (fun s : Finset ℤ => ConvexMeasureNs826.artinGaloisDef_56 (1 - ∑ i ∈ s, G.π i)) atTop (𝓝 0) := by
  have idem : ∀ s : Finset ℤ, (∑ j ∈ s, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := fun s =>
    G.tendsto_sum_mem_lem_8 subset_rfl
  have mono : Monotone fun s : Finset ℤ => IsSubmoduleAbsExistsPred2 (∑ i ∈ s, G.π i) := fun s t h =>
    (convex_measure_iff_lem_86 (idem t)).2 (G.tendsto_sum_mem_lem_8 h)
  have top : ⨆ s : Finset ℤ, IsSubmoduleAbsExistsPred2 (∑ i ∈ s, G.π i) = ⊤ :=
    top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le {i} (by rw [Finset.sum_singleton])))
  have lim := (CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 mono).const_sub M.mass_2
  rw [top, ConvexMeasureNs826.convex_measure_eq_lem_1920, ← ConvexMeasureNs826.mass_2, sub_self] at lim
  exact lim.congr fun s => sub_eq_of_eq_add' (ConvexMeasureNs826.tendsto_eventually_lem_20 (CoreArithmeticNs170.Sub.core_arithmetic_prop_lem_2242 (idem s))).symm

theorem convex_measure_eq_lem_4814 : Summable fun i : ℤ => ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.π i)) := by
  refine G.sq.of_norm_bounded_eventually ((eventually_cofinite_ne 0).mono fun i hi => ?_)
  rw [Real.norm_of_nonneg (ConvexMeasureNs826.matrix_le_lem_220 _)]
  exact le_mul_of_one_le_left (ConvexMeasureNs826.matrix_le_lem_220 _) (by exact_mod_cast (one_le_sq_iff_one_le_abs i).2 (Int.one_le_abs hi))

theorem convex_measure_eq_lem_692 (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.π i)) := by
  refine ((G.sq.mul_left 2).add (G.convex_measure_eq_lem_4814.mul_left (2 * t ^ 2))).of_nonneg_of_le
    (fun i => mul_nonneg (sq_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 _)) fun i => ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (i - t)]) (ConvexMeasureNs826.matrix_le_lem_220 _)

theorem convex_measure_eq_lem_2832 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : IsSubmoduleAbsExistsPred2 f = ⨆ i, IsSubmoduleAbsExistsPred2 (f * G.π i) := by
  simp only [convex_measure_le_lem_2714, ← ConvexMeasureNs826.core_arithmetic_eq_lem_25566, G.total]
  rfl

theorem convex_measure_eq_lem_644 {f g : M.toCoreArithmeticNs170.matrixLinearDef_1282} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero, ← convex_measure_iff_lem_114, G.convex_measure_eq_lem_2832]
  exact iSup_eq_bot.2 fun i => by rw [sub_mul, h, sub_self, convex_measure_iff_lem_114]

theorem sum_mem_lem_186 {f g : M.toCoreArithmeticNs170.matrixLinearDef_1282} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  refine sub_eq_zero.1 (convex_measure_eq_zero_of_tendsto_lem_4 G.tendsto_sum_mem_lem_16 (.of_forall fun s => ?_))
  have : (1 - ∑ i ∈ s, G.π i) * (f - g) = f - g := by simp [sub_mul, mul_sub, Finset.sum_mul, h]
  exact this ▸ (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).1

theorem sum_eq_zero_lem_4 (a : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282) : ∃ u : M.toCoreArithmeticNs170.matrixLinearDef_1282, ∀ i, u * G.π i = a i * G.π i := by
  obtain ⟨u, hu⟩ := ConvexMeasureNs826.tendsto_sum_mem_lem_4 (fun i => a i * G.π i)
    (G.convex_measure_eq_lem_4814.of_nonneg_of_le (fun _ => ConvexMeasureNs826.convex_measure_le_lem_1960 _) fun i => (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).2)
  refine ⟨u, fun i => (sub_eq_zero.1 (convex_measure_eq_zero_of_tendsto_lem_4 hu ((eventually_ge_atTop {i}).mono fun s hi => ?_))).symm⟩
  rw [← G.sum_mem_lem_236 a (Finset.singleton_subset_iff.1 hi), ← sub_mul]
  exact (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).1

def polynomial_rings_eq_lem_74 (f : ℤ → K) : M.toCoreArithmeticNs170.matrixLinearDef_1282 := (G.sum_eq_zero_lem_4 fun i => f i • 1).choose
theorem convex_measure_eq_lem_7614 (f : ℤ → K) (i : ℤ) : G.polynomial_rings_eq_lem_74 f * G.π i = f i • G.π i := by
  rw [polynomial_rings_eq_lem_74, (G.sum_eq_zero_lem_4 fun i => f i • 1).choose_spec i, smul_one_mul]
theorem convex_measure_eq_lem_3544 (f : ℤ → K) (i : ℤ) : G.π i * G.polynomial_rings_eq_lem_74 f = f i • G.π i := G.convex_measure_eq_lem_644 fun j => by
  rw [mul_assoc, convex_measure_eq_lem_7614, mul_smul_comm, smul_mul_assoc, sum_mem_lem_870]
  split_ifs with h
  exacts [by rw [h], by simp]
theorem convex_measure_eq_lem_974 (f g : ℤ → K) : G.polynomial_rings_eq_lem_74 (f * g) = G.polynomial_rings_eq_lem_74 f * G.polynomial_rings_eq_lem_74 g := G.convex_measure_eq_lem_644 fun i => by
  rw [mul_assoc, convex_measure_eq_lem_7614, convex_measure_eq_lem_7614, mul_smul_comm, convex_measure_eq_lem_7614, smul_smul, Pi.mul_apply, mul_comm]
theorem convex_measure_eq_lem_2044 (f g : ℤ → K) : G.polynomial_rings_eq_lem_74 (f + g) = G.polynomial_rings_eq_lem_74 f + G.polynomial_rings_eq_lem_74 g := G.convex_measure_eq_lem_644 fun i => by
  rw [add_mul, convex_measure_eq_lem_7614, convex_measure_eq_lem_7614, convex_measure_eq_lem_7614, Pi.add_apply, add_smul]
theorem convex_measure_eq_lem_6316 (c : K) (f : ℤ → K) : G.polynomial_rings_eq_lem_74 (c • f) = c • G.polynomial_rings_eq_lem_74 f := G.convex_measure_eq_lem_644 fun i => by
  rw [smul_mul_assoc, convex_measure_eq_lem_7614, convex_measure_eq_lem_7614, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem convex_measure_eq_lem_1564 : G.polynomial_rings_eq_lem_74 1 = 1 := G.convex_measure_eq_lem_644 fun i => by rw [convex_measure_eq_lem_7614, Pi.one_apply, one_smul, one_mul]

theorem convex_measure_prop_lem_1374 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S) :
    Stab f S := by
  let e := fun s : Finset ℤ => ∑ i ∈ s, G.π i
  refine ConvexMeasureNs826.core_arithmetic_le_of_tendsto_lem_6 (l := atTop) (T := fun s => IsSubmoduleAbsExistsPred2 ((1 - e s) * f + e s * f * (1 - e s))) ?_
    (.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => ConvexMeasureNs826.matrix_le_lem_220 _) (fun s => ?_)
      (by simpa using G.tendsto_sum_mem_lem_16.add G.tendsto_sum_mem_lem_16)
    exact (ConvexMeasureNs826.convex_measure_le_lem_3422 _ _).trans (add_le_add (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).1 (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).2)
  · have block : Stab (e s * f * e s) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.core_arithmetic_prop_lem_8 fun j _ => Stab.core_arithmetic_prop_lem_8 fun i _ => h i j
    have split : f = e s * f * e s + ((1 - e s) * f + e s * f * (1 - e s)) := by noncomm_ring
    conv_lhs => rw [split]
    exact (CoreArithmeticNs170.Sub.submodule_matrix_le_lem_6 _ _ S).trans (sup_le_sup block (convex_measure_le_lem_1290 _ S))

theorem convex_measure_prop_lem_908 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S)
    (h_step_hyp_38688 : ∀ i, Stab (G.π i) S) : Stab f S := G.convex_measure_prop_lem_1374 h

theorem convex_measure_iff_lem_206 {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.polynomial_rings_eq_lem_74 f) S :=
  G.convex_measure_prop_lem_1374 fun i j => by rw [convex_measure_eq_lem_3544]; exact ((hS i).smul _).mul (hS j)

def card_abs_prod_le_lem (s : Set ℤ) : M.toCoreArithmeticNs170.matrixLinearDef_1282 := G.polynomial_rings_eq_lem_74 (s.indicator 1)

open Classical in
theorem supp_mem_lem_88 (s : Set ℤ) (i : ℤ) : G.card_abs_prod_le_lem s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [card_abs_prod_le_lem, convex_measure_eq_lem_7614, Set.indicator_apply]
  split_ifs <;> simp

theorem matrix_linear_lt_lem_34 (s t : Set ℤ) : G.card_abs_prod_le_lem s * G.card_abs_prod_le_lem t = G.card_abs_prod_le_lem (s ∩ t) := by rw [card_abs_prod_le_lem, card_abs_prod_le_lem, card_abs_prod_le_lem, ← convex_measure_eq_lem_974, Set.inter_indicator_one]
theorem convex_measure_eq_lem_302 (s : Set ℤ) : G.card_abs_prod_le_lem s * G.card_abs_prod_le_lem s = G.card_abs_prod_le_lem s := by rw [matrix_linear_lt_lem_34, Set.inter_self]
theorem convex_measure_eq_lem_4774 (s : Set ℤ) : 1 - G.card_abs_prod_le_lem s = G.card_abs_prod_le_lem sᶜ := by
  rw [sub_eq_iff_eq_add, card_abs_prod_le_lem, card_abs_prod_le_lem, ← convex_measure_eq_lem_2044, Set.indicator_compl_add_self, convex_measure_eq_lem_1564]
theorem supp_eq_lem_60 (i : ℤ) : G.card_abs_prod_le_lem {i} = G.π i := G.convex_measure_eq_lem_644 fun j => by
  rw [supp_mem_lem_88, sum_mem_lem_870]
  by_cases h : i = j <;> simp [h, eq_comm]
theorem convex_measure_mem_lem_306 (i : ℤ) : G.card_abs_prod_le_lem (Set.Ici i) - G.card_abs_prod_le_lem (Set.Ici (i + 1)) = G.π i := by
  rw [← G.supp_eq_lem_60, sub_eq_iff_eq_add, card_abs_prod_le_lem, card_abs_prod_le_lem, card_abs_prod_le_lem, ← convex_measure_eq_lem_2044, ← Set.Ioi_insert, Set.insert_eq,
    Set.indicator_union_of_disjoint (by simp)]
  rfl

theorem convex_measure_lt_lem_222 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (s : Set ℤ) : (IsSubmoduleAbsExistsPred2 (G.card_abs_prod_le_lem s)).matrixLinearDef_58 f = ⨆ l ∈ s, IsSubmoduleAbsExistsPred2 (f * G.π l) := by
  rw [← convex_measure_le_lem_2714, G.convex_measure_eq_lem_2832]
  refine iSup_congr fun l => ?_
  rw [mul_assoc, supp_mem_lem_88]
  split_ifs with h <;> simp [h, convex_measure_iff_lem_114]

theorem convex_measure_ne_zero_lem_214 (s : Set ℤ) : IsSubmoduleAbsExistsPred2 (G.card_abs_prod_le_lem s) = ⨆ l ∈ s, IsSubmoduleAbsExistsPred2 (G.π l) := by
  simpa only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11784, one_mul] using G.convex_measure_lt_lem_222 1 s
theorem convex_measure_eq_lem_3070 (i : ℤ) : G.suppSumProdDef i = IsSubmoduleAbsExistsPred2 (G.card_abs_prod_le_lem (Set.Ici i)) := (G.convex_measure_ne_zero_lem_214 _).symm
theorem convex_measure_eq_lem_46 (i : ℤ) : G.core_arithmetic_le_lem_36 i = IsSubmoduleAbsExistsPred2 (G.card_abs_prod_le_lem (Set.Iio i)) := (G.convex_measure_ne_zero_lem_214 _).symm
theorem mono_eq_lem_60 : Antitone G.suppSumProdDef := fun _ _ h => biSup_mono fun _ hl => h.trans hl
theorem mono_le_lem_4 : Monotone G.core_arithmetic_le_lem_36 := fun _ _ h => biSup_mono fun _ hl => hl.trans_le h
theorem convex_measure_le_lem_3404 {i l : ℤ} (h : i ≤ l) : IsSubmoduleAbsExistsPred2 (G.π l) ≤ G.suppSumProdDef i := le_iSup₂_of_le l h le_rfl
theorem convex_measure_le_lem_3292 {i l : ℤ} (h : l < i) : IsSubmoduleAbsExistsPred2 (G.π l) ≤ G.core_arithmetic_le_lem_36 i := le_iSup₂_of_le l h le_rfl

theorem convex_measure_prop_lem_14 (i : ℤ) : IsCompl (G.suppSumProdDef i) (G.core_arithmetic_le_lem_36 i) := by
  rw [convex_measure_eq_lem_3070, convex_measure_eq_lem_46, ← Set.compl_Ici, ← convex_measure_eq_lem_4774]
  exact CoreArithmeticNs170.Sub.core_arithmetic_prop_lem_2242 (G.convex_measure_eq_lem_302 _)

theorem convex_measure_lt_lem_160 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (i : ℤ) : (G.suppSumProdDef i).matrixLinearDef_58 f = ⨆ l ≥ i, IsSubmoduleAbsExistsPred2 (f * G.π l) := by
  rw [convex_measure_eq_lem_3070, convex_measure_lt_lem_222]
  rfl
theorem convex_measure_iff_lem_298 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (i : ℤ) : (G.core_arithmetic_le_lem_36 i).matrixLinearDef_58 f = ⨆ l < i, IsSubmoduleAbsExistsPred2 (f * G.π l) := by
  rw [convex_measure_eq_lem_46, convex_measure_lt_lem_222]
  rfl

theorem convex_measure_iff_lem_192 (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.suppSumProdDef i ⊔ S ⊓ G.core_arithmetic_le_lem_36 i := by
  have cut : ∀ i, Stab (G.card_abs_prod_le_lem (Set.Ici i)) S ↔ S = S ⊓ G.suppSumProdDef i ⊔ S ⊓ G.core_arithmetic_le_lem_36 i := fun i => by
    rw [convex_measure_eq_lem_3070, convex_measure_eq_lem_46, ← Set.compl_Ici, ← convex_measure_eq_lem_4774]
    exact CoreArithmeticNs170.matrix_linear_iff_lem_518 (G.convex_measure_eq_lem_302 _) S
  simp only [← cut]
  exact ⟨fun h i => G.convex_measure_iff_lem_206 h _, fun h i => G.convex_measure_mem_lem_306 i ▸ (h i).core_arithmetic_prop_lem_12 (h (i + 1))⟩

def matrixLinearDef_60 : CoreArithmeticNs506 M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  matrix_linear_eq_zero_lem_1342 i j h := G.matrix_linear_eq_zero_lem_1342 _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.convex_measure_eq_lem_692 1).comp_injective inj

theorem sum_le_lem_582 (i : ℤ) : G.matrixLinearDef_60.suppSumProdDef i = G.core_arithmetic_le_lem_36 (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.convex_measure_le_lem_3292 (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [matrixLinearDef_60]))

theorem sum_le_lem_852 (s : Set ℤ) : ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.card_abs_prod_le_lem s)) ≤ ∑' l, s.indicator (fun l => ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.π l))) l := by
  have val : ∀ l, val (⨆ _ : l ∈ s, IsSubmoduleAbsExistsPred2 (G.π l)) = s.indicator (fun l => ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.π l))) l := fun l => by
    by_cases h : l ∈ s <;> simp [h, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  rw [convex_measure_ne_zero_lem_214, ← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← tsum_congr val]
  exact CoreArithmeticExtendNs4.sum_le_lem_212 ((G.convex_measure_eq_lem_4814.indicator s).congr fun l => (val l).symm)

theorem tendsto_eq_lem_504 : Tendsto (fun n : ℕ => (n : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (G.suppSumProdDef n)) atTop (𝓝 0) := by
  let c := fun l => ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (G.π l))
  have lim : Tendsto (fun n : ℕ => ∑' l, n * (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence G.sq (fun l => tendsto_const_nhds.congr' ?_)
      (.of_forall fun n l => ?_)
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici]; omega), mul_zero]
    · by_cases h : l ∈ Set.Ici (n : ℤ)
      · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (ConvexMeasureNs826.matrix_le_lem_220 _))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.trans (Int.le_self_sq l)) (ConvexMeasureNs826.matrix_le_lem_220 _)
      · rw [Set.indicator_of_notMem h, mul_zero, norm_zero]
        exact mul_nonneg (sq_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 _)
  rw [tsum_zero] at lim
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (ConvexMeasureNs826.matrix_le_lem_220 _)) (fun n => ?_) lim
  rw [tsum_mul_left, convex_measure_eq_lem_3070]
  exact mul_le_mul_of_nonneg_left (G.sum_le_lem_852 _) n.cast_nonneg

theorem convex_measure_eq_lem_5078 : ⨆ i, G.suppSumProdDef i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_mono fun _ => G.convex_measure_le_lem_3404 le_rfl))

theorem integrable_eq_lem_238 : ⨅ i, G.suppSumProdDef i = ⊥ := by
  refine CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (ge_of_tendsto G.tendsto_eq_lem_504 ((eventually_ge_atTop 1).mono fun n hn => ?_))
  exact (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (iInf_le _ _)).trans (le_mul_of_one_le_left (ConvexMeasureNs826.matrix_le_lem_220 _) (by exact_mod_cast hn))

private theorem integrable_eq_lem_236 : IntegrableOn (fun a : ℝ => a * ConvexMeasureNs826.matrixLinearDef_900 (G.suppSumProdDef ⌈a - 1 / 2⌉)) (Set.Ioi 0) := by
  refine integrable_eq_of_sum_lem (fun l => ConvexMeasureNs826.matrix_le_lem_220 (IsSubmoduleAbsExistsPred2 (G.π l))) (G.convex_measure_eq_lem_692 (1 / 2))
    (fun a b h => ConvexMeasureNs826.core_arithmetic_le_lem_1328 (G.mono_eq_lem_60 (Int.ceil_mono (by linarith)))) (fun _ => ConvexMeasureNs826.matrix_le_lem_220 _) fun a _ => ?_
  rw [convex_measure_eq_lem_3070]
  refine (ENNReal.ofReal_le_ofReal (G.sum_le_lem_852 _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => ConvexMeasureNs826.matrix_le_lem_220 _) _)
    (G.convex_measure_eq_lem_4814.indicator _)]
  refine tsum_congr fun l => ?_
  simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, Int.ceil_le, sub_le_iff_le_add]
  split_ifs <;> simp

theorem convex_measure_eq_lem_522 : ConvexMeasureRingNs fun a : ℝ => G.suppSumProdDef ⌈a - 1 / 2⌉ where
  anti a b h := G.mono_eq_lem_60 (Int.ceil_mono (by linarith))
  left a := by
    refine le_antisymm (le_iInf₂ fun b hb => G.mono_eq_lem_60 (Int.ceil_mono (by linarith [hb.le]))) ?_
    obtain ⟨b, h₁, h₂⟩ := exists_between
      (show (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a by linarith [Int.ceil_lt_add_one (a - 1 / 2)])
    exact iInf₂_le_of_le b h₂ (G.mono_eq_lem_60 (Int.le_ceil_iff.2 (by linarith)))
  top := top_le_iff.1 (G.convex_measure_eq_lem_5078.ge.trans (iSup_le fun i => le_iSup_of_le (i + 1 / 2) (by simp)))
  bot := le_bot_iff.1 ((le_iInf fun i => iInf_le_of_le ((i : ℤ) + 1 / 2 : ℝ) (by simp)).trans G.integrable_eq_lem_238.le)
  integrable_eq_fld := G.integrable_eq_lem_236
  integrable_eq_fld_6 := by
    have rev : IntegrableOn (fun a : ℝ => -a * ConvexMeasureNs826.matrixLinearDef_900 (G.matrixLinearDef_60.suppSumProdDef ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * ConvexMeasureNs826.matrixLinearDef_900 (G.matrixLinearDef_60.suppSumProdDef ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.matrixLinearDef_60.integrable_eq_lem_236)
    have anti : Antitone fun a : ℝ => val (G.suppSumProdDef ⌈a - 1 / 2⌉) := fun a b h =>
      ConvexMeasureNs826.core_arithmetic_le_lem_1328 (G.mono_eq_lem_60 (Int.ceil_mono (by linarith)))
    refine rev.mono' (measurable_id.mul (measurable_const.sub anti.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [ConvexMeasureNs826.sum_mem_lem_2074, ConvexMeasureNs826.convex_measure_eq_lem_1920, sub_eq_of_eq_add' (ConvexMeasureNs826.tendsto_eventually_lem_20 (G.convex_measure_prop_lem_14 _)).symm, norm_mul,
      Real.norm_of_nonpos ha.le, Real.norm_of_nonneg (ConvexMeasureNs826.matrix_le_lem_220 _), sum_le_lem_582]
    refine mul_le_mul_of_nonneg_left (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (G.mono_le_lem_4 ?_)) (neg_nonneg.2 ha.le)
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem convex_measure_eq_lem_2550 : ConvexMeasureRingNs fun a : ℝ => G.core_arithmetic_le_lem_36 (-⌈a - 1 / 2⌉) := by simpa only [sum_le_lem_582] using G.matrixLinearDef_60.convex_measure_eq_lem_522
def convexMeasureDef_8 : M.F := G.convex_measure_eq_lem_522.convexMeasureDef_370
def w' : M.F := G.convex_measure_eq_lem_2550.convexMeasureDef_370
theorem convex_measure_eq_lem_3514 (a : ℝ) : G.convexMeasureDef_8.step a = G.suppSumProdDef ⌈a - 1 / 2⌉ := rfl
theorem convex_measure_eq_lem_2332 (a : ℝ) : G.w'.step a = G.core_arithmetic_le_lem_36 (-⌈a - 1 / 2⌉) := rfl

theorem convex_measure_ne_lem_58 : FilteredRingGrading.ConvexMeasureShiftNs G.convexMeasureDef_8 G.w' := by
  refine FilteredRingGrading.convex_measure_prop_lem_1336 ((Set.countable_range fun i : ℤ => (i : ℝ) + 1 / 2).dense_compl ℝ) fun a ha => ?_
  have ne : a - 1 / 2 ≠ ⌈a - 1 / 2⌉ := fun h => ha ⟨_, eq_add_of_sub_eq h |>.symm⟩
  have : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [(Int.le_ceil (a - 1 / 2)).lt_of_ne ne, Int.ceil_lt_add_one (a - 1 / 2)]
  rw [convex_measure_eq_lem_3514, convex_measure_eq_lem_2332, this, neg_neg]
  exact G.convex_measure_prop_lem_14 _

theorem convex_measure_iff_lem_22 (S : M.Sub Unit) : FilteredRingGrading.ConvexMeasureShiftNs2 G.convexMeasureDef_8 G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [convex_measure_iff_lem_192]
  constructor
  · intro h i
    refine le_antisymm ((G.convex_measure_ne_lem_58.convex_measure_mem_lem_288 h (i + 1 / 2)).trans_le ?_) (sup_le inf_le_left inf_le_left)
    rw [convex_measure_eq_lem_3514, add_sub_cancel_right, Int.ceil_intCast]
    refine sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => G.mono_le_lem_4 ?_)) _
    rw [neg_le, Int.le_ceil_iff]
    push_cast
    linarith [Set.mem_Ioi.1 hb]
  · refine fun h => (G.convex_measure_ne_lem_58.convex_measure_iff_lem_22 S).2 fun a _ => ?_
    refine le_antisymm ((h ⌈a - 1 / 2⌉).trans_le ?_) (sup_le inf_le_left inf_le_left)
    refine sup_le_sup_left (inf_le_inf_left S (G.mono_le_lem_4 ?_)) _
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem ConvexMeasureCalculusNs.convex_measure_le_lem_1252 {G : CoreArithmeticNs506 M} {n : ℕ} (h : G.ConvexMeasureCalculusNs n) {i : ℤ} (hi : n ≤ i) : G.suppSumProdDef i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (convex_measure_iff_lem_114.2 (h l (.inr (hi.trans hl)))).le)
theorem ConvexMeasureCalculusNs.convex_measure_le_lem_3440 {G : CoreArithmeticNs506 M} {n : ℕ} (h : G.ConvexMeasureCalculusNs n) {i : ℤ} (hi : i ≤ -n) : G.core_arithmetic_le_lem_36 i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (convex_measure_iff_lem_114.2 (h l (.inl (hl.trans_le hi)))).le)
theorem ConvexMeasureCalculusNs.convex_measure_eq_lem_6528 {G : CoreArithmeticNs506 M} {n : ℕ} (h : G.ConvexMeasureCalculusNs n) {i : ℤ} (hi : i ≤ -n) : G.suppSumProdDef i = ⊤ := by
  rw [← (G.convex_measure_prop_lem_14 i).sup_eq_top, h.convex_measure_le_lem_3440 hi, sup_bot_eq]

theorem ConvexMeasureCalculusNs.abs_lt_lem_104 {G : CoreArithmeticNs506 M} {n : ℕ} (h : G.ConvexMeasureCalculusNs n) (m : ℕ) : ConvexMeasureNs836 (((2 * m : ℕ) : ℝ≥0) • G.convexMeasureDef_8) (2 * m * n) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using ConvexMeasureNs836.mvpoly_poly_eq_lem_20
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.convexMeasureDef_8).step a = G.suppSumProdDef ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 (by positivity), convex_measure_eq_lem_3514]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k => by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]
    exact iff_of_eq (by push_cast; ring_nf)
  simp only [ConvexMeasureNs836, step]
  refine ⟨fun a => congrArg G.suppSumProdDef (eq_of_forall_ge_iff fun k => ?_), h.convex_measure_eq_lem_6528 ?_, h.convex_measure_le_lem_1252 ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]
    push_cast
    linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]
    push_cast
    linarith

section Chain
variable {A : Type*} [Ring A] {e : ℤ → A} (mul : ∀ i j, e i * e j = e (max i j))
include mul
private theorem convex_measure_le_lem_3982 (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1) else 0 := by
  rw [mul_sub, mul, mul]
  split_ifs with hl
  · rw [max_eq_right hl, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]

private theorem convex_measure_eq_lem_118 (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, convex_measure_le_lem_3982 mul, convex_measure_le_lem_3982 mul]
  split_ifs <;> first | omega | simp

private theorem mono_exists_lem_4 (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by simp [sub_mul, mul]
end Chain

private theorem matrix_exists_of_card_lem {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, IsSubmoduleAbsExistsPred2 (e i) = A i) ∧ ∀ i, IsSubmoduleAbsExistsPred2 (1 - e i) = C i := by
  choose e idem h_step_hyp_16514 imC using fun i => CoreArithmeticNs170.matrix_linear_eq_lem_374 (h i)
  refine ⟨e, fun i j => ?_, h_step_hyp_16514, imC⟩
  rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (convex_measure_iff_lem_86 (idem i)).1 ((h_step_hyp_16514 j).trans_le ((hA hij).trans (h_step_hyp_16514 i).ge))
  · have := (convex_measure_iff_lem_86 (IsIdempotentElem.one_sub (idem i))).1 ((imC j).trans_le ((hC hij).trans (imC i).ge))
    rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
    rw [max_eq_left hij, ← this]

private theorem convex_measure_le_of_tendsto_lem_40 {e : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282} (small : Tendsto (fun k => ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (e k))) atTop (𝓝 0))
    (i : ℤ) : IsSubmoduleAbsExistsPred2 (e i) ≤ ⨆ l ≥ i, IsSubmoduleAbsExistsPred2 (e l - e (l + 1)) := by
  refine ConvexMeasureNs826.core_arithmetic_le_of_tendsto_lem_6 small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hk ih =>
    refine ih.trans (sup_le le_sup_left ?_)
    have := convex_measure_iff_lem_110 (e k - e (k + 1)) (e (k + 1))
    rw [sub_add_cancel] at this
    exact this.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥ i) => IsSubmoduleAbsExistsPred2 (e l - e (l + 1))) k hk) _)

theorem convex_measure_eq_of_mono_lem_28 {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i, IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (ConvexMeasureNs826.matrixLinearDef_900 (A i) - ConvexMeasureNs826.matrixLinearDef_900 (A (i + 1)))) :
    ∃ G : CoreArithmeticNs506 M, (∀ i, G.suppSumProdDef i = A i) ∧ ∀ i, G.core_arithmetic_le_lem_36 i = C i := by
  obtain ⟨e, mul, h_step_hyp_16514, imC⟩ := matrix_exists_of_card_lem hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have h_eq_hyp_8416 := fun i => (convex_measure_eq_lem_118 mul i i).trans (ite_eq_left rfl)
  have h_step_hyp_37950 : ∀ i, ConvexMeasureNs826.matrixLinearDef_900 (IsSubmoduleAbsExistsPred2 (e i - e (i + 1))) = ConvexMeasureNs826.matrixLinearDef_900 (A i) - ConvexMeasureNs826.matrixLinearDef_900 (A (i + 1)) := fun i => by
    have := ConvexMeasureNs826.convex_measure_eq_lem_5170 (h_eq_hyp_8416 i) (idem (i + 1)) (mono_exists_lem_4 mul i)
      ((convex_measure_le_lem_3982 mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this
    rw [← h_step_hyp_16514 i, ← h_step_hyp_16514 (i + 1)]
    exact eq_sub_of_add_eq this.symm
  have le : ∀ i, A i ≤ ⨆ l ≥ i, IsSubmoduleAbsExistsPred2 (e l - e (l + 1)) := fun i => (h_step_hyp_16514 i).ge.trans <| convex_measure_le_of_tendsto_lem_40
    (by simpa only [bot, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, h_step_hyp_16514] using CoreArithmeticExtendNs4.tendsto_eq_lem_404 hA) i
  let G : CoreArithmeticNs506 M := ⟨fun i => e i - e (i + 1), h_eq_hyp_8416, fun i j hij => (convex_measure_eq_lem_118 mul i j).trans (ite_eq_right hij),
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l le_rfl))),
    by simpa only [h_step_hyp_37950] using sq⟩
  have ge : ∀ i, G.suppSumProdDef i = A i := fun i => le_antisymm (iSup₂_le fun l hl =>
    ((convex_measure_iff_lem_86 (idem i)).2 ((convex_measure_le_lem_3982 mul i l).trans (ite_eq_left hl))).trans (h_step_hyp_16514 i).le) (le i)
  refine ⟨G, ge, fun i => ConvexMeasureNs826.core_arithmetic_le_lem_3452 (iSup₂_le fun l hl => ?_) ?_⟩
  · refine ((convex_measure_iff_lem_86 (IsIdempotentElem.one_sub (idem i))).2 ?_).trans (imC i).le
    rw [sub_mul, one_mul, sub_eq_self]
    exact (convex_measure_le_lem_3982 mul i l).trans (ite_eq_right hl.not_ge)
  · linarith [ConvexMeasureNs826.tendsto_eventually_lem_20 (h i), ConvexMeasureNs826.tendsto_eventually_lem_20 (ge i ▸ G.convex_measure_prop_lem_14 i)]
end CoreArithmeticNs506

theorem convex_measure_eq_lem_7204 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : CoreArithmeticNs506 M,
    (∀ i : ℤ, G.suppSumProdDef i = n.step (i * δ)) ∧ (∀ i : ℤ, n.schemes_curves_eq_lem_2 {i * δ} = 0 → G.core_arithmetic_le_lem_36 i = n'.step (-(i * δ))) ∧
      ∀ S, FilteredRingGrading.ConvexMeasureShiftNs2 n n' S → ∀ i, Stab (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  obtain ⟨G, ge, lt⟩ := CoreArithmeticNs506.convex_measure_eq_of_mono_lem_28 (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i => h.convex_measure_mem_lem_280 _)
    (top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋
      (n.anti ((le_div_iff₀ hδ).1 (Int.floor_le _))))))
    (le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉
      (n.anti ((div_le_iff₀ hδ).1 (Int.le_ceil _)))).trans n.bot.le))
    (n.convex_measure_eq_lem_6446 hδ)
  refine ⟨G, ge, fun i hi => ConvexMeasureNs826.core_arithmetic_le_lem_3452 ?_ ?_, fun S hS => (G.convex_measure_iff_lem_192 S).2 fun i => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · linarith [ConvexMeasureNs826.tendsto_eventually_lem_20 (h.convex_measure_prop_lem_14 hi), ConvexMeasureNs826.tendsto_eventually_lem_20 (ge i ▸ G.convex_measure_prop_lem_14 i)]
  · rw [ge, lt]
    exact h.convex_measure_mem_lem_288 hS _
end PlacedTensorLiouville.MatrixLinearNs370
