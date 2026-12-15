module

public import Proofs.ConvexMeasure.ConvexMeasureNs878CoreArithmetic2466Part3

import Proofs.CombinatoricsGraph.MatrixLinearReductionNs2CombinatoricsGraphIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (move mvpoly_poly_eq_lem_14)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (convex_measure_eq_lem_5722)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearReductionNs2
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearReductionNs2 (combinatorics_graph_iff_lem_426)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearReductionNs2
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_of_disjoint_lem_66 supp_eq_of_zmod_lem)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

section Frames

omit [Fact p.Prime]

def wittSubspaceDef_454 (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : MatrixLinearNs806 p j :=
  let t : IsSubmoduleIffPred42 p j →ₗ[ZMod (p ^ (j + 1))] IsSubmoduleIffPred42 p j :=
    (Finsupp.lapply a).smulRight (convexMeasureDef_40 b) + (Finsupp.lapply c).smulRight (convexMeasureDef_40 d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt])
      (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩

theorem matrix_linear_eq_lem_2866 {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : IsSubmoduleIffPred42 p j) :
    (wittSubspaceDef_454 p j h).1 x = x + (x a • convexMeasureDef_40 b + x c • convexMeasureDef_40 d) := rfl

def matrixLinearDef_956 (p j a b : ℕ) : MatrixLinearNs806 p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩

theorem matrix_linear_exists_lem_1338 (a b l : ℕ) : (matrixLinearDef_956 p j a b).1 (convexMeasureDef_40 l) = convexMeasureDef_40 (Equiv.swap a b l) := by
  simp [matrixLinearDef_956]

def matrixLinearDef_408 (p j i : ℕ) : MatrixLinearNs806 p j :=
  wittSubspaceDef_454 p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)

def matrixLinearDef_762 (p j i : ℕ) : MatrixLinearNs806 p j :=
  wittSubspaceDef_454 p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)

def matrixLinearDef_1612 (p j i : ℕ) : MatrixLinearNs806 p j := matrixLinearDef_956 p j 0 (2 * i + 2) * matrixLinearDef_956 p j 1 (2 * i + 3)

theorem matrix_linear_ne_lem_118 (g h : MatrixLinearNs806 p j) (l : ℕ) : matrix_linear_exists_lem (g * h) l = g.1 (matrix_linear_exists_lem h l) := rfl

theorem matrix_linear_ne_lem_46 (i : ℕ) : matrix_linear_exists_lem (matrixLinearDef_408 p j i) (2 * i + 2) = convexMeasureDef_40 0 + convexMeasureDef_40 (2 * i + 2) ∧
    matrix_linear_exists_lem (matrixLinearDef_408 p j i) (2 * i + 3) = convexMeasureDef_40 1 + convexMeasureDef_40 (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → matrix_linear_exists_lem (matrixLinearDef_408 p j i) l = convexMeasureDef_40 l := by
  have a₁ : 2 + 2 * i ≠ 2 * i + 3 := by omega
  have a₂ : 2 * i + 3 ≠ 2 + 2 * i := by omega
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;>
    simp [matrix_linear_exists_lem, matrixLinearDef_408, matrix_linear_eq_lem_2866, Finsupp.single_apply, a₁, a₂, add_comm]
  rw [if_neg (by omega), if_neg h₂, add_zero]

theorem matrix_linear_ne_zero_lem_718 (i : ℕ) :
    matrix_linear_exists_lem (matrixLinearDef_762 p j i) 0 = convexMeasureDef_40 0 + convexMeasureDef_40 (2 * i + 2) ∧ matrix_linear_exists_lem (matrixLinearDef_762 p j i) 1 = convexMeasureDef_40 1 + convexMeasureDef_40 (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → matrix_linear_exists_lem (matrixLinearDef_762 p j i) l = convexMeasureDef_40 l := by
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;> simp [matrix_linear_exists_lem, matrixLinearDef_762, matrix_linear_eq_lem_2866, *]

theorem matrix_linear_ne_zero_lem_150 (i : ℕ) :
    matrix_linear_exists_lem (matrixLinearDef_1612 p j i) 0 = convexMeasureDef_40 (2 * i + 2) ∧ matrix_linear_exists_lem (matrixLinearDef_1612 p j i) 1 = convexMeasureDef_40 (2 * i + 3) ∧
    matrix_linear_exists_lem (matrixLinearDef_1612 p j i) (2 * i + 2) = convexMeasureDef_40 0 ∧ matrix_linear_exists_lem (matrixLinearDef_1612 p j i) (2 * i + 3) = convexMeasureDef_40 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → matrix_linear_exists_lem (matrixLinearDef_1612 p j i) l = convexMeasureDef_40 l := by
  refine ⟨?_, ?_, ?_, ?_, fun l h₁ h₂ h₃ h₄ => ?_⟩ <;>
    simp [matrixLinearDef_1612, matrix_linear_ne_lem_118, matrix_linear_exists_lem_1338, Equiv.swap_apply_def, *]

end Frames

theorem matrix_linear_eq_lem_8320 (g : MatrixLinearNs806 p j) (a : IsSubmoduleIffPred42 p j) : convex_measure_eq_lem_1760 (rho _ convexMeasureDef_470 g) (artinGaloisDef_1418 a) = artinGaloisDef_1418 (g.1 a) :=
  zmod_le_lem_22 convexMeasureDef_470 (prime_zmod_le_lem_6 p j) g a

def matrixLinearDef_534 (g : MatrixLinearNs806 p j) (a b : ℕ) : WittSubspaceNs122 := ⟨rho _ convexMeasureDef_470 g, IsPrimeIffPred4 p j a b⟩

private theorem combinatorics_graph_eq_lem_3612 (g : MatrixLinearNs806 p j) (a b : ℕ) :
    convex_measure_eq_lem_1760 (rho _ convexMeasureDef_470 g) (mvpoly_poly_eq_lem_28 (zmodDef_278 p j a) (zmodDef_278 p j b)) = mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g a)) (artinGaloisDef_1418 (matrix_linear_exists_lem g b)) := by
  simp only [matrix_linear_exists_lem, ← matrix_linear_eq_lem_8320]; rfl

theorem matrix_linear_ne_lem_56 (g : MatrixLinearNs806 p j) {a b : ℕ} (h : a ≠ b) :
    (matrixLinearDef_534 g a b).Is (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g a)) (artinGaloisDef_1418 (matrix_linear_exists_lem g b))) := by
  simpa [WittSubspaceNs122.move, WittSubspaceNs122.core_arithmetic_le_lem_6, matrixLinearDef_534, combinatorics_graph_eq_lem_3612] using
    CombinatoricsGraphNs104.convex_measure_eq_lem_5722 (prime_disjoint_ne_lem_2 (p := p) (j := j) h).is (rho _ convexMeasureDef_470 g)

theorem matrix_linear_eq_lem_11472 (g : MatrixLinearNs806 p j) {a b : ℕ} (h : a ≠ b) :
    (matrixLinearDef_534 g a b).mvpoly_poly_eq_lem_14 W = (convexMeasureDef_594 convexMeasureDef_470 g a).mvpoly_poly_eq_lem_14 W ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g b).mvpoly_poly_eq_lem_14 W := by
  simp only [WittSubspaceNs122.mvpoly_poly_eq_lem_14, matrixLinearDef_534, convexMeasureDef_594, IsPrimeIffPred4]
  rw [convex_measure_eq_of_disjoint_lem_66 (by simpa [prime_iff_lem_12 (p := p) (j := j)] using h)]
  exact W.convex_measure_eq_lem_4974 _ _ _

theorem matrix_linear_eq_lem_14012 (g : MatrixLinearNs806 p j) {a b : ℕ} (h : a ≠ b) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g a)) (artinGaloisDef_1418 (matrix_linear_exists_lem g b))) :=
  combinatorics_graph_eq_lem_3612 g a b ▸ (prime_disjoint_ne_lem_2 (p := p) (j := j) h).deriv_norm_eventually_lem.convex_measure_eq_lem_1760 (rho _ convexMeasureDef_470 g)

theorem matrix_linear_eq_lem_5982 (i : ℕ) : (matrixLinearDef_534 (matrixLinearDef_408 p j i) 0 1).mvpoly_poly_eq_lem_14 W = convexMeasureDef_128 W j (2 * i + 2) (2 * i + 3) := by
  have matrix_eq_zero_lem_168 := prime_disjoint_ne_lem_2 (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have hd : Disjoint (IsPrimeIffPred4 p j 0 1) (IsPrimeIffPred4 p j (2 * i + 2) (2 * i + 3)) :=
    disjoint_eq_lem_14 (by omega)
  have hR : Renaming (rho _ convexMeasureDef_470 (matrixLinearDef_408 p j i)).1
      (IsPrimeIffPred4 p j 0 1 ∪ IsPrimeIffPred4 p j (2 * i + 2) (2 * i + 3)) := by
    refine (supp_eq_of_zmod_lem convexMeasureDef_470 (prime_zmod_le_lem_6 p j) (s := {0, 1, 2 * i + 2, 2 * i + 3})
      fun l hl => ?_).mono ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact (matrix_linear_ne_lem_46 i).2.2 l (by omega) (by omega)
    · intro n hn
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hn
      obtain ⟨l, hl, rfl⟩ | ⟨l, ⟨k, hk, hl⟩, rfl⟩ := hn
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp [IsPrimeIffPred4, coreArithmeticDef_1968]
      · simp only [matrixLinearDef_408, matrix_linear_eq_lem_2866, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.single_apply, Finset.mem_insert,
          Finset.mem_singleton] at hk hl
        rcases hk with rfl | rfl | rfl | rfl <;> split_ifs at hl <;> simp_all [IsPrimeIffPred4, coreArithmeticDef_1968]
  simp only [WittSubspaceNs122.mvpoly_poly_eq_lem_14, matrixLinearDef_534]
  rw [matrix_eq_zero_lem_168.convex_measure_eq_of_disjoint_lem_68 hd]
  have sum_exists_of_lin_indep_lem : rho _ convexMeasureDef_470 (matrixLinearDef_408 p j i) • convexMeasureDef_424 W (IsPrimeIffPred4 p j 0 1 ∪ IsPrimeIffPred4 p j (2 * i + 2) (2 * i + 3)) =
      convexMeasureDef_424 W (IsPrimeIffPred4 p j 0 1 ∪ IsPrimeIffPred4 p j (2 * i + 2) (2 * i + 3)) :=
    (WittSubspaceNs122.convex_measure_eq_lem_6070 (B := ⟨_, _⟩) (B' := WittSubspaceNs122.core_arithmetic_le_lem_6 _) hR.convex_measure_eq_lem_6970.2).trans (one_smul _ _)
  rw [show ∀ (g : convexMeasureDef_312) (x y : W.M.F), g • (x ⊞₂ y) = g • x ⊞₂ g • y from W.convex_measure_eq_lem_4974, sum_exists_of_lin_indep_lem,
    convex_measure_eq_lem_5350 _ matrix_eq_zero_lem_168.is.core_arithmetic_eq_lem_236, convexMeasureDef_128, IsDisjointExistsPred8]
  congr 2
  rw [combinatorics_graph_eq_lem_3612, (matrix_linear_ne_lem_46 i).1, (matrix_linear_ne_lem_46 i).2.1]
  funext ω
  exact Prod.ext (by simp [zmod_eq_lem_1160]) (by simp [zmod_eq_lem_1160])

theorem matrix_linear_eq_lem_11112 (i : ℕ) : (matrixLinearDef_534 (matrixLinearDef_408 p j i) 0 1).Is (coreArithmeticDef_2466 p j 0 1) := by
  have := matrix_linear_ne_lem_56 (matrixLinearDef_408 p j i) (a := 0) (b := 1) zero_ne_one
  rwa [(matrix_linear_ne_lem_46 i).2.2 0 (by omega) (by omega), (matrix_linear_ne_lem_46 i).2.2 1 (by omega) (by omega)] at this

theorem combinatorics_graph_iff_lem_426 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : towerBound) :
    artinGaloisDef_50 q l x = artinGaloisDef_50 q l y ↔ x (val_iff_lem_8 q l) = y (val_iff_lem_8 q l) :=
  MatrixLinearReductionNs2.combinatorics_graph_iff_lem_426 hq

theorem matrix_linear_eq_lem_9986 {g : MatrixLinearNs806 p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : matrix_linear_exists_lem g m = convexMeasureDef_40 0)
    (h₁ : matrix_linear_exists_lem g m' = convexMeasureDef_40 1) (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → matrix_linear_exists_lem g l = convexMeasureDef_40 l) :
    (matrixLinearDef_534 g 0 1).polynomial_rings_iff_lem_290 = IsTensorLiouvilleLtPred (IsPrimeIffPred4 p j m m') := by
  obtain ⟨d, hd⟩ := (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).exists
  set σ := (rho _ convexMeasureDef_470 g).1.symm
  have h_step_hyp_27690 : ∀ n, (∀ l, coreArithmeticDef_1968 p j l ≠ n) → ∀ z, σ z n = z n := fun n hn z =>
    congrFun ((matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 (prime_zmod_le_lem_6 p j) hd).core_arithmetic_eq_lem_90.1 z) ⟨n, fun hm => by
      obtain ⟨l, _, e⟩ := Finset.mem_image.1 hm; exact hn l e⟩
  have IsSumEqZeroPred6 : ∀ {l l'}, matrix_linear_exists_lem g l = convexMeasureDef_40 l' → ∀ x y : towerBound,
      (σ x (coreArithmeticDef_1968 p j l) = σ y (coreArithmeticDef_1968 p j l) ↔ x (coreArithmeticDef_1968 p j l') = y (coreArithmeticDef_1968 p j l')) := fun {l l'} e x y => by
    rw [← combinatorics_graph_iff_lem_426 (prime_zmod_le_lem_6 p j), ← combinatorics_graph_iff_lem_426 (prime_zmod_le_lem_6 p j), ← convex_measure_eq_lem_748, ← convex_measure_eq_lem_748]
    have t := matrix_linear_eq_lem_8320 g (convexMeasureDef_40 l)
    rw [show g.1 (convexMeasureDef_40 l) = convexMeasureDef_40 l' from e] at t
    rw [zmodDef_278, zmodDef_278, ← t]; rfl
  have h_step_hyp_43286 : ∀ {a b n}, (∀ l, coreArithmeticDef_1968 p j l ≠ n) → n ∉ IsPrimeIffPred4 p j a b := fun hn => by
    simp [IsPrimeIffPred4, fun l => (hn l).symm]
  have out : ∀ {a b l}, coreArithmeticDef_1968 p j l ∉ IsPrimeIffPred4 p j a b ↔ l ≠ a ∧ l ≠ b := by simp [IsPrimeIffPred4, prime_iff_lem_12]
  ext x y
  constructor <;> intro e <;> funext ⟨n, hn⟩ <;>
    rcases em (∃ l, coreArithmeticDef_1968 p j l = n) with ⟨l, rfl⟩ | hl <;>
    try (push_neg at hl; simpa [matrixLinearDef_534, σ, h_step_hyp_27690 n hl] using congrFun e ⟨n, h_step_hyp_43286 hl⟩)
  · obtain ⟨la, lb⟩ := out.1 hn
    rcases eq_or_ne l 0 with rfl | convexMeasureDef_642
    · exact (IsSumEqZeroPred6 h₀ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l1
    · exact (IsSumEqZeroPred6 h₁ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (IsSumEqZeroPred6 (h l convexMeasureDef_642 l1 la lb) x y).1 (congrFun e ⟨_, out.2 ⟨convexMeasureDef_642, l1⟩⟩)
  · obtain ⟨convexMeasureDef_642, l1⟩ := out.1 hn
    rcases eq_or_ne l m with rfl | lm
    · exact (IsSumEqZeroPred6 h₀ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | h_step_hyp_27040
    · exact (IsSumEqZeroPred6 h₁ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (IsSumEqZeroPred6 (h l convexMeasureDef_642 l1 lm h_step_hyp_27040) x y).2 (congrFun e ⟨_, out.2 ⟨lm, h_step_hyp_27040⟩⟩)

omit [Fact p.Prime] in
theorem matrix_linear_eventually_of_zmod_lem (I : Finset CombinatoricsGraphNs16) :
    ∃ m, ∀ i ≥ m, Disjoint (IsPrimeIffPred4 p j (2 * i + 2) (2 * i + 3)) I := by
  have hE : ∀ l, convexMeasureDef_470 l = 2 * l := fun _ => rfl
  refine ⟨I.sup Prod.snd + 1, fun i hi => Finset.disjoint_left.2 fun n hn hI => ?_⟩
  have h₁ : n.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hI
  simp only [IsPrimeIffPred4, Finset.mem_union, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;> simp only [coreArithmeticDef_1968, val_iff_lem_8, hE] at h₁ <;> omega

theorem supp_mem_lem_8 (g : MatrixLinearNs806 p j) (a : ℕ) (θ : ℝ≥0) :
    ConvexMeasureNs86 W convexMeasureDef_470 g (Finsupp.single a (-(θ : ℝ))) = θ • (convexMeasureDef_594 convexMeasureDef_470 g a).mvpoly_poly_eq_lem_14 W := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [ConvexMeasureNs86, core_arithmetic_prop_lem_1546]
  · rw [ConvexMeasureNs86, Finsupp.support_single_ne_zero _ (by simpa using hθ)]
    simp [core_arithmetic_prop_lem_1546, core_arithmetic_eq_of_matrix_lem_476, Real.toNNReal_eq_zero.2 (by simp : -(θ : ℝ) ≤ 0)]

def sumDef_346 (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)

theorem matrix_linear_ne_lem_140 (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) :
    sumDef_346 s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [sumDef_346, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem matrix_linear_eq_lem_12558 {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) :
    sumDef_346 {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) := by
  simp [sumDef_346, Finset.sum_pair h]

abbrev IsMultiplicativeSpectrumPoint (g : MatrixLinearNs806 p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' s)

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_7228 {g g' : MatrixLinearNs806 p j} {a b a' b' : ℕ} (h : matrix_linear_exists_lem g a = matrix_linear_exists_lem g' a') (h' : matrix_linear_exists_lem g b = matrix_linear_exists_lem g' b') :
    IsMultiplicativeSpectrumPoint g {a, b} = IsMultiplicativeSpectrumPoint g' {a', b'} := by
  simp [IsMultiplicativeSpectrumPoint, Set.image_insert_eq, h, h']

omit [Fact p.Prime] in
theorem supp_iff_lem_4 (g : MatrixLinearNs806 p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : matrix_linear_exists_lem g l ∈ IsMultiplicativeSpectrumPoint g s :=
  Submodule.subset_span ⟨l, h, rfl⟩

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_6746 {g g' : MatrixLinearNs806 p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, matrix_linear_exists_lem g l ∈ IsMultiplicativeSpectrumPoint g' s')
    (h' : ∀ l ∈ s', matrix_linear_exists_lem g' l ∈ IsMultiplicativeSpectrumPoint g s) : IsMultiplicativeSpectrumPoint g s = IsMultiplicativeSpectrumPoint g' s' :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h l hl)
    (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h' l hl)

def MatrixLinearFramesNs (G : ConvexMeasureNs1340 W j) (g : MatrixLinearNs806 p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F :=
  closure {x | MatrixLinearNs606 G g (sumDef_346 s ϱ) x}

theorem MatrixLinearFramesNs.convex_measure_mem_lem_182 {G : ConvexMeasureNs1340 W j} {g : MatrixLinearNs806 p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F}
    (h : x ∈ MatrixLinearFramesNs G g s ϱ) : x ∈ IsAbsExistsPred384 G g :=
  closure_mono (fun y (hy : MatrixLinearNs606 G g (sumDef_346 s ϱ) y) => (⟨sumDef_346 s ϱ, hy⟩ : ∃ β, MatrixLinearNs606 G g β y)) h

theorem matrix_linear_mem_lem_1918 {G : ConvexMeasureNs1340 W j} {g : MatrixLinearNs806 p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : MatrixLinearNs606 G g β x) :
    x ∈ IsAbsExistsPred384 G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
  {g g' : MatrixLinearNs806 p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}

include h hG

theorem matrix_linear_mem_lem_2004 (e : IsMultiplicativeSpectrumPoint g s = IsMultiplicativeSpectrumPoint g' s') (hx : MatrixLinearNs606 G g (sumDef_346 s ϱ) x) : MatrixLinearNs606 G g' (sumDef_346 s' ϱ) x :=
  hx.congr h hG (matrix_linear_eq_of_submodule_zmod_lem_4 h hG g g' s s' e ϱ _ _ (matrix_linear_ne_lem_140 s ϱ) (matrix_linear_ne_lem_140 s' ϱ))

theorem MatrixLinearFramesNs.coreArithmeticDef_62 (e : IsMultiplicativeSpectrumPoint g s = IsMultiplicativeSpectrumPoint g' s') (hx : x ∈ MatrixLinearFramesNs G g s ϱ) : x ∈ MatrixLinearFramesNs G g' s' ϱ :=
  closure_mono (fun _ hy => matrix_linear_mem_lem_2004 h hG e hy) hx

theorem MatrixLinearFramesNs.move (hx : x ∈ MatrixLinearFramesNs G g s ϱ) (g' : MatrixLinearNs806 p j) : rho _ convexMeasureDef_470 g' • x ∈ MatrixLinearFramesNs G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul W.M.F (rho _ convexMeasureDef_470 g')).continuous hx fun y hy =>
    hy.move h hG g'

theorem MatrixLinearFramesNs.box (hd : Disjoint s s') (hx : x ∈ MatrixLinearFramesNs G g s ϱ) (hy : y ∈ MatrixLinearFramesNs G g s' ϱ) :
    x ⊞₂ y ∈ MatrixLinearFramesNs G g (s ∪ s') ϱ := by
  rw [MatrixLinearFramesNs, show sumDef_346 (s ∪ s') ϱ = sumDef_346 s ϱ + sumDef_346 s' ϱ by simp [sumDef_346, Finset.sum_union hd]]
  exact map_mem_closure₂ convex_measure_le_of_cont_lem_2 hx hy fun a ha b hb => ha.box h hG hb

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
