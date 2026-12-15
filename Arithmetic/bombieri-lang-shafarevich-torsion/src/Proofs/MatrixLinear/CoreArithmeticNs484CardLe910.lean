import Mathlib
import Proofs.MatrixLinear.AMatrixZmodMem
import Proofs.CoreArithmetic.CoreArithmeticNs484SumLt

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace CoreArithmeticNs1418.CoreArithmeticNs484
open Finset MatrixLinearNs2726 MatrixLinearNs2726.A Real
open scoped ContDiff

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : List (CoreArithmeticNs2252 ι)} {α D : ℕ}

theorem card_le_lem_910 {κ : Type} (hL : Chain2 α L) {F : κ → CoreArithmeticNs2252 ι} (hF : ∀ a, CoreArithmeticNs3798 (F a) ∧ ∀ j, matrix_eq_lem_36 j (F a) ∈ W (F a :: L) ^ α)
    (l : List κ) : Chain2 α (l.map F ++ L) := by
  induction l with
  | nil => exact hL
  | cons a l ih => exact ⟨ih, (hF a).1, fun j => core_arithmetic_prop_lem_12 (List.cons_subset_cons _ (List.subset_append_right ..)) ((hF a).2 j)⟩

omit [DecidableEq ι] in
theorem deriv_eq_of_diff_has_deriv_lem {u : CoreArithmeticNs2252 ι} {h : ℝ → ℝ} {q : ℝ} {x : ι → ℝ} (hu : DifferentiableAt ℝ u x) (hh : HasDerivAt h q (u x))
    (ξ : ι → ℝ) : fderiv ℝ (fun y => h (u y)) x ξ = q * fderiv ℝ u x ξ :=
  DFunLike.congr_fun (hh.comp_hasFDerivAt x hu.hasFDerivAt).fderiv ξ

omit [DecidableEq ι] in
theorem submodule_abs_eq_lem_22 (h : ∀ f ∈ L, ContDiff ℝ ω f) {f : CoreArithmeticNs2252 ι} (hf : f ∈ W L ^ D) : ContDiff ℝ ω f := by
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap c => exact contDiff_const
  | add x y i _ _ a b => exact a.add b
  | mem_mul m hm i x hx a =>
    refine ContDiff.mul ?_ a
    induction hm using Submodule.span_induction with
    | mem g hg =>
      obtain (rfl | ⟨i, rfl⟩) | hg := hg
      exacts [contDiff_const, contDiff_apply .., h g hg]
    | zero => exact contDiff_const
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.const_smul c

theorem matrix_linear_mem_of_has_deriv_lem {κ : Type} (hL : Chain2 α L ∧ ∀ f ∈ L, ContDiff ℝ ω f) {u q : κ → CoreArithmeticNs2252 ι} {h : ℝ → ℝ} (hu : ∀ a, u a ∈ W L ^ D)
    (hh : ∀ a x, HasDerivAt h (q a x) (u a x) ∧ ContDiffAt ℝ ω h (u a x)) (hq : ∀ a, q a ∈ W ((fun x => h (u a x)) :: L) ^ 2)
    (l : List κ) : Chain2 (2 + (D + α)) ((l.map fun a x => h (u a x)) ++ L) ∧
      ∀ f ∈ (l.map fun a x => h (u a x)) ++ L, ContDiff ℝ ω f := by
  have c := (matrix_linear_eq_lem_5176.1 ι L α 0).2.2.2.2.2.2.1 hL.1
  have matrix_linear_eq_lem_6810 : ∀ a, ContDiff ℝ ω fun x => h (u a x) := fun a =>
    contDiff_iff_contDiffAt.2 fun x => (hh a x).2.comp x (submodule_abs_eq_lem_22 hL.2 (hu a)).contDiffAt
  refine ⟨card_le_lem_910 (c.2.1 _ (by omega)) (fun a => ⟨fun k => (matrix_linear_eq_lem_6810 a).of_le le_top, fun j => ?_⟩) l, fun f hf => ?_⟩
  · have n := core_arithmetic_eq_lem_22208 c.1 (hu a)
    exact Set.mem_of_eq_of_mem (funext fun x => deriv_eq_of_diff_has_deriv_lem (CoreArithmeticNs3798.d n.1 x) (hh a x).1 _)
      (matrix_linear_mem_lem_20 (hq a) (core_arithmetic_prop_lem_12 (List.subset_cons_self ..) (n.2 j)))
  · rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
      exact matrix_linear_eq_lem_6810 a
    · exact hL.2 f hf

omit [Fintype ι] [DecidableEq ι] in
theorem abelianHeightsDef_260 {f : CoreArithmeticNs2252 ι} (h : f ∈ L) : f ∈ W L ^ 1 := (pow_one (W L)).ge (submodule_le_lem_226 h)
omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_mem_lem_2074 {κ : Type} [Fintype κ] (F : κ → CoreArithmeticNs2252 ι) (a : κ) : F a ∈ univ.toList.map F ++ L :=
  List.mem_append_left _ (List.mem_map_of_mem (mem_toList.2 (mem_univ a)))
omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_mem_lem_1922 {f : CoreArithmeticNs2252 ι} : -(f * f) ∈ W (f :: L) ^ 2 :=
  neg_mem (matrix_linear_mem_lem_20 (D := 1) (D' := 1) (abelianHeightsDef_260 List.mem_cons_self) (abelianHeightsDef_260 List.mem_cons_self))
end

theorem has_deriv_deriv_eq_lem_12 {s : ℝ} (h : s ≠ 0) : HasDerivAt (fun s : ℝ => s⁻¹) (-(s⁻¹ * s⁻¹)) s ∧ ContDiffAt ℝ ω (fun s : ℝ => s⁻¹) s :=
  ⟨(hasDerivAt_inv h).congr_deriv (by rw [sq, mul_inv]), contDiffAt_inv ℝ h⟩

def mvpolyPolyDef_720 (s : ℝ) : ℝ := 2 / π * arctan s

theorem abs_lt_lem_358 (s : ℝ) : |mvpolyPolyDef_720 s| < 1 := by
  rw [mvpolyPolyDef_720, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_one pi_pos]
  linarith [abs_lt.2 ⟨neg_pi_div_two_lt_arctan s, arctan_lt_pi_div_two s⟩]

theorem matrix_linear_eq_of_abs_lem_20 {u : ℝ} (h : |u| < 1) : mvpolyPolyDef_720 (tan (π / 2 * u)) = u := by
  rw [abs_lt] at h
  rw [mvpolyPolyDef_720, arctan_tan (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
  field_simp

theorem matrix_linear_eq_lem_7502 {s t : ℝ} (h : mvpolyPolyDef_720 s = mvpolyPolyDef_720 t) : s = t := arctan_injective (mul_left_cancel₀ (by positivity) h)

abbrev CoreArithmeticNs1322 (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
abbrev CoreArithmeticNs2664 (g : ℕ) := CoreArithmeticNs1322 g ⊕ CoreArithmeticNs1322 g
variable {g : ℕ}

def matrixDef_400 (p : CoreArithmeticNs1322 g) : CoreArithmeticNs2252 (CoreArithmeticNs2664 g) := fun t => mvpolyPolyDef_720 (t (.inl p))
def nu_2 (i j : Fin g) : CoreArithmeticNs2252 (CoreArithmeticNs2664 g) :=
  if h : i < j then fun t => mvpolyPolyDef_720 (t (.inr ⟨(i, j), h.le⟩)) else fun _ => if i = j then 1 else 0
def core_arithmetic_le_lem_14 (l : ℕ) : CoreArithmeticNs2252 (CoreArithmeticNs2664 g) :=
  if h : l < g then fun t => 2 + 2 * mvpolyPolyDef_720 (t (.inr ⟨(⟨l, h⟩, ⟨l, h⟩), le_rfl⟩)) else fun _ => 1
def complexAnalyticDef_42 (k : ℕ) : CoreArithmeticNs2252 (CoreArithmeticNs2664 g) := ∏ l ∈ range k, core_arithmetic_le_lem_14 l
def mvpoly_poly_det_exists_lem_2 (k : Fin g) : CoreArithmeticNs2252 (CoreArithmeticNs2664 g) := fun t => (complexAnalyticDef_42 (k + 1) t)⁻¹
def absDef_186 (i j : Fin g) : CoreArithmeticNs2252 (CoreArithmeticNs2664 g) := fun t => sumDef_444 (fun a b => nu_2 a b t) (fun k => mvpoly_poly_det_exists_lem_2 k t) i j
def coefficientNorm (g : ℕ) : List (CoreArithmeticNs2252 (CoreArithmeticNs2664 g)) := (univ.toList.map fun l t => (1 + t l * t l)⁻¹) ++ []
def ArtinGaloisNs94 (g : ℕ) : List (CoreArithmeticNs2252 (CoreArithmeticNs2664 g)) := (univ.toList.map fun l t => arctan (t l)) ++ coefficientNorm g
def ArtinGaloisNs1838 (g : ℕ) : List (CoreArithmeticNs2252 (CoreArithmeticNs2664 g)) := univ.toList.map mvpoly_poly_det_exists_lem_2 ++ ArtinGaloisNs94 g
def ConvexMeasureNs386 (g : ℕ) : List (CoreArithmeticNs2252 (CoreArithmeticNs2664 g)) := (univ.toList.map fun (p : CoreArithmeticNs1322 g) t => exp (-(2 * π) * absDef_186 p.1.1 p.1.2 t)) ++ ArtinGaloisNs1838 g

theorem matrix_linear_le_lem_274 (k : ℕ) (t : CoreArithmeticNs2664 g → ℝ) : complexAnalyticDef_42 (k + 1) t = complexAnalyticDef_42 k t * core_arithmetic_le_lem_14 k t := congrFun (prod_range_succ _ k) t

theorem matrix_linear_le_lem_2070 (l : ℕ) (t : CoreArithmeticNs2664 g → ℝ) : 0 < core_arithmetic_le_lem_14 l t ∧ core_arithmetic_le_lem_14 l t ≤ 4 := by
  unfold core_arithmetic_le_lem_14
  split_ifs with h
  · have := abs_lt.1 (abs_lt_lem_358 (t (.inr ⟨(⟨l, h⟩, ⟨l, h⟩), le_rfl⟩)))
    constructor <;> linarith [this.1, this.2]
  · norm_num

theorem abs_le_lem_782 (k : ℕ) (t : CoreArithmeticNs2664 g → ℝ) : 0 < complexAnalyticDef_42 k t := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [matrix_linear_le_lem_274]; exact mul_pos ih (matrix_linear_le_lem_2070 k t).1

theorem abs_le_lem_2116 {k n : ℕ} (h : k ≤ n) (hn : n ≤ g) (t : CoreArithmeticNs2664 g → ℝ) : complexAnalyticDef_42 n t ≤ 4 ^ g * complexAnalyticDef_42 k t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (abs_le_lem_782 k t).le)
  clear hn
  induction h with
  | refl => exact le_mul_of_one_le_left (abs_le_lem_782 k t).le (one_le_pow₀ (by norm_num))
  | step _ ih =>
    rw [matrix_linear_le_lem_274, pow_succ, mul_right_comm]
    exact mul_le_mul ih (matrix_linear_le_lem_2070 _ t).2 (matrix_linear_le_lem_2070 _ t).1.le (mul_pos (by positivity) (abs_le_lem_782 k t)).le

theorem core_arithmetic_eq_lem_25148 (t : CoreArithmeticNs2664 g → ℝ) : MatrixLinearNs1380 (4 ^ g) fun k => mvpoly_poly_det_exists_lem_2 k t :=
  ⟨fun _ => inv_pos.2 (abs_le_lem_782 _ t), fun i => (le_mul_inv_iff₀ (abs_le_lem_782 _ t)).2
    ((one_mul _).trans_le ((abs_le_lem_2116 (Nat.zero_le _) i.2 t).trans_eq (mul_one _))), fun _ i h =>
      (le_mul_inv_iff₀ (abs_le_lem_782 _ t)).2 ((inv_mul_le_iff₀ (abs_le_lem_782 _ t)).2
        ((abs_le_lem_2116 (Nat.succ_le_succ h) i.2 t).trans_eq (mul_comm _ _)))⟩

theorem convex_measure_mem_lem_26 {i j : Fin g} (h : j < i) : nu_2 i j = fun _ => 0 := by rw [nu_2, dif_neg h.not_gt, if_neg h.ne']

theorem threeSiteGhzOrWittVar (t : CoreArithmeticNs2664 g → ℝ) : CoreArithmeticNs466 fun a b => nu_2 a b t :=
  ⟨fun i => by simp [nu_2], fun _ _ h => by simp only [convex_measure_mem_lem_26 h], fun i j => by
    unfold nu_2
    split_ifs
    exacts [(abs_lt_lem_358 _).le, by simp, by simp]⟩

theorem submodule_mem_lem_370 (l : CoreArithmeticNs2664 g) : (fun t => mvpolyPolyDef_720 (t l)) ∈ W (ArtinGaloisNs94 g) ^ 1 :=
  Submodule.smul_mem _ (2 / π) (abelianHeightsDef_260 (matrix_linear_mem_lem_2074 (fun l (t : CoreArithmeticNs2664 g → ℝ) => arctan (t l)) l))

theorem convex_measure_eq_zero_lem_1016 (i j : Fin g) : nu_2 i j ∈ W (ArtinGaloisNs94 g) ^ 1 := by
  unfold nu_2
  by_cases h : i < j
  · rw [dif_pos h]; exact submodule_mem_lem_370 _
  · rw [dif_neg h]; exact matrix_linear_mem_lem_932 _

theorem artin_galois_mem_lem_332 (k : ℕ) : complexAnalyticDef_42 k ∈ W (ArtinGaloisNs94 g) ^ k := by
  induction k with
  | zero => exact matrix_linear_mem_lem_932 1
  | succ k ih =>
    rw [complexAnalyticDef_42, prod_range_succ]
    refine matrix_linear_mem_lem_20 ih ?_
    unfold core_arithmetic_le_lem_14
    split_ifs
    exacts [add_mem (matrix_linear_mem_lem_932 2) (Submodule.smul_mem _ (2 : ℝ) (submodule_mem_lem_370 _)), matrix_linear_mem_lem_932 1]

theorem sum_mem_lem_460 (i j : Fin g) : absDef_186 i j = ∑ k, mvpoly_poly_det_exists_lem_2 k * nu_2 k i * nu_2 k j := funext fun t => by simp [absDef_186, sumDef_444]

theorem matrix_linear_mem_lem_1608 (i j : Fin g) : absDef_186 i j ∈ W (ArtinGaloisNs1838 g) ^ 3 := by
  have h : ∀ a b, nu_2 a b ∈ W (ArtinGaloisNs1838 g) ^ 1 := fun a b => core_arithmetic_prop_lem_12 (List.subset_append_right _ (ArtinGaloisNs94 g)) (convex_measure_eq_zero_lem_1016 a b)
  have h' : ∀ k, mvpoly_poly_det_exists_lem_2 k ∈ W (ArtinGaloisNs1838 g) ^ 1 := fun k => abelianHeightsDef_260 (matrix_linear_mem_lem_2074 mvpoly_poly_det_exists_lem_2 k)
  rw [sum_mem_lem_460]
  exact sum_mem fun k _ => A.matrix_linear_mem_lem_20 (A.matrix_linear_mem_lem_20 (h' k) (h k i)) (h k j)

theorem matrix_linear_mem_lem_912 (g : ℕ) : Chain2 (g + 14) (ConvexMeasureNs386 g) ∧ ∀ f ∈ ConvexMeasureNs386 g, ContDiff ℝ ω f := by
  have co : ∀ (L : List (CoreArithmeticNs2252 (CoreArithmeticNs2664 g))) l, (fun t => t l) ∈ W L ^ 1 := fun L l => (pow_one (W L)).ge (matrix_linear_mem_of_submodule_matrix_lem_6 l)
  have c1 := matrix_linear_mem_of_has_deriv_lem (L := []) (α := 0) (D := 2) (u := fun l (t : CoreArithmeticNs2664 g → ℝ) => 1 + t l * t l) (h := fun s => s⁻¹)
    ⟨trivial, by simp⟩ (fun l => add_mem (matrix_linear_mem_lem_932 1) (A.matrix_linear_mem_lem_20 (co _ l) (co _ l)))
    (fun l t => has_deriv_deriv_eq_lem_12 (by nlinarith [mul_self_nonneg (t l)])) (fun _ => matrix_linear_mem_lem_1922) univ.toList
  have c2 := matrix_linear_mem_of_has_deriv_lem (L := coefficientNorm g) (q := fun l t => (1 + t l * t l)⁻¹) (h := arctan) c1 (co _)
    (fun l t => ⟨sq (t l) ▸ hasDerivAt_arctan' _, contDiff_arctan.contDiffAt⟩)
    (fun l => up one_le_two (abelianHeightsDef_260 (List.mem_cons_of_mem _ (matrix_linear_mem_lem_2074 (fun l (t : CoreArithmeticNs2664 g → ℝ) => (1 + t l * t l)⁻¹) l))))
    univ.toList
  have matrix_linear_eq_lem_12938 := matrix_linear_mem_of_has_deriv_lem (L := ArtinGaloisNs94 g) (D := g) (u := fun k : Fin g => complexAnalyticDef_42 (k + 1)) (h := fun s => s⁻¹) c2
    (fun k => up k.2 (artin_galois_mem_lem_332 _)) (fun _ t => has_deriv_deriv_eq_lem_12 (abs_le_lem_782 _ t).ne') (fun _ => matrix_linear_mem_lem_1922) univ.toList
  have combinatoricsGraphDef_634 := matrix_linear_mem_of_has_deriv_lem (L := ArtinGaloisNs1838 g) (u := fun (p : CoreArithmeticNs1322 g) t => -(2 * π) * absDef_186 p.1.1 p.1.2 t) (h := exp) matrix_linear_eq_lem_12938
    (fun p => Submodule.smul_mem _ (-(2 * π)) (matrix_linear_mem_lem_1608 _ _)) (fun _ _ => ⟨hasDerivAt_exp _, contDiff_exp.contDiffAt⟩)
    (fun _ => up one_le_two (abelianHeightsDef_260 List.mem_cons_self)) univ.toList
  exact ⟨((matrix_linear_eq_lem_5176.1 _ _ _ 0).2.2.2.2.2.2.1 combinatoricsGraphDef_634.1).2.1 _ (by omega), combinatoricsGraphDef_634.2⟩

theorem card_le_lem_406 (g : ℕ) : Fintype.card (CoreArithmeticNs1322 g) ≤ g * g := (Fintype.card_subtype_le _).trans_eq (by simp)

theorem matrix_linear_le_lem_108 (g : ℕ) : (ConvexMeasureNs386 g).length ≤ 5 * (g * g) + g := by
  have := card_le_lem_406 g
  simp only [ConvexMeasureNs386, ArtinGaloisNs1838, ArtinGaloisNs94, coefficientNorm, List.length_append, List.length_map, length_toList, card_univ, Fintype.card_sum,
    Fintype.card_fin, List.length_nil]
  omega

theorem matrix_linear_le_lem_2234 {D : ℕ} : W (ArtinGaloisNs94 g) ^ D ≤ W (ConvexMeasureNs386 g) ^ D :=
  core_arithmetic_prop_lem_12 fun _ h => List.mem_append_right _ (List.mem_append_right _ h)

theorem matrix_linear_eq_lem_11226 {t t' : CoreArithmeticNs2664 g → ℝ} (hx : ∀ p, matrixDef_400 p t = matrixDef_400 p t') (hy : ∀ i j, i ≤ j → absDef_186 i j t = absDef_186 i j t') : t = t' := by
  have h1 := fun i j hij => (core_arithmetic_eq_lem_20662 (threeSiteGhzOrWittVar t) (core_arithmetic_eq_lem_25148 t).pos (fun _ _ _ => rfl) i j hij).symm.trans
    (core_arithmetic_eq_lem_20662 (threeSiteGhzOrWittVar t') (core_arithmetic_eq_lem_25148 t').pos hy i j hij)
  have h2 : ∀ i, mvpoly_poly_det_exists_lem_2 i t = mvpoly_poly_det_exists_lem_2 i t' := fun i => by simpa only [(threeSiteGhzOrWittVar t).one, (threeSiteGhzOrWittVar t').one, mul_one] using h1 i i le_rfl
  have h3 : ∀ k ≤ g, complexAnalyticDef_42 k t = complexAnalyticDef_42 k t' := fun k hk => by
    cases k with
    | zero => rfl
    | succ k => exact inv_injective (h2 ⟨k, hk⟩)
  funext l
  rcases l with p | ⟨⟨i, j⟩, hij⟩
  · exact matrix_linear_eq_lem_7502 (hx p)
  rcases hij.eq_or_lt with e | l
  · obtain rfl : i = j := e
    have h4 := h3 (i + 1) i.2
    rw [matrix_linear_le_lem_274, matrix_linear_le_lem_274, h3 i i.2.le, mul_right_inj' (abs_le_lem_782 _ _).ne', core_arithmetic_le_lem_14, dif_pos i.2] at h4
    exact matrix_linear_eq_lem_7502 (by linarith)
  · have h4 := h1 i j hij
    rw [h2, mul_right_inj' ((core_arithmetic_eq_lem_25148 t').pos i).ne', nu_2, dif_pos (show i < j from l)] at h4
    exact matrix_linear_eq_lem_7502 h4

theorem matrix_linear_exists_of_abs_lem_20 {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : CoreArithmeticNs1322 g → ℝ) (hX : ∀ p, |X p| < 1)
    (n1 : ∀ i, ν i i = 1) (polynomial_rings_not_lem_24 : ∀ i j, i < j → |ν i j| ≤ 1 / 2) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i)
    (hη : ∀ i, 8 * η ≤ d i) (h : ∀ i j, i ≤ j → |IsSumLtPred Y i j - d i * ν i j| ≤ η) :
    ∃ t, (∀ p, matrixDef_400 p t = X p) ∧ (∀ i, mvpoly_poly_det_exists_lem_2 i t = IsSumLtPred Y i i) ∧ ∀ i j, i ≤ j → absDef_186 i j t = Y i j := by
  have w : ∀ i, d i - η ≤ IsSumLtPred Y i i ∧ IsSumLtPred Y i i ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1] at this
    constructor <;> linarith [this.1, this.2]
  have polynomial_rings_lt_lem_158 : ∀ i, 0 < IsSumLtPred Y i i := fun i => by linarith [(w i).1, hη i, d0 i]
  let D : ℕ → ℝ := fun k => k.casesOn 1 fun k => if h : k < g then IsSumLtPred Y ⟨k, h⟩ ⟨k, h⟩ else 1
  have D1 : ∀ i : Fin g, D (i + 1) = IsSumLtPred Y i i := fun i => dif_pos i.2
  have D2 : ∀ i : Fin g, 0 < D i ∧ D i < 4 * IsSumLtPred Y i i := by
    rintro ⟨_ | k, hk⟩
    · exact ⟨one_pos, show (1 : ℝ) < _ by linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]⟩
    · have hk' := Nat.lt_of_succ_lt hk
      rw [show D (⟨k + 1, hk⟩ : Fin g) = _ from D1 ⟨k, hk'⟩]
      exact ⟨polynomial_rings_lt_lem_158 _, by linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩]⟩
  let t : CoreArithmeticNs2664 g → ℝ := fun l => tan (π / 2 * l.elim X fun p =>
    if p.1.1 = p.1.2 then D p.1.1 / IsSumLtPred Y p.1.1 p.1.1 / 2 - 1 else IsSumLtPred Y p.1.1 p.1.2 / IsSumLtPred Y p.1.1 p.1.1)
  have r : ∀ i : Fin g, core_arithmetic_le_lem_14 i t = D i / IsSumLtPred Y i i := fun i => by
    have a := div_pos (D2 i).1 (polynomial_rings_lt_lem_158 i)
    have b := (div_lt_iff₀ (polynomial_rings_lt_lem_158 i)).2 (D2 i).2
    rw [core_arithmetic_le_lem_14, dif_pos i.2]
    simp only [t, Sum.elim_inr, if_true, Fin.eta]
    rw [matrix_linear_eq_of_abs_lem_20 (abs_lt.2 ⟨by linarith, by linarith⟩)]
    ring
  have e : ∀ k ≤ g, complexAnalyticDef_42 k t = (D k)⁻¹ := fun k hk => by
    induction k with
    | zero => exact inv_one.symm
    | succ k ih =>
      rw [matrix_linear_le_lem_274, ih (Nat.le_of_succ_le hk), r ⟨k, hk⟩, D1 ⟨k, hk⟩, div_eq_mul_inv, inv_mul_cancel_left₀ (D2 ⟨k, hk⟩).1.ne']
  have e1 : ∀ i, mvpoly_poly_det_exists_lem_2 i t = IsSumLtPred Y i i := fun i => by rw [mvpoly_poly_det_exists_lem_2, e _ i.2, inv_inv, D1]
  have e2 : ∀ i j, i ≤ j → nu_2 i j t = IsSumLtPred Y i j / IsSumLtPred Y i i := fun i j hij => by
    rcases hij.eq_or_lt with rfl | l
    · rw [div_self (polynomial_rings_lt_lem_158 i).ne']; exact (threeSiteGhzOrWittVar t).one i
    · rw [nu_2, dif_pos l]
      simp only [t, Sum.elim_inr, if_neg l.ne]
      refine matrix_linear_eq_of_abs_lem_20 ?_
      have a := abs_sub_abs_le_abs_sub (IsSumLtPred Y i j) (d i * ν i j)
      rw [abs_mul, abs_of_pos (d0 i)] at a
      rw [abs_div, abs_of_pos (polynomial_rings_lt_lem_158 i), div_lt_one (polynomial_rings_lt_lem_158 i)]
      linarith [h i j hij, (w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (polynomial_rings_not_lem_24 i j l) (d0 i).le]
  refine ⟨t, fun p => matrix_linear_eq_of_abs_lem_20 (hX p), e1, fun i j hij => ?_⟩
  rw [absDef_186, abs_sum_le_lem_76 (threeSiteGhzOrWittVar t), e1, e2 i j hij, mul_div_cancel₀ _ (polynomial_rings_lt_lem_158 i).ne', sum_mem_lem_712, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_Iio.1 hk).le
  rw [e1, e2 k i hk, e2 k j (hk.trans hij), mul_div_cancel₀ _ (polynomial_rings_lt_lem_158 k).ne', mul_div_assoc]

theorem deriv_abs_le_lem {t ξ : CoreArithmeticNs2664 g → ℝ} {Λ : ℝ} (h1 : ∀ i j, |fderiv ℝ (nu_2 i j) t ξ| ≤ Λ)
    (h2 : ∀ k : Fin g, |fderiv ℝ (complexAnalyticDef_42 (k + 1)) t ξ| ≤ Λ) (i j : Fin g) :
    |fderiv ℝ (absDef_186 i j) t ξ| ≤ g * (3 * ((4 ^ g * mvpoly_poly_det_exists_lem_2 i t) ^ 2 * Λ)) := by
  have polynomial_rings_prop_lem_664 : ∀ {f : CoreArithmeticNs2252 (CoreArithmeticNs2664 g)} {D}, f ∈ W (ConvexMeasureNs386 g) ^ D → DifferentiableAt ℝ f t := fun h =>
    ((submodule_abs_eq_lem_22 (matrix_linear_mem_lem_912 g).2 h).differentiable (by simp)) t
  have a := fun a b => polynomial_rings_prop_lem_664 (matrix_linear_le_lem_2234 (convex_measure_eq_zero_lem_1016 a b))
  have b := fun k => polynomial_rings_prop_lem_664 (abelianHeightsDef_260 (List.mem_append_right _ (matrix_linear_mem_lem_2074 mvpoly_poly_det_exists_lem_2 k)))
  have h_eq_hyp_4494 := (abs_nonneg _).trans (h1 i j)
  rw [sum_mem_lem_460, fderiv_sum fun k _ => ((b k).mul (a k i)).mul (a k j), ContinuousLinearMap.sum_apply]
  refine abs_sum_le_lem_106 _ (by positivity) fun k _ => ?_
  rcases le_or_gt k i with l | l
  · have e := deriv_eq_of_diff_has_deriv_lem (polynomial_rings_prop_lem_664 (matrix_linear_le_lem_2234 (artin_galois_mem_lem_332 (k + 1)))) (has_deriv_deriv_eq_lem_12 (abs_le_lem_782 (k + 1) t).ne').1 ξ
    change fderiv ℝ (mvpoly_poly_det_exists_lem_2 k) t ξ = -(mvpoly_poly_det_exists_lem_2 k t * mvpoly_poly_det_exists_lem_2 k t) * _ at e
    rw [fderiv_mul ((b k).mul (a k i)) (a k j), fderiv_mul (b k) (a k i)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.mul_apply, e]
    have g1 := (core_arithmetic_eq_lem_25148 t).le k i l
    have g2 := (core_arithmetic_eq_lem_25148 t).one i
    have matrixLinearDef_936 := (core_arithmetic_eq_lem_25148 t).pos k
    generalize 4 ^ g * mvpoly_poly_det_exists_lem_2 i t = A at g1 g2 ⊢
    have m : ∀ c u v, 0 ≤ c → c ≤ A ^ 2 → |u| ≤ 1 → |v| ≤ Λ → |c * u * v| ≤ A ^ 2 * Λ := fun c u v c0 hc hu core_arithmetic_eq_lem_15176 => by
      rw [abs_mul, abs_mul, abs_of_nonneg c0]
      exact mul_le_mul ((mul_le_of_le_one_right c0 hu).trans hc) core_arithmetic_eq_lem_15176 (abs_nonneg _) (sq_nonneg _)
    have m1 := abs_le.1 (m _ _ _ matrixLinearDef_936.le (by nlinarith) ((threeSiteGhzOrWittVar t).le k i) (h1 k j))
    have log_sum_prod_exists_lem := abs_le.1 (m _ _ _ matrixLinearDef_936.le (by nlinarith) ((threeSiteGhzOrWittVar t).le k j) (h1 k i))
    have abelian_heights_eq_lem_2914 := abs_le.1 (m (mvpoly_poly_det_exists_lem_2 k t * mvpoly_poly_det_exists_lem_2 k t) (nu_2 k i t * nu_2 k j t) _ (mul_self_nonneg _) (by nlinarith)
      ((abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) ((threeSiteGhzOrWittVar t).le k i)).trans ((threeSiteGhzOrWittVar t).le k j))) (h2 k))
    rw [abs_le]
    constructor <;> linarith [m1.1, m1.2, log_sum_prod_exists_lem.1, log_sum_prod_exists_lem.2, abelian_heights_eq_lem_2914.1, abelian_heights_eq_lem_2914.2]
  · rw [convex_measure_mem_lem_26 l, show mvpoly_poly_det_exists_lem_2 k * (fun _ => 0) * nu_2 k j = fun _ => 0 from funext fun _ => by simp]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, abs_zero]
    positivity

open Complex in
theorem exp_eq_lem_20 (u y : ℝ) : cexp (2 * π * I * (mvpolyPolyDef_720 u + y * I)) =
    ((1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ)) * ((1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ)) *
      (Real.exp (-(2 * π) * y) : ℝ) := by
  have h : cexp (2 * Real.arctan u * I) = (1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ) := by
    rw [mul_assoc, two_mul, Complex.exp_add, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan, ← sq u]
    conv_rhs => rw [← Real.sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)]
    push_cast; ring
  rw [← h, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, mvpolyPolyDef_720]
  generalize Real.arctan u = a
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  congr 1
  push_cast
  field_simp
  linear_combination (π * y) * I_sq

end CoreArithmeticNs1418.CoreArithmeticNs484
