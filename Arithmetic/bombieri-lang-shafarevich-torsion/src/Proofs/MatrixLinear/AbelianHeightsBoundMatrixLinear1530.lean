module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEq
public import Proofs.CoreArithmetic.AbelianHeightsAbs216
public import Proofs.MatrixLinear.AbelianHeightsSumEqZeroPart2
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRings348
public import Proofs.MatrixLinear.MatrixLinearNs88MatrixLinearEq
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearNs1168

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260 Arithmetic2.MatrixLinearNs88

abbrev matrixLinearDef_1530 (g : ℕ) := FractionRing (combinatoricsGraphDef_64 g)

abbrev matrixLinearDef_410 (g : ℕ) : Algebra (matrixLinearDef_1530 g) (CoreArithmeticStruct348 g) := (coreArithmeticDef_1292 g).toAlgebra

abbrev matrixLinearDef_1168 (g : ℕ) : Module (matrixLinearDef_1530 g) (CoreArithmeticStruct348 g) := (matrixLinearDef_410 g).toModule

abbrev matrixLinearDef_418 (g : ℕ) : SMul (matrixLinearDef_1530 g) (CoreArithmeticStruct348 g) := (matrixLinearDef_410 g).toSMul

attribute [local instance 2000] matrixLinearDef_410 matrixLinearDef_1168 matrixLinearDef_418

theorem matrix_linear_mem_lem_1486 (z : matrixLinearDef_1530 g) (x : CoreArithmeticStruct348 g) : z • x = coreArithmeticDef_1292 g z * x := rfl

theorem MatrixLinearNs1776.matrix_linear_mem_lem_1094 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]
    (T : MatrixLinearNs1776 g M c B) (b : B) : algebraMap B (CoreArithmeticStruct348 g) b ∈ matrixLinearDef_170 g := by
  obtain ⟨z, hz⟩ := T.mem_range b
  exact ⟨z, hz⟩

def submoduleProdDef_2 (M m : ℕ) : Set (CoreArithmeticStruct348 g) :=
  Set.range fun β : Fin m → CoreArithmeticNs3768 g M => ∏ j, coreArithmeticDef_2682 M (β j)

abbrev matrix_linear_eq_lem_7632 (M m : ℕ) : Submodule (matrixLinearDef_1530 g) (CoreArithmeticStruct348 g) :=
  Submodule.span (matrixLinearDef_1530 g) (submoduleProdDef_2 (g := g) M m)

theorem matrix_linear_prop_lem_226 {M n : ℕ} {r z : CoreArithmeticStruct348 g} (hr : r ∈ matrixLinearDef_170 g)
    (hz : z ∈ matrix_linear_eq_lem_7632 (g := g) M n) : r * z ∈ matrix_linear_eq_lem_7632 (g := g) M n := by
  obtain ⟨w, rfl⟩ := hr
  exact Submodule.smul_mem _ w hz

theorem MatrixLinearNs1776.matrix_linear_prop_lem_1278 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]
    (T : MatrixLinearNs1776 g M c B) {m : ℕ} {x : CoreArithmeticStruct348 g} (hx : x ∈ abs_exists_lem_108 B (coreArithmeticDef_2682 (g := g) M) m) :
    x ∈ matrix_linear_eq_lem_7632 (g := g) M m := by
  have hmul : ∀ (a : CoreArithmeticNs3768 g M) (n : ℕ) (z : CoreArithmeticStruct348 g), z ∈ matrix_linear_eq_lem_7632 (g := g) M n →
      coreArithmeticDef_2682 M a * z ∈ matrix_linear_eq_lem_7632 (g := g) M (n + 1) := by
    intro a n z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨β, rfl⟩ := hw
      exact Submodule.subset_span ⟨Fin.cons a β, by simp [Fin.prod_univ_succ]⟩
    | zero => simp
    | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [mul_add]; exact add_mem hu core_arithmetic_eq_lem_15176
    | smul r u _ hu => rw [matrix_linear_mem_lem_1486, mul_left_comm]; exact matrix_linear_prop_lem_226 ⟨r, rfl⟩ hu
  unfold abs_exists_lem_108 at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    have h1 := matrix_linear_prop_lem_226 (T.matrix_linear_mem_lem_1094 r)
      (Submodule.subset_span (⟨Fin.elim0, by simp⟩ : (1 : CoreArithmeticStruct348 g) ∈ submoduleProdDef_2 (g := g) M 0))
    rwa [mul_one] at h1
  | add u v i _ _ hu core_arithmetic_eq_lem_15176 => exact add_mem hu core_arithmetic_eq_lem_15176
  | mem_mul w hw i z _ hz =>
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨a, rfl⟩ := hw; exact hmul a i z hz
    | zero => simp
    | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [add_mul]; exact add_mem hu core_arithmetic_eq_lem_15176
    | smul r u _ hu =>
      rw [smul_mul_assoc, Algebra.smul_def]
      exact matrix_linear_prop_lem_226 (T.matrix_linear_mem_lem_1094 r) hu

theorem matrix_linear_prop_of_lin_indep_lem_14 {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {ι : Type} [Fintype ι]
    {v : ι → CoreArithmeticStruct348 g} (core_arithmetic_eq_lem_15176 : LinearIndependent (matrixLinearDef_1530 g) v)
    (hmem : ∀ i, v i ∈ matrix_linear_eq_lem_7632 (g := g) M m) : Fintype.card ι ≤ (m * M ^ 2) ^ g := by
  classical
  obtain ⟨b, h_le_hyp_6578, h_mem_hyp_2074, hb⟩ := exists_linearIndependent (matrixLinearDef_1530 g) (submoduleProdDef_2 (g := g) M m)
  have key : ∀ t : Finset (CoreArithmeticStruct348 g), (t : Set (CoreArithmeticStruct348 g)) ⊆ b → t.card ≤ (m * M ^ 2) ^ g := by
    intro t ht
    by_contra hlt
    choose β hβ using fun z : t => h_le_hyp_6578 (ht z.2)
    obtain ⟨q, hq, hrel⟩ := sum_prod_ne_zero_of_card_lem hM hm (by rw [Fintype.card_coe]; omega) β
    have h_sum_hyp_188 : ∑ z : t, algebraMap (combinatoricsGraphDef_64 g) (matrixLinearDef_1530 g) (q z) • (z : CoreArithmeticStruct348 g) = 0 := by
      have h := congrArg (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g)) hrel
      simp only [map_sum, map_mul, map_prod, map_zero, matrix_linear_eq_lem_3102] at h
      rw [← h]
      exact Finset.sum_congr rfl fun z _ => by rw [matrix_linear_mem_lem_1486, matrix_linear_eq_lem_13668, ← hβ z]; rfl
    have h0 := Fintype.linearIndependent_iff.1 (hb.comp (fun z : t => (⟨(z : CoreArithmeticStruct348 g), ht z.2⟩ : b))
      fun z z' h => Subtype.ext (congrArg Subtype.val h :)) _ h_sum_hyp_188
    exact hq (funext fun z => IsFractionRing.injective (combinatoricsGraphDef_64 g) (matrixLinearDef_1530 g) ((h0 z).trans (map_zero _).symm))
  have hfin : b.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((m * M ^ 2) ^ g + 1)
    have := key t ht
    omega
  have := hfin.fintype
  have h := linearIndependent_le_span' v core_arithmetic_eq_lem_15176 b (by rintro _ ⟨i, rfl⟩; rw [h_mem_hyp_2074]; exact hmem i)
  rw [Cardinal.mk_fintype, Nat.cast_le] at h
  exact h.trans (by simpa [Set.toFinset_card] using key b.toFinset (by simp))

theorem matrix_linear_eq_lem_4848 {M m : ℕ} {x : CoreArithmeticStruct348 g} (hx : x ∈ matrix_linear_eq_lem_7632 (g := g) M m) :
    ∃ q : combinatoricsGraphDef_64 g, q ≠ 0 ∧ ∃ F : combinatoricsGraphDef_514 g, MatrixLinearNs1168 m F ∧
      algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) F = injDef_124 g q * x := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨β, rfl⟩ := hw
    refine ⟨1, one_ne_zero, ∏ j, combinatoricsGraphDef_348 M (β j), ?_, by rw [map_one, one_mul, map_prod]; rfl⟩
    simpa using card_prod_mem_lem_42 Finset.univ _ fun j => matrix_linear_prop_lem_1334 M (β j)
  | zero => exact ⟨1, one_ne_zero, 0, matrix_linear_eq_lem_4442 m, by simp⟩
  | add u v _ _ hu core_arithmetic_eq_lem_15176 =>
    obtain ⟨q, hq, F, hF, h_mem_hyp_2596⟩ := hu
    obtain ⟨q', hq', F', hF', h_step_hyp_38258⟩ := core_arithmetic_eq_lem_15176
    refine ⟨q * q', mul_ne_zero hq hq', combinatoricsGraphDef_602 g q' * F + combinatoricsGraphDef_602 g q * F', ?_, ?_⟩
    · simpa using ((matrix_linear_eq_lem_7830 q').mul hF).add ((matrix_linear_eq_lem_7830 q).mul hF')
    · rw [map_add, map_mul, map_mul, h_mem_hyp_2596, h_step_hyp_38258, matrix_linear_eq_lem_3102, matrix_linear_eq_lem_3102, map_mul]
      ring
  | smul r u _ hu =>
    obtain ⟨q, hq, F, hF, h_mem_hyp_2596⟩ := hu
    obtain ⟨a, b, hb, hab⟩ := matrix_linear_ne_zero_lem_604 (g := g) ⟨r, rfl⟩
    refine ⟨b * q, mul_ne_zero hb hq, combinatoricsGraphDef_602 g a * F, by simpa using (matrix_linear_eq_lem_7830 a).mul hF, ?_⟩
    rw [map_mul, h_mem_hyp_2596, matrix_linear_eq_lem_3102, matrix_linear_mem_lem_1486, ← hab, map_mul]
    ring

section ArtinGaloisNs2148

variable {M c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]
  (P : SchemesCurvesNs168 B (CoreArithmeticNs3768 g M) g (coreArithmeticDef_2682 (g := g) M))
  (hd : ∀ j f, P.deriv j f = coreArithmeticDef_2636 j f) (hcov : P.val_fld_3646 = coreArithmeticDef_194 M)
  (hvol : P.volume = coreArithmeticDef_1162 g c)

include hcov hvol in
theorem matrix_linear_mem_lem_2328 (E : Fin g → CoreArithmeticNs3768 g M) (i j : Fin g) :
    P.mvpolyPolyMvpolyDef_354 E i j ∈ matrixLinearDef_170 g := by
  rw [SchemesCurvesNs168.mvpolyPolyMvpolyDef_354, hvol, hcov]
  refine mul_mem (mul_mem (natCast_mem _ c) (matrix_linear_ne_zero_lem_378 _)) (det_mem_of_matrix_lem_34 _ _ fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  · exact matrix_linear_ne_zero_lem_378 _

include hd in
theorem sum_eq_lem_280 (E : Fin g → CoreArithmeticNs3768 g M) (i : Fin g) (x : CoreArithmeticStruct348 g) :
    P.field E i x = ∑ j, P.mvpolyPolyMvpolyDef_354 E i j * coreArithmeticDef_2636 j x := by
  simp [SchemesCurvesNs168.field, hd]

include hd hcov hvol in
theorem matrix_linear_mem_lem_86 (E : Fin g → CoreArithmeticNs3768 g M) (i : Fin g) {x : CoreArithmeticStruct348 g}
    (hx : x ∈ matrixLinearDef_70 g) : P.field E i x ∈ matrixLinearDef_70 g := by
  rw [sum_eq_lem_280 P hd]
  exact sum_mem fun j _ => mul_mem (matrix_linear_mem_lem_1980 (matrix_linear_mem_lem_2328 P hcov hvol E i j)).1
    (matrix_linear_mem_lem_2656 j hx)

include hd in
theorem matrix_linear_eq_lem_6172 (E : Fin g → CoreArithmeticNs3768 g M) (i : Fin g) {r : CoreArithmeticStruct348 g} (hr : r ∈ matrixLinearDef_170 g)
    (x : CoreArithmeticStruct348 g) : P.field E i (r * x) = r * P.field E i x := by
  obtain ⟨z, rfl⟩ := hr
  have h0 : P.field E i (coreArithmeticDef_1292 g z) = 0 := by simp [sum_eq_lem_280 P hd, matrix_linear_eq_zero_lem_1042]
  rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]

include hd in
theorem sum_eq_lem_2590 (E : Fin g → CoreArithmeticNs3768 g M) (j : Fin g) (x : CoreArithmeticStruct348 g) :
    algebraMap B (CoreArithmeticStruct348 g) (P.minor E) * coreArithmeticDef_2636 j x = ∑ i, P.val_fld_3646 (E i) j * P.field E i x := by
  set A := Matrix.of fun i j => P.val_fld_3646 (E i) j with hA
  have key : ∀ k, ∑ i, P.val_fld_3646 (E i) j * P.mvpolyPolyMvpolyDef_354 E i k =
      P.volume * A.det * (1 : Matrix (Fin g) (Fin g) (CoreArithmeticStruct348 g)) k j := by
    intro k
    have h := congrFun (congrFun (Matrix.adjugate_mul A) k) j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [mul_assoc, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SchemesCurvesNs168.mvpolyPolyMvpolyDef_354, Matrix.adjugate_apply, hA, Matrix.of_apply]
    ring
  simp_rw [sum_eq_lem_280 P hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, key, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, P.matrix_det_eq_fld]
  rfl

def matrixLinearDef_446 (E : Fin g → CoreArithmeticNs3768 g M) (l : List (Fin g)) (x : CoreArithmeticStruct348 g) : CoreArithmeticStruct348 g :=
  l.foldr (fun i h => P.field E i h) x

theorem matrix_linear_eq_lem_1608 (E : Fin g → CoreArithmeticNs3768 g M) (l : List (Fin g)) (i : Fin g)
    (x : CoreArithmeticStruct348 g) : matrixLinearDef_446 P E (l ++ [i]) x = matrixLinearDef_446 P E l (P.field E i x) := by
  simp [matrixLinearDef_446, List.foldr_append]

theorem sum_mem_lem_1768 (E : Fin g → CoreArithmeticNs3768 g M) (l : List (Fin g)) {ι : Type} (s : Finset ι)
    (f : ι → CoreArithmeticStruct348 g) : matrixLinearDef_446 P E l (∑ k ∈ s, f k) = ∑ k ∈ s, matrixLinearDef_446 P E l (f k) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (P.field E i) ih).trans (map_sum _ _ _)

include hd in
theorem matrix_linear_eq_lem_364 (E : Fin g → CoreArithmeticNs3768 g M) (l : List (Fin g)) {r : CoreArithmeticStruct348 g}
    (hr : r ∈ matrixLinearDef_170 g) (x : CoreArithmeticStruct348 g) : matrixLinearDef_446 P E l (r * x) = r * matrixLinearDef_446 P E l x := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (P.field E i) ih).trans (matrix_linear_eq_lem_6172 P hd E i hr _)

include hd hcov hvol in
theorem matrix_linear_mem_lem_1650 (E : Fin g → CoreArithmeticNs3768 g M) (l : List (Fin g)) {x : CoreArithmeticStruct348 g}
    (hx : x ∈ matrixLinearDef_70 g) : matrixLinearDef_446 P E l x ∈ matrixLinearDef_70 g := by
  induction l with
  | nil => exact hx
  | cons i l ih => exact matrix_linear_mem_lem_86 P hd hcov hvol E i ih

include hd hcov hvol in
theorem matrix_linear_eq_zero_lem_736 {E : Fin g → CoreArithmeticNs3768 g M} (hμ : algebraMap B (CoreArithmeticStruct348 g) (P.minor E) ≠ 0)
    (h_step_hyp_44590 : algebraMap B (CoreArithmeticStruct348 g) (P.minor E) ∈ matrixLinearDef_170 g) {h : CoreArithmeticStruct348 g} (hh : h ∈ matrixLinearDef_70 g)
    (hV : ∀ l, matrixLinearDef_694 (matrixLinearDef_446 P E l h) = 0) (l : List (Fin g)) :
    matrixLinearDef_400 l h ∈ matrixLinearDef_70 g ∧ ∀ l', matrixLinearDef_694 (matrixLinearDef_446 P E l' (matrixLinearDef_400 l h)) = 0 := by
  induction l with
  | nil => exact ⟨hh, hV⟩
  | cons j l ih =>
    obtain ⟨hz, hW⟩ := ih
    refine ⟨matrix_linear_mem_lem_2656 j hz, fun l' => ?_⟩
    set μ := algebraMap B (CoreArithmeticStruct348 g) (P.minor E)
    have h_step_hyp_40776 : ∀ i, μ⁻¹ * P.val_fld_3646 (E i) j ∈ matrixLinearDef_170 g := fun i =>
      mul_mem (inv_mem h_step_hyp_44590) (by rw [hcov]; exact matrix_linear_ne_zero_lem_378 _)
    have hmem : ∀ i, matrixLinearDef_446 P E l' (P.field E i (matrixLinearDef_400 l h)) ∈ matrixLinearDef_70 g := fun i =>
      matrix_linear_mem_lem_1650 P hd hcov hvol E l' (matrix_linear_mem_lem_86 P hd hcov hvol E i hz)
    have matrix_linear_eq_lem_5150 : coreArithmeticDef_2636 j (matrixLinearDef_400 l h) = ∑ i, (μ⁻¹ * P.val_fld_3646 (E i) j) * P.field E i (matrixLinearDef_400 l h) := by
      rw [← inv_mul_cancel_left₀ hμ (coreArithmeticDef_2636 j _), sum_eq_lem_2590 P hd, Finset.mul_sum]
      simp_rw [mul_assoc]
    show matrixLinearDef_694 (matrixLinearDef_446 P E l' (coreArithmeticDef_2636 j (matrixLinearDef_400 l h))) = 0
    rw [matrix_linear_eq_lem_5150, sum_mem_lem_1768, Finset.sum_congr rfl fun i _ => matrix_linear_eq_lem_364 P hd E l' (h_step_hyp_40776 i) _,
      sum_mem_lem_1510 _ _ fun i _ => mul_mem (matrix_linear_mem_lem_1980 (h_step_hyp_40776 i)).1 (hmem i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [matrix_linear_eq_lem_5406 (matrix_linear_mem_lem_1980 (h_step_hyp_40776 i)).1 (hmem i), ← matrix_linear_eq_lem_1608, hW,
      mul_zero]

theorem matrix_linear_prop_lem_1534 (E : Fin g → CoreArithmeticNs3768 g M) (c₀ : CoreArithmeticNs3768 g M) {m : ℕ}
    {s : CoreArithmeticStruct348 g} (hs : s ∈ abs_exists_lem_108 B (coreArithmeticDef_2682 (g := g) M) m) (l : List (Fin g)) :
    coreArithmeticDef_2682 M c₀ ^ (m + 2 * l.length) * matrixLinearDef_446 P E l (s / coreArithmeticDef_2682 M c₀ ^ m) ∈
      abs_exists_lem_108 B (coreArithmeticDef_2682 (g := g) M) (m + 2 * l.length) := by
  have hy := core_arithmetic_ne_zero_lem_476 (g := g) M
  induction l with
  | nil =>
    show coreArithmeticDef_2682 M c₀ ^ (m + 2 * 0) * (s / coreArithmeticDef_2682 M c₀ ^ m) ∈ _
    rwa [mul_zero, add_zero, mul_div_cancel₀ s (pow_ne_zero _ (hy c₀))]
  | cons i l ih =>
    have h1 := P.matrix_linear_mem_lem_2180 hy E i c₀ ih
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (hy c₀))] at h1
    rwa [List.length_cons, show m + 2 * (l.length + 1) = m + 2 * l.length + 2 by ring]

include hd hcov hvol in
theorem matrix_linear_prop_lem_2420 {E : Fin g → CoreArithmeticNs3768 g M}
    (hμ : algebraMap B (CoreArithmeticStruct348 g) (P.minor E) ≠ 0) (h_step_hyp_44590 : algebraMap B (CoreArithmeticStruct348 g) (P.minor E) ∈ matrixLinearDef_170 g)
    {c₀ : CoreArithmeticNs3768 g M} (hc₀ : matrixSumMatrixDef_10 M c₀ ≠ 0) {m : ℕ} {s : CoreArithmeticStruct348 g} (hs : s ∈ matrix_linear_eq_lem_7632 (g := g) M m)
    (h : ∀ l, matrixLinearDef_694 (coreArithmeticDef_2682 M c₀ ^ (m + 2 * l.length) *
      matrixLinearDef_446 P E l (s / coreArithmeticDef_2682 M c₀ ^ m)) = 0) : s = 0 := by
  obtain ⟨q, hq, F, hF, hFs⟩ := matrix_linear_eq_lem_4848 hs
  set y₀ := coreArithmeticDef_2682 (g := g) M c₀ with hy₀
  have h_mem_hyp_4230 : y₀ ∈ matrixLinearDef_70 g := matrix_linear_mem_lem_2238 _
  have h_mem_hyp_4164 : y₀⁻¹ ∈ matrixLinearDef_70 g := ⟨1, combinatoricsGraphDef_348 M c₀, by rwa [core_arithmetic_eq_lem_15600],
    by rw [map_one]; exact inv_mul_cancel₀ (core_arithmetic_ne_zero_lem_476 M c₀)⟩
  have hfz : s / y₀ ^ m ∈ matrixLinearDef_70 g := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem ⟨F, combinatoricsGraphDef_602 g q, by rwa [core_arithmetic_eq_lem_11242], by rw [matrix_linear_eq_lem_3102, hFs, mul_comm]⟩
      (pow_mem h_mem_hyp_4164 m)
  have hV : ∀ l, matrixLinearDef_694 (matrixLinearDef_446 P E l (s / y₀ ^ m)) = 0 := fun l => by
    have h1 := h l
    rw [matrix_linear_eq_lem_5406 (pow_mem h_mem_hyp_4230 _) (matrix_linear_mem_lem_1650 P hd hcov hvol E l hfz), hy₀, coreArithmeticDef_2682,
      ← map_pow, matrix_linear_eq_lem_8442, map_pow, core_arithmetic_eq_lem_15600] at h1
    exact (mul_eq_zero.1 h1).resolve_left (matrix_linear_exists_lem_1458 (pow_ne_zero _ hc₀))
  have e : algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) F = (injDef_124 g q * y₀ ^ m) * (s / y₀ ^ m) := by
    rw [hFs, mul_assoc, mul_div_cancel₀ s (pow_ne_zero _ (core_arithmetic_ne_zero_lem_476 M c₀))]
  have hqz : injDef_124 g q ∈ matrixLinearDef_70 g := matrix_linear_mem_lem_2238 (combinatoricsGraphDef_602 g q)
  have hF0 : F = 0 := core_arithmetic_eq_zero_lem_176 hF fun l => by
    have h2 := matrix_linear_eq_zero_lem_28 (mul_mem hqz (pow_mem h_mem_hyp_4230 m)) hfz
      (fun l => (matrix_linear_eq_zero_lem_736 P hd hcov hvol hμ h_step_hyp_44590 hfz hV l).2 []) l
    rw [← e, matrix_linear_eq_lem_9198, matrix_linear_eq_lem_8442] at h2
    exact inj_eq_lem_94 (h2.trans (map_zero _).symm)
  rw [hF0, map_zero] at hFs
  exact (mul_eq_zero.1 hFs.symm).resolve_left (matrix_linear_exists_lem_1458 hq)

end ArtinGaloisNs2148

section Bound

variable {M c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)]

def MatrixLinearNs1776.matrixLinearDef_1136 (T : MatrixLinearNs1776 g M c B) : Subalgebra B (CoreArithmeticStruct348 g) where
  carrier := {x | x ∈ matrixLinearDef_70 g ∧ matrixLinearDef_694 x ∈ Set.range (algebraMap B (CoreArithmeticStruct348 g))}
  mul_mem' := by
    rintro x x' ⟨hx, b, hb⟩ ⟨hx', b', hb'⟩
    exact ⟨mul_mem hx hx', b * b', by rw [matrix_linear_eq_lem_5406 hx hx', map_mul, hb, hb']⟩
  add_mem' := by
    rintro x x' ⟨hx, b, hb⟩ ⟨hx', b', hb'⟩
    exact ⟨add_mem hx hx', b + b', by rw [matrix_linear_eq_lem_2438 hx hx', map_add, hb, hb']⟩
  algebraMap_mem' b := by
    obtain ⟨h1, h2⟩ := matrix_linear_mem_lem_1980 (T.matrix_linear_mem_lem_1094 b)
    exact ⟨h1, b, h2.symm⟩

theorem MatrixLinearNs1776.matrix_linear_prop_lem_2234 (T : MatrixLinearNs1776 g M c B) (n : ℕ) :
    abs_exists_lem_108 B (coreArithmeticDef_2682 (g := g) M) n ≤ Subalgebra.toSubmodule T.matrixLinearDef_1136 := by
  have hy : ∀ a, coreArithmeticDef_2682 (g := g) M a ∈ T.matrixLinearDef_1136 := fun a =>
    ⟨matrix_linear_mem_lem_2238 _, T.null a, by
      rw [coreArithmeticDef_2682, matrix_linear_eq_lem_8442, core_arithmetic_eq_lem_15600, T.prop_fld_788]⟩
  induction n with
  | zero => rw [abs_exists_lem_108, pow_zero, Submodule.one_le]; exact T.matrixLinearDef_1136.one_mem
  | succ n ih =>
    rw [abs_exists_lem_108, pow_succ', Submodule.mul_le]
    exact fun u hu v core_arithmetic_eq_lem_15176 => T.matrixLinearDef_1136.mul_mem
      ((Submodule.span_le (p := Subalgebra.toSubmodule T.matrixLinearDef_1136)).2 (Set.range_subset_iff.2 hy) hu) (ih core_arithmetic_eq_lem_15176)

theorem MatrixLinearNs1776.matrix_linear_prop_of_lin_indep_lem_18 (hM : 0 < M) (h2 : 2 ∣ M) (T : MatrixLinearNs1776 g M c B) {m : ℕ}
    {ι : Type} [Fintype ι] {v : ι → CoreArithmeticStruct348 g} (core_arithmetic_eq_lem_15176 : LinearIndependent B v)
    (hmem : ∀ i, v i ∈ abs_exists_lem_108 B (coreArithmeticDef_2682 (g := g) M) m) : LinearIndependent (matrixLinearDef_1530 g) v := by
  classical
  have : IsDomain B := T.injective.isDomain
  obtain ⟨P, hd, hcov, hvol, artin_galois_exists_of_submodule_matrix_lem⟩ := T.deriv_eq_lem_824 hM h2
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, T.null c₀ ≠ 0 := by
    by_contra hn
    push Not at hn
    have h1 := T.ideal_abs_eq_fld (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
    exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨a, -, rfl⟩; exact hn a)).symm.trans h1)
  obtain ⟨E, hE⟩ : ∃ E, T.minor E ≠ 0 := by
    by_contra hn
    push Not at hn
    exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact hn E)).symm.trans T.ideal_eq_fld)
  have hθ : matrixSumMatrixDef_10 M c₀ ≠ 0 := fun h0 => hc₀ (T.injective (by rw [T.prop_fld_788, h0, map_zero, map_zero]))
  have hμ : algebraMap B (CoreArithmeticStruct348 g) (P.minor E) ≠ 0 := by
    rw [artin_galois_exists_of_submodule_matrix_lem]
    exact fun h0 => hE (T.injective (h0.trans (map_zero _).symm))
  set y₀ := coreArithmeticDef_2682 (g := g) M c₀
  have zmodDef_48 : ∀ l i, y₀ ^ (m + 2 * l.length) * matrixLinearDef_446 P E l (v i / y₀ ^ m) ∈ T.matrixLinearDef_1136 :=
    fun l i => T.matrix_linear_prop_lem_2234 _ (matrix_linear_prop_lem_1534 P E c₀ (hmem i) l)
  have matrixLinearDef_1242 : ∀ z : ι → CoreArithmeticStruct348 g, (∀ i, z i ∈ matrixLinearDef_170 g) → ∀ l,
      matrixLinearDef_694 (y₀ ^ (m + 2 * l.length) * matrixLinearDef_446 P E l ((∑ i, z i * v i) / y₀ ^ m)) =
        ∑ i, z i * matrixLinearDef_694 (y₀ ^ (m + 2 * l.length) * matrixLinearDef_446 P E l (v i / y₀ ^ m)) := by
    intro z hz l
    have hz' := fun i => matrix_linear_mem_lem_1980 (hz i)
    rw [Finset.sum_div, sum_mem_lem_1768, Finset.mul_sum, Finset.sum_congr rfl fun i _ => by
      rw [mul_div_assoc, matrix_linear_eq_lem_364 P hd E l (hz i), mul_left_comm],
      sum_mem_lem_1510 _ _ fun i _ => mul_mem (hz' i).1 (zmodDef_48 l i).1]
    exact Finset.sum_congr rfl fun i _ => by rw [matrix_linear_eq_lem_5406 (hz' i).1 (zmodDef_48 l i).1, (hz' i).2]
  choose w hw using fun (l : List (Fin g)) (i : ι) => (zmodDef_48 l i).2
  rw [Fintype.linearIndependent_iff]
  intro a ha i₀
  by_contra hi₀
  obtain ⟨b, ⟨i₁, -, hb⟩, h_step_hyp_10906⟩ := sum_exists_of_inj_lem T.injective Finset.univ (fun i l => w l i)
    (fun i => coreArithmeticDef_1292 g (a i)) ⟨i₀, Finset.mem_univ _, (map_ne_zero _).2 hi₀⟩ fun l => by
      simp_rw [hw]
      rw [← matrixLinearDef_1242 _ (fun i => ⟨a i, rfl⟩) l, show ∑ i, coreArithmeticDef_1292 g (a i) * v i = 0 from ha, zero_div,
        show matrixLinearDef_446 P E l 0 = 0 by simpa using sum_mem_lem_1768 P E l (∅ : Finset (Fin 1)) fun _ => 0, mul_zero]
      simpa using matrix_linear_eq_lem_8442 (g := g) 0
  refine hb (Fintype.linearIndependent_iff.1 core_arithmetic_eq_lem_15176 b ?_ i₁)
  simp only [Algebra.smul_def]
  refine matrix_linear_prop_lem_2420 P hd hcov hvol hμ (T.matrix_linear_mem_lem_1094 _) hθ
    (sum_mem fun i _ => matrix_linear_prop_lem_226 (T.matrix_linear_mem_lem_1094 _) (T.matrix_linear_prop_lem_1278 (hmem i)))
    fun l => ?_
  rw [matrixLinearDef_1242 _ (fun i => T.matrix_linear_mem_lem_1094 _) l]
  simp_rw [← hw, ← map_mul, ← map_sum]
  rw [h_step_hyp_10906 l, map_zero]

end Bound

theorem MatrixLinearNs1776.matrix_linear_prop_lem_342 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : MatrixLinearNs1776 g M c B) {m : ℕ} (hm : 0 < m) :
    Module.rank B (abs_exists_lem_108 B (coreArithmeticDef_2682 (g := g) M) m) ≤ ((m * M ^ 2) ^ g : ℕ) := by
  have : Nontrivial B := ⟨⟨0, 1, fun h => zero_ne_one
    ((map_zero (algebraMap B (CoreArithmeticStruct348 g))).symm.trans ((congrArg _ h).trans (map_one _)))⟩⟩
  refine rank_le fun s hs => ?_
  have h := matrix_linear_prop_of_lin_indep_lem_14 hM hm (T.matrix_linear_prop_of_lin_indep_lem_18 hM h2
    (hs.map' (abs_exists_lem_108 B (coreArithmeticDef_2682 (g := g) M) m).subtype (Submodule.ker_subtype _)) fun i => i.1.2)
    fun i => T.matrix_linear_prop_lem_1278 i.1.2
  rwa [Fintype.card_coe] at h

end Arithmetic2.AbelianHeights
