import Proofs.MatrixLinear.WittSubspaceNs904MatrixDetSum
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart8
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmetic1578
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.WittSubspaceNs904

open CoreArithmeticNs3662 MatrixLinearNs86
open scoped Classical NNReal

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {X : Frame k F}

theorem matrix_linear_mem_lem_1842 (T : Finset (Place k F)) (y : Place k F) : matrix_linear_nonempty_lem_12 T y = if y ∈ T then 1 else 0 :=
  sum_mem_lem_34 T 1 y

theorem polynomial_rings_eq_lem_1690 (y : Place k F) (n : ℤ) : SchemesCurvesNs8.deg_ne_lem (Finsupp.single y n) = n := Finsupp.sum_single_index rfl

theorem combinatorics_graph_eq_lem_1238 {T : Finset (Place k F)} {y : Place k F} (h : y ∉ T) :
    matrix_linear_nonempty_lem_12 (insert y T) = Finsupp.single y 1 + matrix_linear_nonempty_lem_12 T := Finset.sum_insert h

variable [MatrixLinearNs232 k F]

theorem card_abs_le_lem_74 (T : Finset (Place k F)) : (matrix_linear_nonempty_lem_12 T).deg_ne_lem = T.card := by
  induction T using Finset.induction_on with
  | empty => simp [matrix_linear_nonempty_lem_12, SchemesCurvesNs8.deg_ne_lem]
  | insert y T h ih =>
    rw [combinatorics_graph_eq_lem_1238 h, SchemesCurvesNs8.witt_subspace_le_lem_1044, ih, polynomial_rings_eq_lem_1690, Finset.card_insert_of_notMem h]; push_cast; ring

theorem sum_le_lem_1482 {E E' : SchemesCurvesNs8 k F} (h : E ≤ E') : E.deg_ne_lem ≤ E'.deg_ne_lem := by
  have : 0 ≤ (E' - E).deg_ne_lem := Finset.sum_nonneg fun y _ => by simpa using h y
  rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258] at this
  omega

theorem matrix_linear_iff_lem_890 (cl : LinearRecurrenceNs64) {n : ℤ} {q : F} : q ∈ X.R n 0 ↔ ∀ y : Place k F, y.suppSumProdDef (-(n * X.K y)) q := by
  simp [artin_galois_iff_lem_136 cl]

theorem convex_measure_iff_lem_96 (cl : LinearRecurrenceNs64) {n : ℤ} {q : F} {T : Finset (Place k F)} :
    q ∈ X.R n (-matrix_linear_nonempty_lem_12 T) ↔ q ∈ X.R n 0 ∧ ∀ y ∈ T, PolynomialRingsNs2168 X n y q := by
  rw [artin_galois_iff_lem_136 cl, matrix_linear_iff_lem_890 cl]
  simp only [Finsupp.neg_apply, neg_neg, matrix_linear_mem_lem_1842]
  refine ⟨fun h => ⟨fun y => y.sum_mem_lem_1812 ?_ (h y), fun y hy => by simpa [hy, PolynomialRingsNs2168] using h y⟩, fun h y => ?_⟩
  · split_ifs <;> omega
  · split_ifs with hy
    · exact h.2 y hy
    · simpa using h.1 y

theorem matrix_linear_mem_lem_82 (cl : LinearRecurrenceNs64) {S : Set (Place k F)} {q : F} (h : q ∈ core_arithmetic_eq_lem_5498 X S) : q ∈ X.R 3 0 := by
  obtain ⟨-, T, -, hT⟩ := h
  exact ((convex_measure_iff_lem_96 cl).1 (hT ▸ Submodule.mem_span_singleton_self q)).1

theorem matrix_linear_ne_zero_lem_594 (cl : LinearRecurrenceNs64) {n : ℤ} {q : F} {y : Place k F} (hq : q ∈ X.R n 0) (h : ¬PolynomialRingsNs2168 X n y q) :
    q ≠ 0 ∧ y.nat_deg_exists_lem q = -(n * X.K y) := by
  have h0 : q ≠ 0 := fun e => h (Or.inl e)
  have h1 := (y.matrix_linear_iff_lem_570 h0).1 ((matrix_linear_iff_lem_890 cl).1 hq y)
  rw [PolynomialRingsNs2168, y.matrix_linear_iff_lem_570 h0] at h
  exact ⟨h0, by omega⟩

theorem matrix_linear_prop_lem_1342 (cl : LinearRecurrenceNs64) {n : ℤ} {q q' : F} {y : Place k F} (hq : q ∈ X.R n 0) (hq' : q' ∈ X.R n 0)
    (h : ¬PolynomialRingsNs2168 X n y q') : y.suppSumProdDef 0 (q / q') := by
  obtain ⟨h0, h1⟩ := matrix_linear_ne_zero_lem_594 cl hq' h
  rcases (matrix_linear_iff_lem_890 cl).1 hq y with rfl | h2
  · exact Or.inl (zero_div _)
  by_cases h3 : q = 0
  · exact Or.inl (by rw [h3, zero_div])
  · exact Or.inr (by rw [y.sum_prod_ne_zero_lem_10 cl.val_eq_lem_308 h3 h0]; omega)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1290 (cl : LinearRecurrenceNs64) {n : ℤ} {q : F} {y : Place k F} {c : k} (hc : c ≠ 0) :
    PolynomialRingsNs2168 X n y (c • q) ↔ PolynomialRingsNs2168 X n y q :=
  ⟨fun h => by simpa [hc, PolynomialRingsNs2168] using combinatorics_graph_prop_lem_968 cl c⁻¹ h, combinatorics_graph_prop_lem_968 cl c⟩

theorem val_eq_of_prime_spectrum_ideal_lem (cl : LinearRecurrenceNs64) {y : Place k F} (c : k) {f : F} (hf : y.suppSumProdDef 0 f) : y.val (c • f) = c * y.val f := by
  rw [Algebra.smul_def, y.artin_galois_mem_lem_24 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816 (y.artin_galois_eq_lem_1500 cl.val_fld_270 c) hf,
    y.val_iff_lem_102 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816]

theorem matrix_linear_iff_lem_24 (cl : LinearRecurrenceNs64) {y : Place k F} {f : F} (hf : y.suppSumProdDef 0 f) : y.val f = 0 ↔ y.suppSumProdDef 1 f :=
  ⟨fun h => by simpa [h] using y.matrix_linear_prop_lem_254 cl.val_fld_4816 hf,
    fun h => y.matrix_linear_eq_lem_226 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816 (by simpa using h)⟩

theorem polynomial_rings_iff_lem_258 (H : IsConvexMeasureNePred2) {n : ℤ} {q : F} (hq : q ∈ X.R n 0) (y : Place k F) :
    PolynomialRingsNs2168 X n y q ↔ coeff_eq_lem_6 X n y.polynomial_rings_exists_lem_18 y 0 q = 0 := by
  have hz := y.matrix_linear_exists_lem_1188 H.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_3306
  have h0 := (core_arithmetic_iff_lem_658 X H.trace.val_fld_4356 hz n 0 q).1 (by simpa using (matrix_linear_iff_lem_890 H.polynomial_rings_mem_of_has_deriv_deriv_lem).1 hq y)
  rw [PolynomialRingsNs2168, core_arithmetic_iff_lem_658 X H.trace.val_fld_4356 hz]
  refine ⟨fun h => h 0 one_pos, fun h l hl => ?_⟩
  rcases (Int.lt_add_one_iff.1 (by simpa using hl) : l ≤ 0).lt_or_eq with h1 | rfl
  exacts [h0 l h1, h]

theorem witt_subspace_eq_zero_lem (cl : LinearRecurrenceNs64) {n : ℤ} {q : F} (hq : q ∈ X.R n 0) (h0 : q ≠ 0) : ∃ E : SchemesCurvesNs8 k F,
    E = core_arithmetic_eq_lem_300 k q + n • X.K ∧ 0 ≤ E ∧ E.deg_ne_lem = n * (2 * genus k F - 2) ∧ (∀ y, E y = y.nat_deg_exists_lem q + n * X.K y) ∧
      ∀ y, y ∈ E.support ↔ PolynomialRingsNs2168 X n y q := by
  have h1 : ∀ y, (core_arithmetic_eq_lem_300 k q + n • X.K) y = y.nat_deg_exists_lem q + n * X.K y := fun y => by simp [supp_eq_lem cl.val_fld_6160 h0]
  have h2 := fun y : Place k F => (y.matrix_linear_iff_lem_570 h0).1 ((matrix_linear_iff_lem_890 cl).1 hq y)
  refine ⟨_, rfl, fun y => ?_, ?_, h1, fun y => ?_⟩
  · have := h2 y
    rw [h1, Finsupp.zero_apply]; omega
  · rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, cl.val_fld_6542 k F q h0, cl.val_fld_2456 k F X, zero_add]
  · have := h2 y
    rw [Finsupp.mem_support_iff, h1, PolynomialRingsNs2168, y.matrix_linear_iff_lem_570 h0]; omega

theorem card_supp_le_of_mvpoly_poly_lem_30 {E : SchemesCurvesNs8 k F} (h : 0 ≤ E) : (E.support.card : ℤ) ≤ E.deg_ne_lem := by
  rw [← card_abs_le_lem_74]
  refine sum_le_lem_1482 fun y => ?_
  have := h y
  rw [matrix_linear_mem_lem_1842]
  split_ifs with hy
  · have := Finsupp.mem_support_iff.1 hy
    simp only [Finsupp.zero_apply] at *; omega
  · exact this

theorem matrix_linear_exists_lem_512 (cl : LinearRecurrenceNs64) (n : ℤ) (E : SchemesCurvesNs8 k F) : ∃ (r : ℕ) (e : Fin r → F), IsSubmodulePropPred k e (X.R n E) :=
  haveI : FiniteDimensional k (X.R n E) := cl.val_fld_3990 k F _
  ⟨_, _, lin_indep_submodule_eq_lem_10 _⟩

end

theorem AbelianHeightsNs22.matrix_linear_ne_zero_lem_18 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : AbelianHeightsNs22 b ν W) {v : V} (core_arithmetic_eq_lem_15176 : v ∈ W) (h0 : v ≠ 0) : ν v ≠ 0 := by
  obtain ⟨r, e, rfl, h_step_hyp_2712⟩ := h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 core_arithmetic_eq_lem_15176
  rw [h_step_hyp_2712 a]
  intro h
  refine h0 (Finset.sum_eq_zero fun i _ => ?_)
  have : b (a i) ≤ 0 := h ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [(map_eq_zero b).1 (nonpos_iff_eq_zero.1 this), zero_smul]

theorem matrix_linear_le_lem_1980 (H : IsConvexMeasureNePred2) {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]
    {t : Ω} (ht : CoreArithmeticValuesNs L t) (hg : 2 ≤ genus Ω F) (C : AbelianHeightsStateNs L F t) {n : ℤ} (hn : 2 ≤ n) :
    0 ≤ submoduleDef_78 (C.ν n) (C.X.R n 0) := by
  obtain ⟨h1, h2, -⟩ := H.positivity L Ω F t ht hg C
  rw [(H.val_fld_3044 L Ω F t ht hg C).2.2 n hn]
  have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : 0 ≤ C.la := by unfold AbelianHeightsStateNs.matrixLinearDef_800 at h1; linarith
  have h5 : (0 : ℝ) ≤ n * (n - 1) / 2 := by nlinarith
  positivity

end Arithmetic2.ArtinGaloisNs214.WittSubspaceNs904
