import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

section Degree

variable {L Ω Y Y' : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] (hA : DegStruct10) (ht : CoreArithmeticValuesNs L t)

include hA ht

theorem convex_measure_eq_zero_lem_854 : integrable_integral_eq_of_tendsto_lem (fun _ : ArtinGaloisDefsNs6 L t => (0 : ℝ)) = 0 := (hA.mean L Ω t ht).val_fld_2324.mvpoly_poly_eq_lem_20

theorem artin_galois_prop_lem_1338 (ν : ArtinGaloisDefsNs6 L t → Y → ℝ≥0) : submoduleDef_78 ν (⊥ : Submodule Ω Y) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω Y))) := by rw [finrank_bot]; infer_instance
  simp [submoduleDef_78, convex_measure_eq_lem_7024, matrix_linear_eq_zero_lem_146, convex_measure_eq_zero_lem_854 hA ht]

theorem submodule_deg_le_lem {ν : ArtinGaloisDefsNs6 L t → Y → ℝ≥0} {U U' : Submodule Ω Y} (h : MatrixLinearLocalNs ν U) (h' : U' ≤ U) : MatrixLinearLocalNs ν U' :=
  (hA.degree L Ω t ht Y Y Y).sub ν U U' h h'

theorem artin_galois_le_of_submodule_lem {ν : ArtinGaloisDefsNs6 L t → Y → ℝ≥0} {ν' : ArtinGaloisDefsNs6 L t → Y' → ℝ≥0} (f : Y →ₗ[Ω] Y') {U : Submodule Ω Y}
    (h : MatrixLinearLocalNs ν U) (h' : MatrixLinearLocalNs ν' (U.map f)) (hf : ∀ b, ∀ v ∈ U, ν' b (f v) ≤ ν b v) :
    submoduleDef_78 ν U ≤ submoduleDef_78 ν (U ⊓ LinearMap.ker f) + submoduleDef_78 ν' (U.map f) := by
  have := (hA.degree L Ω t ht Y Y' Y).map_le ν ν' f U (fun _ => 1) h h' (fun _ => one_pos)
    (by simp only [matrix_linear_eq_zero_lem_146]; exact matrix_linear_eq_zero_lem_1228) (by simpa using hf)
  simp only [matrix_linear_eq_zero_lem_146, convex_measure_eq_zero_lem_854 hA ht] at this
  linarith

theorem artin_galois_le_of_submodule_lem_6 {ν : ArtinGaloisDefsNs6 L t → Y → ℝ≥0} {ν' : ArtinGaloisDefsNs6 L t → Y' → ℝ≥0} (f : Y →ₗ[Ω] Y') {U : Submodule Ω Y}
    (h : MatrixLinearLocalNs ν U) (h' : MatrixLinearLocalNs ν' (U.map f)) (hf : ∀ b, ∀ v ∈ U, ν' b (f v) ≤ ν b v)
    (hi : ∀ v ∈ U, f v = 0 → v = 0) : submoduleDef_78 ν U ≤ submoduleDef_78 ν' (U.map f) := by
  have := artin_galois_le_of_submodule_lem hA ht f h h' hf
  rwa [(Submodule.eq_bot_iff (U ⊓ LinearMap.ker f)).mpr fun v core_arithmetic_eq_lem_15176 => hi v core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2, artin_galois_prop_lem_1338 hA ht, zero_add] at this

omit hA ht in
theorem PolynomialRingsNs10.nat_deg_exists_lem_2 {l : ArtinGaloisDefsNs6 L t → ℝ≥0} (h : PolynomialRingsNs10 l) (b : ArtinGaloisDefsNs6 L t) : 0 < l b := by
  obtain ⟨c, h0, e⟩ := h.1 b
  rw [← e]
  exact zero_lt_iff.mpr (by simpa using h0)

omit hA ht in
theorem core_arithmetic_le_lem_3728 {J : Type} [Fintype J] {l : J → ArtinGaloisDefsNs6 L t → ℝ≥0} (h : ∀ j, PolynomialRingsNs10 (l j)) {b : ArtinGaloisDefsNs6 L t} {z : J → Ω}
    {r : ℝ≥0} : prod_eq_lem_8 l b z ≤ r ↔ ∀ j, b.1 (z j) ≤ l j b * r := by
  simp only [prod_eq_lem_8, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  exact forall_congr' fun j => by rw [div_le_iff₀ ((h j).nat_deg_exists_lem_2 b), mul_comm]

end Degree

section CoreArithmeticNs2430

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64)

theorem polynomial_rings_eq_lem_1690 (P : Place Ω F) (n : ℤ) : SchemesCurvesNs8.deg_ne_lem (Finsupp.single P n) = n := by simp [SchemesCurvesNs8.deg_ne_lem]

theorem card_abs_sum_mem_lem_6 (Z : Finset (Place Ω F)) : SchemesCurvesNs8.deg_ne_lem (∑ P ∈ Z, Finsupp.single P 1 : SchemesCurvesNs8 Ω F) = Z.card := by
  induction Z using Finset.induction_on with
  | empty => simp [SchemesCurvesNs8.deg_ne_lem]
  | insert P Z h ih => rw [Finset.sum_insert h, SchemesCurvesNs8.witt_subspace_le_lem_1044, ih, polynomial_rings_eq_lem_1690, Finset.card_insert_of_notMem h]; omega

theorem artin_galois_ne_zero_lem_880 (n : ℕ) (D : SchemesCurvesNs8 Ω F) : (n • D).deg_ne_lem = n * D.deg_ne_lem := by
  rw [← SchemesCurvesNs8.matrix_linear_le_lem_708, natCast_zsmul]

include hC

theorem sum_prod_ne_zero_lem {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : core_arithmetic_eq_lem_300 Ω (a * b) = core_arithmetic_eq_lem_300 Ω a + core_arithmetic_eq_lem_300 Ω b := by
  ext P
  rw [Finsupp.add_apply, supp_eq_lem hC.val_fld_6160 (mul_ne_zero ha hb), supp_eq_lem hC.val_fld_6160 ha,
    supp_eq_lem hC.val_fld_6160 hb, hC.val_eq_lem_308 Ω F P a b ha hb]

theorem sum_prod_mem_lem_56 {ι : Type} (s : Finset ι) {a : ι → F} (ha : ∀ i ∈ s, a i ≠ 0) :
    core_arithmetic_eq_lem_300 Ω (∏ i ∈ s, a i) = ∑ i ∈ s, core_arithmetic_eq_lem_300 Ω (a i) := by
  induction s using Finset.induction_on with
  | empty => ext P; simp [supp_eq_lem hC.val_fld_6160, P.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308]
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, a j ≠ 0 := fun j hj => ha j (by simp [hj])
    rw [Finset.prod_insert hi, Finset.sum_insert hi, sum_prod_ne_zero_lem hC (ha i (by simp)) (Finset.prod_ne_zero_iff.mpr h'),
      ih h']

theorem artin_galois_eq_lem_2166 {E : SchemesCurvesNs8 Ω F} {a : F} (ha : a ∈ matrixDef_200 Ω E) (P : Place Ω F) : P.suppSumProdDef 0 (a * P.polynomial_rings_exists_lem_18 ^ E P) := by
  have h := P.matrix_linear_le_lem_176 hC.val_eq_lem_308 ((hC.val_fld_2362 Ω F E a).mp ha P) (m := E P) (b := P.polynomial_rings_exists_lem_18 ^ E P) (Or.inr (by
    rw [P.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 (P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306), P.matrix_linear_exists_lem_1188 hC.val_fld_3306, mul_one]))
  rwa [neg_add_cancel] at h

theorem artin_galois_eq_lem_2396 {E E' : SchemesCurvesNs8 Ω F} {a a' : F} (ha : a ∈ matrixDef_200 Ω E) (ha' : a' ∈ matrixDef_200 Ω E') (P : Place Ω F) :
    P.val (a * a' * P.polynomial_rings_exists_lem_18 ^ (E + E') P) = P.val (a * P.polynomial_rings_exists_lem_18 ^ E P) * P.val (a' * P.polynomial_rings_exists_lem_18 ^ E' P) := by
  rw [← P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (artin_galois_eq_lem_2166 hC ha P) (artin_galois_eq_lem_2166 hC ha' P), Finsupp.add_apply,
    zpow_add₀ (P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306), mul_mul_mul_comm]

theorem CutOutInWeight.card {L : Type} [Field L] [Algebra L Ω] {S : Finset F} {a : F} {Z : Finset (Place Ω F)} (h : CutOutInWeight L S a Z) :
    (Z.card : ℤ) = (val_iff_lem_160 Ω S).deg_ne_lem := by
  rw [← card_abs_sum_mem_lem_6, ← h.2.2, SchemesCurvesNs8.witt_subspace_le_lem_1044, hC.val_fld_6542 Ω F a h.1, zero_add]

end CoreArithmeticNs2430

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] {t : Ω} {x : K} {y : F} {B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ} [IsAlgClosed K]

theorem PolynomialRingsChainNs4.sum_eq_lem_42 (hB : ArtinGaloisStruct472 L t x B) {D D' E E' : ArtinGaloisNs28 K} (h : PolynomialRingsChainNs4 L Ω D D') (h' : PolynomialRingsChainNs4 L Ω E E') :
    sum_eq_lem_42 Ω y B D E = sum_eq_lem_42 Ω y B D' E' := by rw [MatrixLinearNs1896.sum_eq_lem_42, MatrixLinearNs1896.sum_eq_lem_42, h.both hB h']

theorem PolynomialRingsChainNs4.core_arithmetic_le_lem_14 (hB : ArtinGaloisStruct472 L t x B) {D D' : ArtinGaloisNs28 K} (h : PolynomialRingsChainNs4 L Ω D D') : core_arithmetic_le_lem_14 t y B D = core_arithmetic_le_lem_14 t y B D' := by
  rw [MatrixLinearNs1896.core_arithmetic_le_lem_14, MatrixLinearNs1896.core_arithmetic_le_lem_14, PolynomialRingsChainNs4.rfl.sum_eq_lem_42 hB h]

omit [IsAlgClosed K] in
theorem ArtinGaloisDegreeNs.statement_type_bridge {N N' : ArtinGaloisNs28 K} {ν : ArtinGaloisDefsNs6 L t → F → ℝ≥0} {U : Submodule Ω F} (h : ArtinGaloisDegreeNs (poly_eq_lem_2 F N) ν U)
    (e : CombinatoricsGraphNs772 L Ω N N') : ArtinGaloisDegreeNs (poly_eq_lem_2 F N') ν U :=
  ⟨h.1, fun b V hV φ hφ hn => by
    have := h.2 b V hV φ hφ hn
    simp only [poly_eq_lem_2, Set.mem_setOf_eq] at this ⊢
    rwa [← e V hV.over]⟩

theorem MatrixLinearProductsNs.statement_type_bridge (hB : ArtinGaloisStruct472 L t x B) {N N' : ArtinGaloisNs28 K} (h : MatrixLinearProductsNs L t y B N) (e : CombinatoricsGraphNs772 L Ω N' N) : MatrixLinearProductsNs L t y B N' :=
  ⟨h.1.congr e, h.2.trans_eq (PolynomialRingsChainNs4.rfl.sum_eq_lem_42 hB e.matrix_linear_prop_of_mvpoly_poly_lem_16).symm⟩

theorem Loc.polynomial_rings_eq_zero_lem_4 {E : ArtinGaloisNs28 K → SchemesCurvesNs8 Ω F} {l : ArtinGaloisNs28 K → Place Ω F → ArtinGaloisDefsNs6 L t → ℝ≥0} (h : Loc y B E l) {N A : ArtinGaloisNs28 K}
    (hN : PolynomialRingsNs30 L Ω F N) (hA : PolynomialRingsNs30 L Ω F A) (j : ℕ) :
    E (N + (j : ℚ) • A) = E N + j • E A ∧ l (N + (j : ℚ) • A) = l N * l A ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1, h2⟩ := h.add _ _ (N + ((j + 1 : ℕ) : ℚ) • A) (hN.add (hA.polynomial_rings_eq_zero_lem_4 j)) hA fun V _ => by
      congr 1; push_cast; module
    rw [h1, h2, ih.1, ih.2, succ_nsmul, pow_succ, add_assoc, mul_assoc]
    exact ⟨rfl, rfl⟩

end Arithmetic2.Parshin.MatrixLinearNs1896
