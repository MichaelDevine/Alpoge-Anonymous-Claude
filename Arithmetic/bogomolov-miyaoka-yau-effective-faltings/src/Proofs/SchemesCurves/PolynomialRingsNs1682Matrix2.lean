import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace SchemesCurvesNs842

open Arithmetic2.V.SchemeSetting

variable {L K : Type} [Field L] [Field K] [Algebra L K]

variable (L) in
def matrixDef_2 (x : K) : Ω[K⁄L] := x⁻¹ • KaehlerDifferential.D L K x

lemma schemes_curves_eq_zero_lem_148 : matrixDef_2 L (1 : K) = 0 := by
  simp [matrixDef_2]

lemma schemes_curves_ne_zero_lem_154 : matrixDef_2 L (0 : K) = 0 := by
  simp [matrixDef_2]

lemma matrix_linear_ne_zero_lem_544 {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : matrixDef_2 L (a * b) = matrixDef_2 L a + matrixDef_2 L b := by
  simp only [matrixDef_2, Derivation.leibniz, smul_add, smul_smul, mul_inv]
  rw [show a⁻¹ * b⁻¹ * a = b⁻¹ by rw [mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ ha, mul_one],
    show a⁻¹ * b⁻¹ * b = a⁻¹ by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one], add_comm]

lemma matrix_linear_eq_of_matrix_det_lem_18 {a : K} (ha : a ≠ 0) : matrixDef_2 L a⁻¹ = -matrixDef_2 L a := by
  have h := matrix_linear_ne_zero_lem_544 (L := L) ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, schemes_curves_eq_zero_lem_148] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

lemma abs_ne_zero_lem_8 {a : K} (ha : a ≠ 0) (n : ℕ) : matrixDef_2 L (a ^ n) = (n : K) • matrixDef_2 L a := by
  induction n with
  | zero => simp [schemes_curves_eq_zero_lem_148]
  | succ n ih =>
    rw [pow_succ, matrix_linear_ne_zero_lem_544 (pow_ne_zero n ha) ha, ih, Nat.cast_succ, add_smul, one_smul]

lemma deriv_eq_lem_826 {a : K} (ha : a ≠ 0) (j : ℤ) : matrixDef_2 L (a ^ j) = (j : K) • matrixDef_2 L a := by
  rcases j with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    exact abs_ne_zero_lem_8 ha n
  · rw [zpow_negSucc, matrix_linear_eq_of_matrix_det_lem_18 (pow_ne_zero _ ha), abs_ne_zero_lem_8 ha, Int.cast_negSucc, neg_smul]

lemma val_exists_lem_180 {O : ValuationSubring K} {π y : K} (h : IsValExistsPred2 O π) (hy : y ≠ 0) :
    ∃ (j : ℤ) (w : K), O.valuation w = 1 ∧ matrixDef_2 L y = (j : K) • matrixDef_2 L π + matrixDef_2 L w := by
  obtain ⟨hu, hd⟩ := h
  have hπ : π ≠ 0 := hu.1
  obtain ⟨j, hj⟩ := hd y hy
  have h_val_ne_zero_hyp_6 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ
  have h_step_hyp_38302 : π ^ j ≠ 0 := zpow_ne_zero j hπ
  refine ⟨j, y * (π ^ j)⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv₀, map_zpow₀, hj, mul_inv_cancel₀ (zpow_ne_zero j h_val_ne_zero_hyp_6)]
  · have hw : y * (π ^ j)⁻¹ ≠ 0 := mul_ne_zero hy (inv_ne_zero h_step_hyp_38302)
    have hyw : y = π ^ j * (y * (π ^ j)⁻¹) := by
      rw [mul_left_comm, mul_inv_cancel₀ h_step_hyp_38302, mul_one]
    conv_lhs => rw [hyw]
    rw [matrix_linear_ne_zero_lem_544 h_step_hyp_38302 hw, deriv_eq_lem_826 hπ]

variable (L) in
def lam (n : ℕ) (v : Fin n → K) : ExteriorAlgebra K Ω[K⁄L] :=
  ExteriorAlgebra.ιMulti K n fun i => matrixDef_2 L (v i)

lemma schemes_curves_eq_lem_2924 (n : ℕ) (v : Fin (n + 1) → K) :
    lam L (n + 1) v = ExteriorAlgebra.ι K (matrixDef_2 L (v 0)) * lam L n (fun i => v i.succ) := by
  rw [lam, ExteriorAlgebra.ιMulti_succ_apply]
  rfl

lemma prod_eq_lem_166 (n : ℕ) (c : K) (y : Fin n → K) :
    (((c / ∏ i, y i) • wedgeD L n y : ⋀[K]^n Ω[K⁄L]) : ExteriorAlgebra K Ω[K⁄L]) =
      c • lam L n y := by
  rw [Submodule.coe_smul, wedgeD, exteriorPower.ιMulti_apply_coe, lam, div_eq_mul_inv,
    ← Finset.prod_inv_distrib, mul_smul]
  congr 1
  simp only [matrixDef_2]
  rw [AlternatingMap.map_smul_univ]

variable (L) in
def PolynomialRingsNs1658 (O O' : ValuationSubring K) (π : K) (n : ℕ) (x : ExteriorAlgebra K Ω[K⁄L]) : Prop :=
  ∃ (t t' : ℕ) (g : Fin t → K) (u : Fin t → Fin n → K) (g' : Fin t' → K)
    (u' : Fin t' → Fin (n + 1) → K), (∀ a, g a ∈ O' ∧ ∀ i, O.valuation (u a i) = 1) ∧
    (∀ a, g' a ∈ O' ∧ ∀ i, O.valuation (u' a i) = 1) ∧
    x = ∑ a, g a • (ExteriorAlgebra.ι K (matrixDef_2 L π) * lam L n (u a)) + ∑ a, g' a • lam L (n + 1) (u' a)

variable {O O' : ValuationSubring K} {π : K} {n : ℕ}

lemma convex_measure_le_lem_3750 : PolynomialRingsNs1658 L O O' π n 0 :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, by simp⟩

lemma convex_measure_le_lem_3572 {x y : ExteriorAlgebra K Ω[K⁄L]} (hx : PolynomialRingsNs1658 L O O' π n x) (hy : PolynomialRingsNs1658 L O O' π n y) :
    PolynomialRingsNs1658 L O O' π n (x + y) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  obtain ⟨s, s', f, v, f', v', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, rfl⟩ := hy
  refine ⟨t + s, t' + s', Fin.append g f, Fin.append u v, Fin.append g' f', Fin.append u' v',
    ?_, ?_, ?_⟩
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa using h1 a
    · simpa using linear_recurrence_eq_lem_486 a
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa using h2 a
    · simpa using linear_recurrence_eq_lem_500 a
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    abel

lemma schemes_curves_prop_lem_704 {c : K} (hc : c ∈ O') {x : ExteriorAlgebra K Ω[K⁄L]} (hx : PolynomialRingsNs1658 L O O' π n x) :
    PolynomialRingsNs1658 L O O' π n (c • x) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  refine ⟨t, t', fun a => c * g a, u, fun a => c * g' a, u',
    fun a => ⟨mul_mem hc (h1 a).1, (h1 a).2⟩, fun a => ⟨mul_mem hc (h2 a).1, (h2 a).2⟩, ?_⟩
  simp only [smul_add, Finset.smul_sum, smul_smul]

lemma sum_mem_lem_896 {ι : Type} (s : Finset ι) (x : ι → ExteriorAlgebra K Ω[K⁄L])
    (hx : ∀ a ∈ s, PolynomialRingsNs1658 L O O' π n (x a)) : PolynomialRingsNs1658 L O O' π n (∑ a ∈ s, x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convex_measure_le_lem_3750
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact convex_measure_le_lem_3572 (hx a (Finset.mem_insert_self a s))
      (ih fun b hb => hx b (Finset.mem_insert_of_mem hb))

lemma schemes_curves_prop_of_val_lem (h : IsValExistsPred2 O π) (y : K) (m : ℕ) (u : Fin m → K)
    (hu : ∀ i, O.valuation (u i) = 1) :
    PolynomialRingsNs1658 L O O' π m (ExteriorAlgebra.ι K (matrixDef_2 L y) * lam L m u) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [schemes_curves_ne_zero_lem_154] using (convex_measure_le_lem_3750 : PolynomialRingsNs1658 L O O' π m 0)
  obtain ⟨j, w, hw, hdl⟩ := val_exists_lem_180 (L := L) h hy
  refine ⟨1, 1, ![(j : K)], ![u], ![1], ![Fin.cons w u], ?_, ?_, ?_⟩
  · intro a
    fin_cases a
    exact ⟨intCast_mem O' j, hu⟩
  · intro a
    fin_cases a
    refine ⟨one_mem O', fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hw
    · simpa using hu i
  · rw [Fin.sum_univ_one, Fin.sum_univ_one, schemes_curves_eq_lem_2924]
    simp only [Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ, one_smul, hdl, map_add,
      map_smul, add_mul, smul_mul_assoc]

lemma schemes_curves_prop_of_val_lem_8 (h : IsValExistsPred2 O π) (y : K) (m : ℕ) (u : Fin m → K)
    (hu : ∀ i, O.valuation (u i) = 1) :
    PolynomialRingsNs1658 L O O' π (m + 1)
      (ExteriorAlgebra.ι K (matrixDef_2 L y) * (ExteriorAlgebra.ι K (matrixDef_2 L π) * lam L m u)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [schemes_curves_ne_zero_lem_154] using (convex_measure_le_lem_3750 : PolynomialRingsNs1658 L O O' π (m + 1) 0)
  obtain ⟨j, w, hw, hdl⟩ := val_exists_lem_180 (L := L) h hy
  refine ⟨1, 0, ![-1], ![Fin.cons w u], Fin.elim0, Fin.elim0, ?_, fun a => a.elim0, ?_⟩
  · intro a
    fin_cases a
    refine ⟨neg_mem (one_mem O'), fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hw
    · simpa using hu i
  · rw [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero, schemes_curves_eq_lem_2924]
    simp only [Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ, neg_smul, one_smul, hdl,
      map_add, map_smul, add_mul, smul_mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
      smul_zero, zero_add]
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := K) (matrixDef_2 L w) (matrixDef_2 L π)),
      neg_mul]

lemma convex_measure_eq_lem_6572 (h : IsValExistsPred2 O π) (y : K) {x : ExteriorAlgebra K Ω[K⁄L]}
    (hx : PolynomialRingsNs1658 L O O' π n x) : PolynomialRingsNs1658 L O O' π (n + 1) (ExteriorAlgebra.ι K (matrixDef_2 L y) * x) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine convex_measure_le_lem_3572 (sum_mem_lem_896 _ _ fun a _ => ?_) (sum_mem_lem_896 _ _ fun a _ => ?_)
  · rw [mul_smul_comm]
    exact schemes_curves_prop_lem_704 (h1 a).1 (schemes_curves_prop_of_val_lem_8 h y n (u a) (h1 a).2)
  · rw [mul_smul_comm]
    exact schemes_curves_prop_lem_704 (h2 a).1 (schemes_curves_prop_of_val_lem h y (n + 1) (u' a) (h2 a).2)

lemma schemes_curves_prop_of_abs_lem_2 (h : IsValExistsPred2 O π) : ∀ (p : ℕ) (y : Fin (p + 1) → K), PolynomialRingsNs1658 L O O' π p (lam L (p + 1) y)
  | 0, y => by
    rw [schemes_curves_eq_lem_2924]
    exact schemes_curves_prop_of_val_lem h (y 0) 0 _ (fun i => i.elim0)
  | p + 1, y => by
    rw [schemes_curves_eq_lem_2924]
    exact convex_measure_eq_lem_6572 h (y 0) (schemes_curves_prop_of_abs_lem_2 h p _)

end SchemesCurvesNs842

theorem SchemesCurvesNs842 : MatrixLinearNs30 := by
  intro L K _ _ _ p O O' π ω h diff_on_diff_exists_lem_8
  obtain ⟨t, c, y, hc, rfl⟩ := diff_on_diff_exists_lem_8
  have h_coeff_eq_hyp_48 : SchemesCurvesNs842.PolynomialRingsNs1658 L O O' π p
      ((sum_eq_lem_32 L (fun a => c a / ∏ i, y a i) y : ⋀[K]^(p + 1) Ω[K⁄L]) :
        ExteriorAlgebra K Ω[K⁄L]) := by
    simp only [sum_eq_lem_32, Submodule.coe_sum, SchemesCurvesNs842.prod_eq_lem_166]
    exact SchemesCurvesNs842.sum_mem_lem_896 _ _ fun a _ =>
      SchemesCurvesNs842.schemes_curves_prop_lem_704 (hc a) (SchemesCurvesNs842.schemes_curves_prop_of_abs_lem_2 h p (y a))
  obtain ⟨t, t', g, u, g', u', h1, h2, he⟩ := h_coeff_eq_hyp_48
  refine ⟨t, t', g, u, g', u', h1, h2, ?_⟩
  apply Subtype.ext
  rw [he]
  simp only [sum_eq_lem_32, Submodule.coe_add, Submodule.coe_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [show π * ∏ i, u a i = ∏ i, (Fin.cons π (u a) : Fin (p + 1) → K) i by
      rw [Fin.prod_cons], SchemesCurvesNs842.prod_eq_lem_166, SchemesCurvesNs842.schemes_curves_eq_lem_2924]
    simp only [Fin.cons_zero, Fin.cons_succ]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [SchemesCurvesNs842.prod_eq_lem_166]

end Arithmetic2.PolynomialRingsNs1682
