import Proofs.MatrixLinear.WittSubspaceNs1056SubmodulePrime10

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 (wittSubspaceDef_772 IsCardLePred44 absDef_218 absDef_384 wittSubspaceDef_242)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (mvpolyPolyDef_18)

namespace MatrixLinearNs1726

theorem matrix_linear_mem_of_mvpoly_poly_lem_12 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K] (f : MvPolynomial (CoreArithmeticNs2806 r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K f ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine supp_iff_lem_50.2 fun b hb => ?_
  rw [supp_iff_lem_32.1 (witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (fun _ => Nat.succ_pos m) (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem matrix_linear_mem_of_mvpoly_poly_lem_20 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K] {S : Submodule K (CoreArithmeticNs16 K (matrixLinearDef_134 r m))}
    {x f : MvPolynomial (CoreArithmeticNs2806 r) K} {n : ℕ} (hx : IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K x ∈ S) (hf : f.totalDegree ≤ n) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (x * f) ∈ S * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (matrix_linear_mem_of_mvpoly_poly_lem_12 f hf)

theorem tot_deg_le_of_mvpoly_poly_lem_112 {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ} (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem witt_subspace_le_lem_780 (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    mvpolyPolyAbsDef_62 q s l m κ 1 = 8 * absDef_384 q s l m κ ∧ 24 * absDef_384 q s l m κ ≤ IsCardLePred44 1 q r s l m κ / 2 := by
  refine ⟨by simp [mvpolyPolyAbsDef_62, absDef_218], ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold IsCardLePred44
  simp only [absDef_218]
  set T := wittSubspaceDef_242 q m + WittSubspaceNs82.wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m
  set S := absDef_384 q s l m κ
  calc 24 * S * 2 ≤ 1 * (100 * (T + 64 * S)) := by omega
    _ ≤ q * r ^ 4 * (100 * (T + 64 * S)) := Nat.mul_le_mul_right _ hqr
    _ = _ := by ring

end MatrixLinearNs1726

open MatrixLinearNs1726 in
theorem matrix_linear_eq_lem_8318 : MatrixLinearNs1726 := by
  intro core_arithmetic_eq_lem_21646 h_le_hyp_4022 q s l m κ r k hq hr hk p _ _ g₀ θ s₀ n₀ M hM h δ h0 hh hδ
  obtain ⟨hG, hN⟩ := witt_subspace_le_lem_780 q s l m κ r hq hr
  set AlgClosureLoc6 := MatrixLinearNs370.AlgClosureLoc6 p
  set absAbsDef_14 := wittSubspaceDef_772 q s l m with h_supp_mem_hyp_66
  set B := absDef_384 q s l m κ with hB
  set G := mvpolyPolyAbsDef_62 q s l m κ 1
  set N := IsCardLePred44 1 q r s l m κ / 2
  set c := mvpolyPolyDef_18 p AlgClosureLoc6 m M
  have hc : c ≠ 0 := (hM.map (mvpolyPolyDef_18 p AlgClosureLoc6 m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := h_le_hyp_4022 AlgClosureLoc6 r h δ G c h0 hh hc
  set a := (X CoreArithmeticNs2806.coreArithmeticDef_472 : MvPolynomial (CoreArithmeticNs2806 r) AlgClosureLoc6)
  set u := (C c⁻¹ ^ G : MvPolynomial (CoreArithmeticNs2806 r) AlgClosureLoc6) with hu
  have hu1 : u * C c ^ G = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : a ^ (absAbsDef_14 + δ) = a ^ absAbsDef_14 * aeval ![a, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h * (u * Q₁) + a ^ G * (u * a ^ absAbsDef_14 * Q₂) +
      (X CoreArithmeticNs2806.wittSubspaceDef_140 * a + X CoreArithmeticNs2806.wittSubspaceDef_288 * X CoreArithmeticNs2806.mvpolyPolyDerivDef - C c) * (u * a ^ absAbsDef_14 * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ absAbsDef_14) * hE - (a ^ δ * a ^ absAbsDef_14) * hu1
  have hB1 : absAbsDef_14 + κ + 1 ≤ B := by rw [h_supp_mem_hyp_66, hB, absDef_384]
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have h_step_hyp_22856 : IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) AlgClosureLoc6 (X CoreArithmeticNs2806.wittSubspaceDef_140 * a + X CoreArithmeticNs2806.wittSubspaceDef_288 * X CoreArithmeticNs2806.mvpolyPolyDerivDef - C c) ∈
      submoduleDef_232 p AlgClosureLoc6 r m k (wittMvpolyPolyDef_60 p AlgClosureLoc6 r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) := by
    have e : (X CoreArithmeticNs2806.wittSubspaceDef_140 * a + X CoreArithmeticNs2806.wittSubspaceDef_288 * X CoreArithmeticNs2806.mvpolyPolyDerivDef - C c : MvPolynomial (CoreArithmeticNs2806 r) AlgClosureLoc6) =
        map (mvpolyPolyDef_18 p AlgClosureLoc6 m) (wittMvpolyPolyDef_60 p AlgClosureLoc6 r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M 4) := by
      simp [a, c, wittMvpolyPolyDef_60, mvpolyPolyMvpolyDef_270]
    rw [e]
    exact core_arithmetic_eq_lem_21646 p AlgClosureLoc6 r m k _ 4 schemes_curves_mem_lem_272
  have hu0 : u.totalDegree ≤ 0 := by rw [hu, ← map_pow, totalDegree_C]
  have haK : (a ^ absAbsDef_14).totalDegree ≤ absAbsDef_14 := (totalDegree_X_pow _ _).le
  rw [key, map_add, map_add]
  refine add_mem (add_mem (matrix_linear_mem_of_mvpoly_poly_lem_20 ?_ ?_) (matrix_linear_mem_of_mvpoly_poly_lem_20 ?_ ?_)) (matrix_linear_mem_of_mvpoly_poly_lem_20 ?_ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := tot_deg_le_of_mvpoly_poly_lem_112 hu0 h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow]
    exact Submodule.mem_span_singleton_self _
  · have := tot_deg_le_of_mvpoly_poly_lem_112 (tot_deg_le_of_mvpoly_poly_lem_112 hu0 haK) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right h_step_hyp_22856)
  · have := tot_deg_le_of_mvpoly_poly_lem_112 (tot_deg_le_of_mvpoly_poly_lem_112 hu0 haK) h3
    omega

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
