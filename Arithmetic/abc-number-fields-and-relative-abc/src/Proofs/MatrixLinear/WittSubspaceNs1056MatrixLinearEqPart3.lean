import Proofs.WittSubspace.WittSubspaceNs1056CoreArithmeticNs2806Part2
import Proofs.WittSubspace.WittSubspaceNs1056WittSubspaceMemPart4
import Proofs.WittSubspace.WittSubspaceNs1056TotDegLe
import Proofs.WittSubspace.WittSubspaceNs1056MiscPrimeCoeffLt
import Proofs.WittSubspace.WittSubspaceNs1056FreeArtinGaloisEqPart3
import Proofs.WittSubspace.WittSubspaceNs1056RelationsWittSubspaceMemPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 (IsSubmoduleAbsWittExistsPred wittSubspaceDef_772 wittSubspaceDef_568 IsCoeffNatDegTotDegLePred wittSubspaceDef_852 wittSubspaceDef_242 IsCardLePred44 absDef_528)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (wittMvpolyPolyDef_10)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.WittSubspaceNs244 (witt_subspace_mem_lem_182 witt_subspace_mem_of_submodule_lem_22 witt_subspace_mem_lem_394 witt_subspace_mem_lem_518
  witt_subspace_mem_of_submodule_lem_24 witt_subspace_le_lem_780)

private theorem matrix_linear_eq_lem_13646 (q r s l m κ : ℕ) (τ : CoreArithmeticNs2806 r → ℝ) :
    absDef_528 1 q r s l m κ (τ ∘ mvpolyPolyAbsDef_48 r) 0 =
      (wittSubspaceDef_772 q s l m + IsCoeffNatDegTotDegLePred s l m) * wittSubspaceDef_260 q r τ - wittSubspaceDef_568 r s l m * τ CoreArithmeticNs2806.beta := by
  simp only [absDef_528, Arithmetic2.WittSubspaceNs82.wittSubspaceDef_260, wittSubspaceDef_260, Function.comp_apply, Nat.cast_one,
      one_mul]
  rfl

theorem matrix_linear_eq_lem_1334 : IsMvpolyPolyPrimeLePred58 := by
  intro h_step_hyp_42678 h_step_hyp_45034 h_eq_hyp_5814 h_step_hyp_25156 h_step_hyp_19804 q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ
      hh hδ h_step_hyp_40868 τ hτ
  obtain ⟨-, hS2, -⟩ := witt_subspace_le_lem_780 (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, ArtinGaloisNs1088, A, h1, h2⟩ := h_step_hyp_19804 h_step_hyp_42678 h_step_hyp_45034 h_eq_hyp_5814 h_step_hyp_25156 q s l m κ r k hq hr hl hk p
      (MatrixLinearNs370.AlgClosureLoc6 p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ h_step_hyp_40868
  have hc : 16 * wittMvpolyPolyDef_10 q r s l m κ ≤ IsCardLePred44 1 q r s l m κ := by unfold wittMvpolyPolyDef_10; omega
  have h_eq_hyp_9468 : (4 * wittMvpolyPolyDef_10 q r s l m κ : ℝ) ≤ k := by
    exact_mod_cast (show 4 * wittMvpolyPolyDef_10 q r s l m κ ≤ k by omega)
  have hN : (2 * wittMvpolyPolyDef_10 q r s l m κ : ℝ) + wittSubspaceDef_568 r s l m + κ ≤
      ((IsCardLePred44 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * wittMvpolyPolyDef_10 q r s l m κ + wittSubspaceDef_568 r s l m + κ ≤
        IsCardLePred44 1 q r s l m κ / 2 by omega)
  have h_step_hyp_29500 : ∀ j, ArtinGaloisNs1088 j ∈ submodulePrimeDef_10 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, h_step_hyp_3828, hlead⟩ := h2 j
    refine witt_subspace_mem_of_submodule_lem_24 (j := 0) (γ := absDef_528 1 q r s l m κ (τ ∘ mvpolyPolyAbsDef_48 r))
      (witt_subspace_mem_lem_182 hd (by linarith)) ?_ fun _ => witt_subspace_mem_of_submodule_lem_22 le_sup_left (witt_subspace_mem_lem_394 h_eq_hyp_9468) hlead
    rw [matrix_linear_eq_lem_13646]
    exact h_step_hyp_3828 τ hτ
  have hy : IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m *
        aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h) =
      mvpolyPolyDef_868 p (MatrixLinearNs370.AlgClosureLoc6 p) r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m *
        IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, mvpolyPolyDef_868 p (MatrixLinearNs370.AlgClosureLoc6 p) r m CoreArithmeticNs2806.beta ^ wittSubspaceDef_568 r s l m * ArtinGaloisNs1088 j * A j)]
  refine add_mem (witt_subspace_mem_of_submodule_lem_22 le_sup_right (witt_subspace_mem_lem_394 (by linarith)) h1)
      (Submodule.sum_mem _ fun j _ => ?_)
  rw [show mvpolyPolyDef_868 p (MatrixLinearNs370.AlgClosureLoc6 p) r m CoreArithmeticNs2806.beta ^ wittSubspaceDef_568 r s l m * ArtinGaloisNs1088 j * A j =
    ArtinGaloisNs1088 j * (mvpolyPolyDef_868 p (MatrixLinearNs370.AlgClosureLoc6 p) r m CoreArithmeticNs2806.beta ^ wittSubspaceDef_568 r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (h_step_hyp_29500 j))
    (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (witt_subspace_mem_lem_518 m CoreArithmeticNs2806.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open MvPolynomial Arithmetic2.AllDegreesForm.PolynomialRingsNs232

namespace PolynomialRingsNs470

theorem polynomial_rings_eq_of_mvpoly_poly_lem_192 {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

theorem polynomial_rings_eq_lem_6980 (r : ℕ) : mvpolyPolyAbsDef_48 r WittSubspaceNs82.CoreArithmeticNs2806.coreArithmeticDef_472 = CoreArithmeticNs2806.coreArithmeticDef_472 := rfl

theorem polynomial_rings_eq_lem_3040 (r : ℕ) : mvpolyPolyAbsDef_48 r WittSubspaceNs82.CoreArithmeticNs2806.mvpolyPolyDerivDef = CoreArithmeticNs2806.mvpolyPolyDerivDef := rfl

theorem polynomial_rings_eq_lem_6932 (r : ℕ) : mvpolyPolyAbsDef_48 r WittSubspaceNs82.CoreArithmeticNs2806.wittSubspaceDef_140 = CoreArithmeticNs2806.wittSubspaceDef_140 := rfl

theorem polynomial_rings_eq_lem_3138 (r : ℕ) : mvpolyPolyAbsDef_48 r WittSubspaceNs82.CoreArithmeticNs2806.wittSubspaceDef_288 = CoreArithmeticNs2806.wittSubspaceDef_288 := rfl

end PolynomialRingsNs470

open PolynomialRingsNs470 in
theorem polynomial_rings_eq_lem_4236 : PolynomialRingsNs470 := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.polynomial_rings_eq_lem_1534 K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => mvpolyPolyAbsDef_48 r y.1) Q₁, rename (fun y => mvpolyPolyAbsDef_48 r y.1) Q₂,
    rename (fun y => mvpolyPolyAbsDef_48 r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : WittSubspaceNs82.CoreArithmeticNs2806 r × Fin 1 => mvpolyPolyAbsDef_48 r y.1)) hQ
  simp only [Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.mvpolyPolyMvpolyDef_162, Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.mvpolyPolyDef_144, map_add, map_mul, map_sub,
      map_pow,
    rename_X, rename_C, polynomial_rings_eq_of_mvpoly_poly_lem_192, polynomial_rings_eq_lem_6980, polynomial_rings_eq_lem_3040, polynomial_rings_eq_lem_6932,
    polynomial_rings_eq_lem_3138] at hR
  have core_arithmetic_eq_lem_15176 : (fun i => rename (fun y : WittSubspaceNs82.CoreArithmeticNs2806 r × Fin 1 => mvpolyPolyAbsDef_48 r y.1)
      (![X (WittSubspaceNs82.CoreArithmeticNs2806.coreArithmeticDef_472, 0), X (WittSubspaceNs82.CoreArithmeticNs2806.mvpolyPolyDerivDef, 0)] i)) =
      ![(X CoreArithmeticNs2806.coreArithmeticDef_472 : MvPolynomial (CoreArithmeticNs2806 r) K), X CoreArithmeticNs2806.mvpolyPolyDerivDef] := by
    funext i
    fin_cases i <;> simp [polynomial_rings_eq_lem_6980, polynomial_rings_eq_lem_3040]
  rw [core_arithmetic_eq_lem_15176] at hR
  exact hR

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 (wittSubspaceDef_772 IsCardLePred44 absDef_218 absDef_384 wittSubspaceDef_242)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (mvpolyPolyDef_18)

namespace MatrixLinearNs1726

theorem matrix_linear_mem_of_mvpoly_poly_lem_12 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    (f : MvPolynomial (CoreArithmeticNs2806 r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K f ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine supp_iff_lem_50.2 fun b hb => ?_
  rw [supp_iff_lem_32.1 (witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (fun _ => Nat.succ_pos m)
      (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem matrix_linear_mem_of_mvpoly_poly_lem_20 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    {S : Submodule K (CoreArithmeticNs16 K (matrixLinearDef_134 r m))}
    {x f : MvPolynomial (CoreArithmeticNs2806 r) K} {n : ℕ} (hx : IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K x ∈ S)
    (hf : f.totalDegree ≤ n) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (x * f) ∈ S * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (matrix_linear_mem_of_mvpoly_poly_lem_12 f hf)

theorem tot_deg_le_of_mvpoly_poly_lem_112 {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ}
    (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem witt_subspace_le_lem_780 (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    mvpolyPolyAbsDef_62 q s l m κ 1 = 8 * absDef_384 q s l m κ ∧ 24 * absDef_384 q s l m κ ≤
        IsCardLePred44 1 q r s l m κ / 2 := by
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
  have key : a ^ (absAbsDef_14 + δ) = a ^ absAbsDef_14 * aeval ![a, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h * (u * Q₁) + a ^ G *
      (u * a ^ absAbsDef_14 * Q₂) +
      (X CoreArithmeticNs2806.wittSubspaceDef_140 * a + X CoreArithmeticNs2806.wittSubspaceDef_288 * X CoreArithmeticNs2806.mvpolyPolyDerivDef - C c) * (u * a ^ absAbsDef_14 * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ absAbsDef_14) * hE - (a ^ δ * a ^ absAbsDef_14) * hu1
  have hB1 : absAbsDef_14 + κ + 1 ≤ B := by rw [h_supp_mem_hyp_66, hB, absDef_384]
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have h_step_hyp_22856 : IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) AlgClosureLoc6 (X CoreArithmeticNs2806.wittSubspaceDef_140 * a + X CoreArithmeticNs2806.wittSubspaceDef_288 * X
      CoreArithmeticNs2806.mvpolyPolyDerivDef - C c) ∈
      submoduleDef_232 p AlgClosureLoc6 r m k (wittMvpolyPolyDef_60 p AlgClosureLoc6 r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) := by
    have e : (X CoreArithmeticNs2806.wittSubspaceDef_140 * a + X CoreArithmeticNs2806.wittSubspaceDef_288 * X CoreArithmeticNs2806.mvpolyPolyDerivDef - C c :
        MvPolynomial (CoreArithmeticNs2806 r) AlgClosureLoc6) =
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

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 (wittSubspaceDef_772 IsCardLePred44 absDef_528)

namespace PolynomialRingsNs1050

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private abbrev primeDef_154 (r m : ℕ) (y : CoreArithmeticNs2806 r) : ConvexMeasureNs106 (matrixLinearDef_134 r m) := ⟨(y, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem polynomial_rings_eq_lem_5562 (y : CoreArithmeticNs2806 r) (N : ℕ) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (X y ^ N) = monomial (Finsupp.single (primeDef_154 r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [IsPolynomialRingsExistsPred102, threeSiteGhzOrWittVar, matrixLinearDef_134, primeDef_154, ← pow_mul]

private theorem polynomial_rings_eq_lem_1690 (y : CoreArithmeticNs2806 r) (N : ℕ) (ω : CoreArithmeticNs2806 r → ℝ) :
    deg_ne_lem p ω (Finsupp.single (primeDef_154 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]
  simp only [val_iff_lem_160, matrixLinearDef_134]
  push_cast
  field_simp
  ring

private theorem polynomial_rings_mem_lem_346 (y : CoreArithmeticNs2806 r) (N : ℕ) {ω : CoreArithmeticNs2806 r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (X y ^ N) ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K ω γ := by
  rw [polynomial_rings_eq_lem_5562]
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), polynomial_rings_eq_lem_1690]
  exact h

private theorem polynomial_rings_le_lem_1422 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    wittSubspaceDef_772 q s l m + κ ≤ IsCardLePred44 1 q r s l m κ := by
  unfold IsCardLePred44
  have h_step_hyp_51420 : 0 < r ^ 4 := by positivity
  have hst : wittSubspaceDef_772 q s l m + κ ≤ Arithmetic2.WittSubspaceNs82.absDef_218 1 q s l m κ (1 + 1) := by
    simp only [Arithmetic2.WittSubspaceNs82.absDef_218, Arithmetic2.WittSubspaceNs82.absDef_384]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) h_step_hyp_51420
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)

end PolynomialRingsNs1050

open PolynomialRingsNs1050 in
theorem polynomial_rings_le_lem_334 : PolynomialRingsNs1050 := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : wittSubspaceDef_772 q s l m + δ ≤ wittSubspaceDef_772 q s l m + κ := by omega
  have hS := polynomial_rings_le_lem_1422 (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨polynomial_rings_mem_lem_346 _ _ ?_, polynomial_rings_mem_lem_346 _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ CoreArithmeticNs2806.coreArithmeticDef_472 ≤ Arithmetic2.WittSubspaceNs82.wittSubspaceDef_260 q r (τ ∘ mvpolyPolyAbsDef_48 r) := le_max_left _ _
    have h0 : 0 ≤ τ CoreArithmeticNs2806.coreArithmeticDef_472 := hτ _
    have hN' : ((wittSubspaceDef_772 q s l m + δ : ℕ) : ℝ) ≤ (wittSubspaceDef_772 q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [absDef_528, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

end

namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

theorem core_arithmetic_eq_lem_24512 : IsPrimeInjCoeffExistsPred :=
  witt_subspace_prop_lem_356 Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.witt_subspace_eq_lem_2402 witt_subspace_eq_zero_lem_154 witt_subspace_eq_zero_lem_62 artin_galois_eq_lem_1132 witt_subspace_eq_lem_2230 matrix_linear_eq_lem_1334
      polynomial_rings_eq_lem_4236
    matrix_linear_eq_lem_8318 polynomial_rings_le_lem_334

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
