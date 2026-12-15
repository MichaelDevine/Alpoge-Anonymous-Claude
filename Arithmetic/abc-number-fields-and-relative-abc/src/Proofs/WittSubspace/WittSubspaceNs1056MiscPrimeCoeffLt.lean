import Proofs.WittSubspace.WittSubspaceNs1056CoreArithmeticNs2806Part2
import Proofs.WittSubspace.WittSubspaceNs1056DegreesWittSubspaceDegreesPart3

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm

namespace PolynomialRingsNs1606

abbrev IsPrimeCoeffLtPred (r m : ℕ) (y : CoreArithmeticNs2806 r) : ConvexMeasureNs106 (matrixLinearDef_134 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem witt_subspace_eq_of_prime_lem_28 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : CoreArithmeticNs2806 r) :
    mvpolyPolyDef_868 p K r m y = X (IsPrimeCoeffLtPred r m y) ^ p ^ m := by
  simp [mvpolyPolyDef_868, IsPolynomialRingsExistsPred102, threeSiteGhzOrWittVar, matrixLinearDef_134, IsPrimeCoeffLtPred]

theorem polynomial_rings_eq_of_prime_lem_40 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : CoreArithmeticNs2806 r)
    (N : ℕ) :
    mvpolyPolyDef_868 p K r m y ^ N = monomial (Finsupp.single (IsPrimeCoeffLtPred r m y) (p ^ m * N)) 1 := by
  rw [witt_subspace_eq_of_prime_lem_28, ← pow_mul, X_pow_eq_monomial]

theorem polynomial_rings_eq_of_prime_lem (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : CoreArithmeticNs2806 r) (N : ℕ)
    (ω : CoreArithmeticNs2806 r → ℝ) :
    deg_ne_lem p ω (Finsupp.single (IsPrimeCoeffLtPred r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]
  simp only [val_iff_lem_160, matrixLinearDef_134]
  push_cast
  field_simp
  ring

end PolynomialRingsNs1606

open PolynomialRingsNs1606 in
theorem supp_mem_lem_48 : PolynomialRingsNs1606 := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (IsPrimeCoeffLtPred r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, polynomial_rings_eq_of_prime_lem_40, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p ω (Finsupp.single (IsPrimeCoeffLtPred r m y) (p ^ m * N) + a) ≤ γ :=
      hmem (Finset.mem_coe.mpr hs)
  rw [witt_subspace_le_lem_1044, polynomial_rings_eq_of_prime_lem] at IsPolyCoeffNatDegLePred6
  show deg_ne_lem p ω a ≤ γ - N * ω y
  linarith

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (mvpolyPolyDef_18)

namespace ArtinGaloisNs2116

theorem witt_coeff_eq_of_mvpoly_lem_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (map (mvpolyPolyDef_18 p K m) f) =
      (eval₂ (WittVector.map (C : K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) f).coeff
          0 ^ p ^ m := by
  have : CharP (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K).toRingHom.comp (map (mvpolyPolyDef_18 p K m)) =
      (iterateFrobenius (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [mvpolyPolyDef_18, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [IsPolynomialRingsExistsPred102, iterateFrobenius_def, WittVector.constantCoeff_apply, matrixLinearDef_134]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this

theorem polynomial_rings_eq_of_prime_lem (p : ℕ) [Fact p.Prime] {ι : Type} (m : ℕ) (v : ConvexMeasureNs106 (fun _ : ι => m + 1))
    (core_arithmetic_eq_lem_15176 : v.1.2 = 0) : deg_ne_lem p (1 : ι → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [val_iff_lem_160, nsmul_eq_mul, Nat.cast_pow, core_arithmetic_eq_lem_15176, zero_add]
  field_simp
  ring

end ArtinGaloisNs2116

open ArtinGaloisNs2116 in
theorem artin_galois_eq_lem_1132 : ArtinGaloisNs2116 := by
  intro p _ K _ _ r m k ρ j hk
  let v : ConvexMeasureNs106 (fun _ : Fin 5 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : CoreArithmeticNs16 K (fun _ : Fin 5 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have IsPolyCoeffNatDegLePred6 := polynomial_rings_eq_of_prime_lem p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (supp_iff_lem_72 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact IsPolyCoeffNatDegLePred6.ge
  · refine (supp_iff_lem_50 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [IsPolyCoeffNatDegLePred6]
    exact_mod_cast hk
  · rw [witt_coeff_eq_of_mvpoly_lem_4]
    simp only [AlgHom.toLinearMap_apply, map_pow, ideal_eq_lem_354]
    rfl

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82 (IsWittSubmoduleWittLePred2 wittSubspaceDef_772 wittSubspaceDef_568 wittSubspaceDef_852 wittSubspaceDef_242 IsCoeffNatDegTotDegLePred IsCardLePred44 wittSubspaceDef_902 absDef_218
  wittSubmoduleWittDef MvpolyPolyInjStruct)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (PolynomialRingsNs1116 WittSubspaceNs864 MatrixLinearNs1148 primeDef_202 wittMvpolyPolyDef_10 primeDef_86 mvpolyPolyDef_18)

namespace WittSubspaceMiscNs
open WittSubspaceDegreesNs12

section Misc
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem witt_subspace_eq_lem_3048 (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    deg_ne_lem p 1 a = (Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, primeDef_202, val_iff_lem_160, Pi.one_apply, one_mul,
      smul_eq_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [primeDef_54]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

theorem witt_subspace_ne_zero_of_weighted_homog_lem {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} {N₀ : ℕ}
    (hP : P.IsWeightedHomogeneous (primeDef_202 p (primeDef_54 2 (m + 1))) N₀) :
    P ∈ IsSubmoduleAbsLePred p _ K 1 ((N₀ : ℝ) / p ^ m) ∧
      ∀ D : ℕ, P ≠ 0 → P ∈ IsSubmoduleAbsLePred p _ K 1 (D : ℝ) → N₀ ≤ p ^ m * D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have IsPolyCoeffNatDegLePred6 : ∀ a ∈ P.support, deg_ne_lem p 1 a = (N₀ : ℝ) / p ^ m := fun a ha => by
    rw [witt_subspace_eq_lem_3048, hP (mem_support_iff.1 ha)]
  refine ⟨supp_iff_lem_50.2 fun a ha => (IsPolyCoeffNatDegLePred6 a ha).le, fun D coeff_ne_zero_of_val_lem hD => ?_⟩
  obtain ⟨a, ha⟩ : P.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun h => coeff_ne_zero_of_val_lem (support_eq_empty.1 h)
  have h := supp_iff_lem_50.1 hD a ha
  rw [IsPolyCoeffNatDegLePred6 a ha, div_le_iff₀ hp0] at h
  exact_mod_cast (by linarith : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D)

theorem witt_subspace_mem_lem_238 (ω : CoreArithmeticNs2806 r → ℝ) (y : CoreArithmeticNs2806 r) :
    mvpolyPolyDef_868 p K r m y ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K ω (ω y) := by
  have h := PolynomialRingsNs1606.polynomial_rings_eq_of_prime_lem_40 p K r m y 1
  rw [pow_one] at h
  rw [h]
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), PolynomialRingsNs1606.polynomial_rings_eq_of_prime_lem]
  simp

theorem witt_subspace_mem_of_mvpoly_poly_lem_134 {q : ℕ} {τ : CoreArithmeticNs2806 r → ℝ} {h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hh : h.IsHomogeneous n) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h) ∈
      IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K τ (n * wittSubspaceDef_260 q r τ) := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine witt_subspace_mem_lem_394 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (witt_subspace_mem_lem_238 τ CoreArithmeticNs2806.coreArithmeticDef_472) (d 0))
    (abs_mem_lem_232 (witt_subspace_mem_lem_238 τ CoreArithmeticNs2806.mvpolyPolyDerivDef) (d 1))) ?_
  rw [← hw]
  push_cast
  nlinarith [witt_subspace_le_lem_804 (q := q) (τ := τ), witt_subspace_le_lem_994 (q := q) (τ := τ),
    (Nat.cast_nonneg (d 0) : (0 : ℝ) ≤ d 0), (Nat.cast_nonneg (d 1) : (0 : ℝ) ≤ d 1)]

theorem witt_subspace_mem_of_submodule_lem_40 {I : Submodule K (CoreArithmeticNs16 K (matrixLinearDef_134 r m))} {a b : ℝ} {x H : CoreArithmeticNs16 K (matrixLinearDef_134 r m)}
    (hx : x ∈ I * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 a) (hH : H ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 b) :
    H * x ∈ I * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact witt_subspace_mem_lem_190 hH hn)
  · rw [mul_add]
    exact add_mem hx hy

end Misc

section CoreArithmeticNs2644

theorem witt_subspace_le_lem_1130 {q s l m : ℕ} (hl : 5 * s + 2 ≤ l) : q * wittSubspaceDef_902 s l m ≤ wittSubspaceDef_772 q s l m := by
  unfold wittSubspaceDef_902 IsCoeffNatDegTotDegLePred wittSubspaceDef_772 wittSubspaceDef_242 wittSubspaceDef_852
  have h : 2 * (l + s) ≤ 4 * (l - (2 * s + 1)) := by omega
  calc q * ((m + 1) * (2 * MatrixLinearNs1090 m * (l + s))) = q * (m + 1) * MatrixLinearNs1090 m * (2 * (l + s)) := by ring
    _ ≤ q * (m + 1) * MatrixLinearNs1090 m * (4 * (l - (2 * s + 1))) := Nat.mul_le_mul_left _ h
    _ = 4 * q * (m + 1) * (MatrixLinearNs1090 m * (l - (2 * s + 1))) := by ring

theorem witt_subspace_le_lem_412 {r s l m : ℕ} (hr : 2 ≤ r) (hl : 5 * s + 2 ≤ l) :
    (wittSubspaceDef_568 r s l m : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r) - (r + m + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have h1 : (s + 1) * (r + 2) ≤ (r + 2 - 1) * l := by
    rw [show r + 2 - 1 = r + 1 by omega]
    nlinarith
  unfold wittSubspaceDef_568 MatrixLinearNs1090
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_mul, show r + 2 - 1 = r + 1 by omega]
  push_cast
  have key : (r : ℝ) + 2 + m + 1 ≤ 8 * ((m : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      sq_nonneg (m : ℝ), mul_nonneg (sq_nonneg (m : ℝ)) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  linarith [key]

theorem witt_subspace_le_lem_52 {q r : ℕ} (hq : 1 ≤ q) : wittSubspaceDef_260 q r 1 ≤ r + 1 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold wittSubspaceDef_260
  simp only [Pi.one_apply, mul_one]
  refine max_le (by linarith) (max_le (by linarith) ?_)
  exact div_le_self (by linarith) hq'

theorem witt_subspace_le_lem_452 {q r s l m κ : ℕ} (hr : 2 ≤ r) :
    3 * q * (r + 1) * (wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m) ≤ wittMvpolyPolyDef_10 q r s l m κ := by
  unfold wittMvpolyPolyDef_10
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 48 * (r + 1) ≤ 100 * r ^ 4 := by nlinarith [pow_le_pow_left₀ (Nat.zero_le 2) hr 3]
  unfold IsCardLePred44
  have hle : wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m ≤
      wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 1 q s l m κ (1 + 1) := by omega
  calc 3 * q * (r + 1) * (wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m) * 16
      = q * (48 * (r + 1)) * (wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m) := by ring
    _ ≤ q * (100 * r ^ 4) * (wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 1 q s l m κ
        (1 + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) hle
    _ = 100 * 1 * q * r ^ 4 * (wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 1 q s l m κ
        (1 + 1)) := by
      ring

end CoreArithmeticNs2644

section IsFinrankLogSuppEventuallyPred

theorem witt_subspace_le_lem_1034 {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    (((m + 1) * ((q : ℝ) - 1) + 1) * wittSubspaceDef_260 q r 1 + m * (((q : ℝ) - 1) * wittSubspaceDef_260 q r 1) +
        (m + 1) * q) *
          (IsCoeffNatDegTotDegLePred s l m : ℝ) +
        ((wittSubspaceDef_772 q s l m - (q - 1) * wittSubspaceDef_902 s l m : ℕ) : ℝ) * wittSubspaceDef_260 q r 1 ≤
            wittMvpolyPolyDef_10 q r s l m κ ∧
      (wittSubspaceDef_772 q s l m + IsCoeffNatDegTotDegLePred s l m : ℝ) * wittSubspaceDef_260 q r 1 ≤ wittMvpolyPolyDef_10 q r s l m κ := by
  have hχ : wittSubspaceDef_260 q r 1 ≤ r + 1 := witt_subspace_le_lem_52 hq
  have h_le_hyp_8654 : 0 ≤ wittSubspaceDef_260 q r 1 := witt_subspace_le_lem_1144 fun _ => zero_le_one
  have hcap : ((3 * q * (r + 1) * (wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m) : ℕ) : ℝ) ≤
      wittMvpolyPolyDef_10 q r s l m κ := by
    exact_mod_cast witt_subspace_le_lem_452 hr
  have hK : ((wittSubspaceDef_772 q s l m - (q - 1) * wittSubspaceDef_902 s l m : ℕ) : ℝ) ≤ wittSubspaceDef_772 q s l m := by
    exact_mod_cast Nat.sub_le _ _
  have hC : (wittSubspaceDef_902 s l m : ℝ) = (m + 1) * IsCoeffNatDegTotDegLePred s l m := by
    unfold wittSubspaceDef_902
    push_cast
    ring
  push_cast at hcap
  rw [hC] at hcap
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD0 : (0 : ℝ) ≤ IsCoeffNatDegTotDegLePred s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ wittSubspaceDef_772 q s l m := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ (m + 1) * q * (r + 1) := by positivity
  have e1 : ((m + 1) * ((q : ℝ) - 1) + 1) * wittSubspaceDef_260 q r 1 ≤ (m + 1) * q * (r + 1) := by
    have h : (m + 1) * ((q : ℝ) - 1) + 1 ≤ (m + 1) * q := by nlinarith
    calc _ ≤ ((m + 1) * q) * wittSubspaceDef_260 q r 1 := mul_le_mul_of_nonneg_right h h_le_hyp_8654
      _ ≤ (m + 1) * q * (r + 1) := mul_le_mul_of_nonneg_left hχ (by positivity)
  have e2 : m * (((q : ℝ) - 1) * wittSubspaceDef_260 q r 1) ≤ (m + 1) * q * (r + 1) := by
    have h : ((q : ℝ) - 1) * wittSubspaceDef_260 q r 1 ≤ q * (r + 1) := by nlinarith
    nlinarith
  have matrix_linear_eq_lem_9940 : ((m : ℝ) + 1) * q ≤ (m + 1) * q * (r + 1) := by nlinarith
  have matrix_linear_eq_lem_662 : ((wittSubspaceDef_772 q s l m - (q - 1) * wittSubspaceDef_902 s l m : ℕ) : ℝ) * wittSubspaceDef_260 q r 1 ≤
      wittSubspaceDef_772 q s l m * (r + 1) :=
    mul_le_mul hK hχ h_le_hyp_8654 hK0
  constructor
  · calc _ ≤ (3 * ((m + 1) * q * (r + 1))) * (IsCoeffNatDegTotDegLePred s l m : ℝ) + wittSubspaceDef_772 q s l m * (r + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) hD0) matrix_linear_eq_lem_662
      _ ≤ 3 * q * (r + 1) * ((m + 1) * IsCoeffNatDegTotDegLePred s l m + wittSubspaceDef_772 q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ wittMvpolyPolyDef_10 q r s l m κ := hcap
  · calc (wittSubspaceDef_772 q s l m + IsCoeffNatDegTotDegLePred s l m : ℝ) * wittSubspaceDef_260 q r 1 ≤
          (wittSubspaceDef_772 q s l m + IsCoeffNatDegTotDegLePred s l m) * (r + 1) :=
          mul_le_mul_of_nonneg_left hχ (by positivity)
      _ ≤ 3 * q * (r + 1) * ((m + 1) * IsCoeffNatDegTotDegLePred s l m + wittSubspaceDef_772 q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0,
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1))
                (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0)
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ wittMvpolyPolyDef_10 q r s l m κ := hcap

theorem witt_subspace_le_lem_664 {q r s l m κ k : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r)
    (hk : IsCardLePred44 1 q r s l m κ ≤ k) :
    IsCoeffNatDegTotDegLePred s l m ≤ k := by
  have h1 := witt_subspace_le_lem_452 (q := q) (s := s) (l := l) (m := m) (κ := κ) hr
  have h2 : wittMvpolyPolyDef_10 q r s l m κ ≤ IsCardLePred44 1 q r s l m κ := Nat.div_le_self _ _
  have h3 : IsCoeffNatDegTotDegLePred s l m ≤ wittSubspaceDef_902 s l m := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have h4 : wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m ≤ 3 * q * (r + 1) * (wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

end IsFinrankLogSuppEventuallyPred

end WittSubspaceMiscNs

open WittSubspaceMiscNs WittSubspaceDegreesNs12 in
theorem witt_subspace_eq_zero_lem_154 : WittSubspaceMiscNs := by
  intro hInv hW hRoot h_le_hyp_4390 h_step_hyp_12208 h_step_hyp_2932 h_step_hyp_56518 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, ?_, zero_mem _, fun τ _ => zero_mem _⟩
    simp [hP0]
  have hPdeg : P ∈ IsSubmoduleAbsLePred p _ K 1 ((IsCoeffNatDegTotDegLePred s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((IsCoeffNatDegTotDegLePred s l m : ℕ) : ℝ) := by
      unfold IsCoeffNatDegTotDegLePred MatrixLinearNs1090
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v, P ∈ wittSubmoduleWittDef p K m (θ v) r
      (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r)) := by
    intro v
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v r (by omega) (by nlinarith)
  obtain ⟨h_eq_hyp_998, h_step_hyp_56208⟩ := witt_subspace_ne_zero_of_weighted_homog_lem hhom
  have hN : N₀ ≤ p ^ m * IsCoeffNatDegTotDegLePred s l m := h_step_hyp_56208 _ hP0 hPdeg
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * s₀ ^ r = 1 :=
    ⟨(↑hs₀.unit⁻¹ : WittVector p K) ^ r, by rw [← mul_pow, IsUnit.val_inv_mul, one_pow]⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)),
      Y = WittVector.map C c' * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.beta ^ r * threeSiteGhzOrWittVar p
          (matrixLinearDef_134 r m) K CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem := ⟨_, rfl⟩
  have h_step_hyp_41574 : ∀ τ : CoreArithmeticNs2806 r → ℝ, (∀ x, 0 ≤ τ x) → WittSubspaceDegreesNs4 p K r m τ (q * wittSubspaceDef_260 q r τ) Y :=
      fun τ hτ => by
    rw [hY]
    exact witt_prop_lem_50 hW hτ hq c'
  have hsplit : wittWittMvpolyDef_4 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * matrixLinearDef_780 p K r m
          (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) 0 + Y := by
    have h1 : WittVector.map (C : K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m)) c' * WittVector.map C s₀ ^ r = 1 := by
      rw [← map_pow, ← map_mul, hc', map_one]
    rw [witt_prod_eq_lem_2, hY]
    linear_combination (-wittWittMvpolyDef_4 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  choose w hw1 core_arithmetic_exists_lem_718 h_le_hyp_7358 using fun v => convex_measure_eq_of_tendsto_log_lem (r := r) (m := m) hInv
      (wittWittDef p K r m g₀ θ v)
  have h_mem_hyp_1684 : ∀ v, wittWittDef p K r m g₀ θ v ∈ IsWittSuppCoeffIffPred p K r m := fun v =>
    Subring.mul_mem _ (witt_coeff_ne_lem g₀) (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (witt_supp_coeff_mem_lem_2 (by simp)) (Subring.mul_mem _ (witt_coeff_ne_lem _) (witt_supp_coeff_mem_lem_2 (by simp))))
  have log_height_le_lem_26 : ∀ v, ∃ R, primeDef_86 p K m P
      ![WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) * threeSiteGhzOrWittVar p
          (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472,
        WittVector.map C (θ v) * (WittVector.teichmuller p
            ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) + Y * w v]
      ![0, WittVector.map C c' * matrixLinearDef_780 p K r m
          (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) 0 * w v] =
        mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.beta ^ wittSubspaceDef_568 r s l m * R := by
    intro v
    have h_step_hyp_40744 : Y * w v = threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.beta ^ r *
        (WittVector.map C c' * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem * w v) := by
      rw [hY]
      ring
    rw [h_step_hyp_40744]
    have hc : (wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : ConvexMeasureNs106 (matrixLinearDef_134 r m) | x ≠ wittDef_114 r m} :=
      Subalgebra.pow_mem _ (supp_coeff_iff_of_witt_lem.1 (h_mem_hyp_1684 v) 0) _
    have hL := Subring.mul_mem _ (witt_teichmuller_mem_of_supp_abs_lem hc)
        (witt_supp_coeff_mem_lem_2 (p := p) (K := K) (r := r) (m := m)
      (l := CoreArithmeticNs2806.coreArithmeticDef_472) (by simp))
    have hU := Subring.mul_mem _ (Subring.mul_mem _ (witt_coeff_ne_lem c')
        (witt_supp_coeff_mem_lem_2 (p := p) (K := K)
      (r := r) (m := m) (l := CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem) (by simp))) (h_le_hyp_7358 v (h_mem_hyp_1684 v))
    exact h_le_hyp_4390 p K r m (θ v) r _ P CoreArithmeticNs2806.beta _ _ _ (wittSubspaceDef_568 r s l m) (hframe v) (witt_subspace_le_lem_412 hr hl)
      fun j _ => ⟨coeff_prop_of_witt_lem_6 hL j, coeff_prop_of_witt_lem_6 hU j⟩
  choose R hR using log_height_le_lem_26
  have polynomial_rings_eq_lem_774 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h_deg_hyp_20 : ∀ τ : CoreArithmeticNs2806 r → ℝ, (∀ x, 0 ≤ τ x) → ∀ v,
      ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀) * R v ∈
        IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K τ ((((q : ℝ) - 1) *
                ((m + 1) * (IsCoeffNatDegTotDegLePred s l m : ℝ)) + IsCoeffNatDegTotDegLePred s l m) *
          wittSubspaceDef_260 q r τ - wittSubspaceDef_568 r s l m * τ CoreArithmeticNs2806.beta) := by
    intro τ hτ v
    have hy := witt_subspace_prop_of_witt_lem_22 (m := m) hW hτ hq g₀ θ v
    have IsPolyCoeffNatDegLePred6 := witt_subspace_prop_of_witt_lem_2 hW h_step_hyp_12208 hτ hq (θ v) hy
      (core_arithmetic_exists_lem_718 v τ _ (mul_nonneg polynomial_rings_eq_lem_774 (witt_subspace_le_lem_1144 hτ)) hτ hy)
      (h_step_hyp_41574 τ hτ) (witt_prop_lem_38 hW hτ hq (wittSubspaceDef_242 q m) c' g₀ θ s₀ n₀ M)
      P N₀ (IsCoeffNatDegTotDegLePred s l m) h_eq_hyp_998 hN
    refine h_step_hyp_2932 p K r m CoreArithmeticNs2806.beta (wittSubspaceDef_568 r s l m) _ _ τ _ ?_ IsPolyCoeffNatDegLePred6
    rw [hR v]
    ring
  have hg' : mvpolyPolyDef_18 p K m g₀ ≠ 0 := (hg₀.map (mvpolyPolyDef_18 p K m)).ne_zero
  have h_step_hyp_27092 : Function.Injective fun v => mvpolyPolyDef_18 p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  obtain ⟨hh, h_step_hyp_32114, hsum⟩ := h_step_hyp_56518 K q (wittSubspaceDef_902 s l m) (wittSubspaceDef_772 q s l m) (mvpolyPolyDef_18 p K m g₀)
    (fun v => mvpolyPolyDef_18 p K m (θ v)) hq hg' h_step_hyp_27092 (witt_subspace_le_lem_1130 hl) (X 0 ^ wittSubspaceDef_772 q s l m)
        (isHomogeneous_X_pow _ _)
  have h_step_hyp_40868 : mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m = ∑ v, IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K
      (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] (hh v)) *
        (wittWittDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * IsCoeffNatDegTotDegLePred s l m)) := by
    have h := congrArg (fun f => IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K
        (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] f)) hsum
    simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, coeff_eq_of_witt_lem_38] at h
    rw [mvpolyPolyDef_868, h]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← pow_mul, wittSubspaceDef_902]
  obtain ⟨h_le_hyp_7034, h_le_hyp_7490⟩ := witt_subspace_le_lem_1034 (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hKC : (q - 1) * wittSubspaceDef_902 s l m ≤ wittSubspaceDef_772 q s l m :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (witt_subspace_le_lem_1130 hl)
  have h_eq_hyp_4248 : ((wittSubspaceDef_772 q s l m - (q - 1) * wittSubspaceDef_902 s l m : ℕ) : ℝ) =
      wittSubspaceDef_772 q s l m - ((q : ℝ) - 1) * ((m + 1) * IsCoeffNatDegTotDegLePred s l m) := by
    rw [Nat.cast_sub hKC, Nat.cast_mul, Nat.cast_sub hq]
    unfold wittSubspaceDef_902
    push_cast
    ring
  have h_step_hyp_48184 : ∀ τ : CoreArithmeticNs2806 r → ℝ, (∀ x, 0 ≤ τ x) →
      ∑ v, IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] (hh v)) *
          (((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * IsCoeffNatDegTotDegLePred s l
              m - N₀) * R v) ∈
        IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K τ ((wittSubspaceDef_772 q s l m + IsCoeffNatDegTotDegLePred s l m) * wittSubspaceDef_260 q r τ -
          wittSubspaceDef_568 r s l m * τ CoreArithmeticNs2806.beta) := by
    intro τ hτ
    refine Submodule.sum_mem _ fun v _ =>
        witt_subspace_mem_lem_394 (witt_subspace_mem_lem_190 (witt_subspace_mem_of_mvpoly_poly_lem_134 (q := q) (h_step_hyp_32114 v)) (h_deg_hyp_20 τ hτ v)) ?_
    rw [h_eq_hyp_4248]
    nlinarith
  refine ⟨_, ?_, witt_subspace_mem_lem_394 (h_step_hyp_48184 1 fun _ => zero_le_one) ?_, h_step_hyp_48184⟩
  · rw [h_step_hyp_40868, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun v _ => ?_
    have hτ1 : ∀ l : CoreArithmeticNs2806 r, (0 : ℝ) ≤ (1 : CoreArithmeticNs2806 r → ℝ) l := fun _ => zero_le_one
    have hy := witt_subspace_prop_of_witt_lem_22 (m := m) hW hτ1 hq g₀ θ v
    have hw := core_arithmetic_exists_lem_718 v 1 _ (mul_nonneg polynomial_rings_eq_lem_774 (witt_subspace_le_lem_1144 hτ1)) hτ1 hy
    obtain ⟨-, hL, hx1, -⟩ := coeff_mem_of_witt_lem_30 hW hτ1 hq (θ v) hy hw (h_step_hyp_41574 1 hτ1)
      (witt_prop_lem_38 hW hτ1 hq (wittSubspaceDef_242 q m) c' g₀ θ s₀ n₀ M)
    have h1 := hRoot p K r m k q g₀ θ v (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) 0 c' Y
        (w v) P N₀
      (IsCoeffNatDegTotDegLePred s l m) _ _ (hw1 v) hsplit hhom hN (by exact_mod_cast witt_subspace_le_lem_664 hq hr hk)
      (mul_nonneg (by nlinarith) (witt_subspace_le_lem_1144 hτ1)) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg polynomial_rings_eq_lem_774 (witt_subspace_le_lem_1144 hτ1))) hL hx1 hw
    have h2 := witt_subspace_mem_of_submodule_lem_40 h1 (witt_subspace_mem_of_mvpoly_poly_lem_134 (q := q) (τ := 1) (h_step_hyp_32114 v))
    have h3 : IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] (hh v)) *
        (wittWittDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * IsCoeffNatDegTotDegLePred s l m)) *
          ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_36 p K r m) P -
        mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.beta ^ wittSubspaceDef_568 r s l m *
          (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] (hh v)) *
            (((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * IsCoeffNatDegTotDegLePred s l
                m - N₀) * R v)) =
        IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] (hh v)) *
          ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * IsCoeffNatDegTotDegLePred s l m)) *
            ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_36 p K r m) P -
          ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀) *
            primeDef_86 p K m P
              ![WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472,
                WittVector.map C (θ v) *
                    (WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) + Y * w v]
              ![0, WittVector.map C c' * matrixLinearDef_780 p K r m
                  (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) 0 *
                w v]) := by
      rw [hR v]
      ring
    rw [h3]
    refine SetLike.le_def.1 (mul_le_mul' le_rfl ?_) h2
    exact fun x hx => witt_subspace_mem_lem_394 hx h_le_hyp_7034
  · simp only [Pi.one_apply, mul_one]
    have : (0 : ℝ) ≤ wittSubspaceDef_568 r s l m := Nat.cast_nonneg _
    linarith

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

end
