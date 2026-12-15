import Proofs.WittSubspace.WittSubspaceNs1056MatrixLinear134
import Proofs.WittSubspace.WittSubspaceNs1056DegreesWittSubspaceMem
import Proofs.WittSubspace.CoreArithmeticNs1322InverseSumMem314Part2
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs154

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_subspace_mem_of_weighted_homog_lem {m N₀ D : ℕ} {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))}
    (hP : P.IsWeightedHomogeneous (primeDef_202 p (primeDef_54 2 (m + 1))) N₀) (hN : N₀ ≤ p ^ m * D) :
    P ∈ IsSubmoduleAbsLePred p _ K 1 D := by
  refine supp_iff_lem_50.2 fun a ha => ?_
  have hw : Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a = N₀ := hP (mem_support_iff.1 ha)
  have hw' : (N₀ : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * (p : ℝ) ^ v.1.2 := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    push_cast
    simp [primeDef_202, smul_eq_mul]
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [MatrixLinearNs1596.supp_sum_mem_lem_16]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← hw', div_le_iff₀ matrix_linear_eq_lem_7668]
  have : ((N₀ : ℕ) : ℝ) ≤ ((p ^ m * D : ℕ) : ℝ) := Nat.cast_le.2 hN
  push_cast at this
  linarith

theorem matrix_linear_mem_of_submodule_lem_122 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {I : Submodule K (CoreArithmeticNs16 K dep)} {A B : ℝ}
    {s t : CoreArithmeticNs16 K dep} (hs : s ∈ IsSubmoduleAbsLePred p dep K ω B) (ht : t ∈ I * IsSubmoduleAbsLePred p dep K ω A) :
    s * t ∈ I * IsSubmoduleAbsLePred p dep K ω (A + B) := by
  induction ht using Submodule.mul_induction_on' with
  | mem_mul_mem i hi u hu =>
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [mul_comm]; exact witt_subspace_mem_lem_190 hu hs)
  | add x _ z _ hx hz =>
    rw [mul_add]
    exact add_mem hx hz

end WittSubspaceNs154

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace PolynomialRingsNs1116

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

def polynomialRingsDef_540 (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep) where
  F γ := (IsSubmoduleAbsLePred p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := abs_mem_lem_232 (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0)
        (zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := witt_subspace_mem_lem_190 (p := p) ha hb
    show a * b ∈ IsSubmoduleAbsLePred p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

def polynomialRingsDef_1208 (u : ConvexMeasureNs106 dep) : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
      add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end PolynomialRingsNs1116

theorem polynomial_rings_eq_lem_120 : PolynomialRingsNs1116 := by
  intro p _ K _ _ ι dep m y
  refine ⟨Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.wittTeichmullerCoeffDef_6 (m + 1) y, ?_, ?_, ?_⟩
  · rw [Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_teichmuller_coeff_eq_lem_34]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : WittJetPolynomials.LinearRecurrenceNs54 (PolynomialRingsNs1116.polynomialRingsDef_540 p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ IsSubmoduleAbsLePred p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_prop_of_witt_lem_76 (m + 1) hI j hj
    change _ ∈ IsSubmoduleAbsLePred p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_prop_of_witt_lem_76 (Φ := PolynomialRingsNs1116.polynomialRingsDef_1208 K dep u) (m + 1) (D := y)
        (fun i hi => hu i hi) j hj

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

namespace WittSubspaceRelationsNs4

section General
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem matrix_linear_mem_lem_974 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem witt_subspace_mem_lem_418 (ω : ι → ℝ) (c : K) : algebraMap K (CoreArithmeticNs16 K dep) c ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  have h := abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h

theorem witt_subspace_mem_of_submodule_lem_2 (N : Submodule K (CoreArithmeticNs16 K dep)) {c c' : ℝ} (h : c ≤ c') {x : CoreArithmeticNs16 K dep}
    (hx : x ∈ N * IsSubmoduleAbsLePred p dep K 1 c) : x ∈ N * IsSubmoduleAbsLePred p dep K 1 c' :=
  Submodule.mul_le.2 (fun _ hu _ core_arithmetic_eq_lem_15176 => Submodule.mul_mem_mul hu (matrix_linear_mem_lem_974 h core_arithmetic_eq_lem_15176)) hx

omit [Fact p.Prime] in
theorem witt_subspace_mem_of_submodule_lem_26 (N N' : Submodule K (CoreArithmeticNs16 K dep)) {c : ℝ} {x : CoreArithmeticNs16 K dep}
    (hx : x ∈ N * IsSubmoduleAbsLePred p dep K 1 c) :
    x ∈ (N' ⊔ N) * IsSubmoduleAbsLePred p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ core_arithmetic_eq_lem_15176 => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) core_arithmetic_eq_lem_15176) hx

theorem matrix_linear_mem_of_submodule_lem_122 (N : Submodule K (CoreArithmeticNs16 K dep)) {c c' : ℝ} {x y : CoreArithmeticNs16 K dep}
    (hx : x ∈ N * IsSubmoduleAbsLePred p dep K 1 c) (hy : y ∈ IsSubmoduleAbsLePred p dep K 1 c') :
        x * y ∈ N * IsSubmoduleAbsLePred p dep K 1 (c + c') := by
  have h : N * IsSubmoduleAbsLePred p dep K 1 c * IsSubmoduleAbsLePred p dep K 1 c' ≤ N * IsSubmoduleAbsLePred p dep K 1 (c + c') := by
    rw [mul_assoc]
    exact Submodule.mul_le.2 fun u hu v core_arithmetic_eq_lem_15176 =>
      Submodule.mul_mem_mul hu (Submodule.mul_le.2 (fun f hf g hg => witt_subspace_mem_lem_190 hf hg) core_arithmetic_eq_lem_15176)
  exact h (Submodule.mul_mem_mul hx hy)

theorem sum_mem_lem_860 {x y : CoreArithmeticNs16 K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ IsSubmoduleAbsLePred p dep K 1 c)
    (hy : y ∈ IsSubmoduleAbsLePred p dep K 1 c) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) ∈ IsSubmoduleAbsLePred p dep K 1 (n * c) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine matrix_linear_mem_lem_974 ?_ (witt_subspace_mem_lem_190 (abs_mem_lem_232 hx i) (abs_mem_lem_232 hy (n - 1 - i)))
  have h : (i : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hc

end General

theorem witt_subspace_le_lem_838 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * wittSubspaceDef_568 r s l m + wittSubspaceDef_242 q m * wittSubspaceDef_852 s l m +
        wittSubspaceDef_852 s l m * (wittSubspaceDef_242 q m + (r ^ 2 + 1) * r ^ 2 + 1) + κ ≤ wittMvpolyPolyDef_10 q r s l m κ := by
  unfold wittMvpolyPolyDef_10
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hg : wittSubspaceDef_568 r s l m ≤ MatrixLinearNs1090 m * (r * l) :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hG : wittSubspaceDef_852 s l m ≤ MatrixLinearNs1090 m * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hC : 2 * (MatrixLinearNs1090 m * l) ≤ wittSubspaceDef_902 s l m := by
    unfold wittSubspaceDef_902 IsCoeffNatDegTotDegLePred
    nlinarith [Nat.zero_le (MatrixLinearNs1090 m * s)]
  have h_step_hyp_51420 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h_le_hyp_2672 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hΨ : (r ^ 2 + 1) * r ^ 2 ≤ 2 * r ^ 4 := by nlinarith [Nat.one_le_pow 2 r (by omega)]
  have h1 : 2 * wittSubspaceDef_568 r s l m ≤ r ^ 4 * wittSubspaceDef_902 s l m := by
    calc 2 * wittSubspaceDef_568 r s l m ≤ r * (2 * (MatrixLinearNs1090 m * l)) := by nlinarith
      _ ≤ r ^ 4 * wittSubspaceDef_902 s l m := Nat.mul_le_mul h_step_hyp_51420 hC
  have h2 : wittSubspaceDef_852 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ r ^ 4 * wittSubspaceDef_902 s l m := by
    calc wittSubspaceDef_852 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ MatrixLinearNs1090 m * l * (2 * r ^ 4) := Nat.mul_le_mul hG hΨ
      _ = r ^ 4 * (2 * (MatrixLinearNs1090 m * l)) := by ring
      _ ≤ r ^ 4 * wittSubspaceDef_902 s l m := Nat.mul_le_mul_left _ hC
  have h3 : wittSubspaceDef_852 s l m ≤ r ^ 4 * wittSubspaceDef_902 s l m :=
    (hG.trans (by omega)).trans (Nat.le_mul_of_pos_left _ h_le_hyp_2672)
  set Y := wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 1 q s l m κ (1 + 1) with hY
  have hY' : absDef_218 1 q s l m κ (1 + 1) = 64 * (wittSubspaceDef_772 q s l m + κ + 1) := by
    simp [absDef_218, absDef_384]
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h_le_hyp_11368 : r ^ 4 * wittSubspaceDef_902 s l m ≤ q * r ^ 4 * Y :=
    calc r ^ 4 * wittSubspaceDef_902 s l m ≤ q * r ^ 4 * wittSubspaceDef_902 s l m := by nlinarith
      _ ≤ q * r ^ 4 * Y := Nat.mul_le_mul_left _ (by omega)
  have h_mem_hyp_2592 : wittSubspaceDef_772 q s l m + κ ≤ q * r ^ 4 * Y :=
      (show wittSubspaceDef_772 q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : wittSubspaceDef_242 q m * wittSubspaceDef_852 s l m = wittSubspaceDef_772 q s l m := rfl
  have e : wittSubspaceDef_852 s l m * (wittSubspaceDef_242 q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      wittSubspaceDef_772 q s l m + wittSubspaceDef_852 s l m * ((r ^ 2 + 1) * r ^ 2) + wittSubspaceDef_852 s l m := by
    rw [← hA]; ring
  rw [hA, e, show IsCardLePred44 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold IsCardLePred44; ring]
  omega

end WittSubspaceRelationsNs4

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

namespace WittSubspaceNs244

section core_arithmetic_eq_lem_6186
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem witt_subspace_mem_lem_182 {x y : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω x) (h : x ≤ y) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω y :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem witt_subspace_mem_of_submodule_lem_22 {M M' N N' : Submodule K (CoreArithmeticNs16 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : CoreArithmeticNs16 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem witt_subspace_mem_lem_394 {x y : ℝ} (h : x ≤ y) : IsSubmoduleAbsLePred p dep K ω x ≤ IsSubmoduleAbsLePred p dep K ω y :=
  fun _ hQ => witt_subspace_mem_lem_182 hQ h

end core_arithmetic_eq_lem_6186

section card_eq_lem_300
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_subspace_mem_lem_518 {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X y) ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 1 := by
  simpa using WittSubspaceNs372.matrix_linear_mem_lem_370 (witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

end card_eq_lem_300

section matrix_eq_zero_lem_164
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact p.Prime] in
theorem witt_subspace_mem_of_submodule_lem_24 {ι κ φ : Type} {n k : ℕ} {rr : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n} {j : ℕ} {x : CoreArithmeticNs16 K fun _ : ι => n}
    (h1 : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k) (h2 : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ submoduleAbsDef_20 p K n k rr ⊔ Arithmetic2.null p K n k rr τ γ U j) *
      IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic2.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic2.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

end matrix_eq_zero_lem_164

theorem witt_subspace_le_lem_780 {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * IsCardLePred44 1 q r s l m κ ≤ IsCardLePred44 d q r s l m κ ∧
    2 * wittMvpolyPolyDef_10 q r s l m κ + wittSubspaceDef_568 r s l m + κ + wittSubspaceDef_772 q s l m ≤ IsCardLePred44 1 q r s l m κ / 2 ∧
    wittSubspaceDef_852 s l m + 2 * wittMvpolyPolyDef_10 q r s l m κ ≤ IsCardLePred44 1 q r s l m κ := by
  have hB : absDef_218 1 q s l m κ (1 + 1) ≤ absDef_218 d q s l m κ (d + 1) := by
    simp only [absDef_218]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num)
        (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ absDef_218 1 q s l m κ (1 + 1) := by
    simp only [absDef_218, absDef_384]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : wittSubspaceDef_852 s l m ≤ wittSubspaceDef_772 q s l m := by
    unfold wittSubspaceDef_772 wittSubspaceDef_242; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h_le_hyp_8330 : wittSubspaceDef_568 r s l m ≤ r * wittSubspaceDef_902 s l m := by
    have h1 : wittSubspaceDef_568 r s l m ≤ r * (MatrixLinearNs1090 m * l) := by
      unfold wittSubspaceDef_568
      calc MatrixLinearNs1090 m * ((r - 1) * l - (s + 1) * r) ≤ MatrixLinearNs1090 m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (MatrixLinearNs1090 m * l) := by ring
    have h2 : MatrixLinearNs1090 m * l ≤ wittSubspaceDef_902 s l m := by
      unfold wittSubspaceDef_902 IsCoeffNatDegTotDegLePred
      have e : 2 * MatrixLinearNs1090 m * (l + s) = MatrixLinearNs1090 m * l + (MatrixLinearNs1090 m * l + 2 * MatrixLinearNs1090 m * s) := by ring
      calc MatrixLinearNs1090 m * l ≤ 2 * MatrixLinearNs1090 m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * MatrixLinearNs1090 m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 1 q s l m κ (1 + 1) with hX₁
  have h_step_hyp_51420 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h_le_hyp_8214 : wittSubspaceDef_568 r s l m ≤ r ^ 4 * X₁ := h_le_hyp_8330.trans (Nat.mul_le_mul h_step_hyp_51420 (by omega))
  have h_le_hyp_14620 : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have h_eq_hyp_1520 : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : IsCardLePred44 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [IsCardLePred44, hX₁]; ring
  have hSd : IsCardLePred44 d q r s l m κ = 100 * d * q * r ^ 4 *
      (wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 d q s l m κ
        (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold wittMvpolyPolyDef_10; rw [hS1]; omega
  · unfold wittMvpolyPolyDef_10; rw [hS1]; omega

end WittSubspaceNs244

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056

end

end
