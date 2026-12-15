import Proofs.WittSubspace.OneWittPrime22
import Proofs.PolynomialRings.WittSubspaceNs1056PolynomialRings540
import Proofs.WittSubspace.WittSubspaceNs1056WittSubspaceMemPart2

noncomputable section
namespace Arithmetic2.Flat.One
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (PolynomialRingsNs1116 WittSubspaceNs864)

namespace WittSubspaceNs228

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

variable (p K ι m) in
def WittSubspaceDegreesNs4 (ω : ι → ℝ) (lam : ℝ) (x : WittVector p (CoreArithmeticNs16 K (wittPrimeDef_22 ι m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) K ω (lam * p ^ j / p ^ m)

theorem witt_subspace_mem_lem_394 {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoreArithmeticNs16 K (wittPrimeDef_22 ι m)} (h : Q ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hγ

theorem WittSubspaceDegreesNs4.mono {ω : ι → ℝ} {lam h_step_hyp_60558 : ℝ} {x : WittVector p (CoreArithmeticNs16 K (wittPrimeDef_22 ι m))}
    (h : WittSubspaceDegreesNs4 p K ι m ω lam x) (hle : lam ≤ h_step_hyp_60558) : WittSubspaceDegreesNs4 p K ι m ω h_step_hyp_60558 x := fun j hj =>
  witt_subspace_mem_lem_394 (h j hj) (by gcongr)

variable {ω : ι → ℝ}

theorem WittSubspaceDegreesNs4.mul (hW : WittSubspaceNs864) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (CoreArithmeticNs16 K (wittPrimeDef_22 ι m))}
    (val_fld_4140 : 0 ≤ lam) (h_eq_hyp_9392 : 0 ≤ mu) (hx : WittSubspaceDegreesNs4 p K ι m ω lam x) (hy : WittSubspaceDegreesNs4 p K ι m ω mu y) :
    WittSubspaceDegreesNs4 p K ι m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (wittPrimeDef_22 ι m) m ω hω).1 x y lam mu val_fld_4140 h_eq_hyp_9392 hx hy j hj).1

theorem WittSubspaceDegreesNs4.add (hW : WittSubspaceNs864) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (CoreArithmeticNs16 K (wittPrimeDef_22 ι m))}
    (val_fld_4140 : 0 ≤ lam) (h_eq_hyp_9392 : 0 ≤ mu) (hx : WittSubspaceDegreesNs4 p K ι m ω lam x) (hy : WittSubspaceDegreesNs4 p K ι m ω mu y) :
    WittSubspaceDegreesNs4 p K ι m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (wittPrimeDef_22 ι m) m ω hω).1 x y lam mu val_fld_4140 h_eq_hyp_9392 hx hy j hj).2.1

theorem WittSubspaceDegreesNs4.core_arithmetic_prop_lem_12 (hW : WittSubspaceNs864) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (CoreArithmeticNs16 K (wittPrimeDef_22 ι m))}
    (val_fld_4140 : 0 ≤ lam) (h_eq_hyp_9392 : 0 ≤ mu) (hx : WittSubspaceDegreesNs4 p K ι m ω lam x) (hy : WittSubspaceDegreesNs4 p K ι m ω mu y) :
    WittSubspaceDegreesNs4 p K ι m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (wittPrimeDef_22 ι m) m ω hω).1 x y lam mu val_fld_4140 h_eq_hyp_9392 hx hy j hj).2.2

theorem WittSubspaceDegreesNs4.const (hW : WittSubspaceNs864) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    WittSubspaceDegreesNs4 p K ι m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (wittPrimeDef_22 ι m) m ω hω).2.2.1 c j

theorem WittSubspaceDegreesNs4.threeSiteGhzOrWittVar (hW : WittSubspaceNs864) (hω : ∀ l, 0 ≤ ω l) (l : ι) :
    WittSubspaceDegreesNs4 p K ι m ω (ω l) (threeSiteGhzOrWittVar p (wittPrimeDef_22 ι m) K l) :=
  (hW p K (wittPrimeDef_22 ι m) m ω hω).2.2.2 l rfl

theorem WittSubspaceDegreesNs4.witt_teichmuller_prop_lem_4 (hW : WittSubspaceNs864) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (val_fld_4140 : 0 ≤ lam) {c : CoreArithmeticNs16 K (wittPrimeDef_22 ι m)}
    (hc : c ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) K ω (lam / p ^ m)) : WittSubspaceDegreesNs4 p K ι m ω lam (WittVector.teichmuller p c) :=
  (hW p K (wittPrimeDef_22 ι m) m ω hω).2.1 c lam val_fld_4140 hc

omit [Fact p.Prime] in
theorem WittSubspaceDegreesNs4.coeff_eq_of_mvpoly_poly_lem_16 {lam : ℝ} {x : WittVector p (CoreArithmeticNs16 K (wittPrimeDef_22 ι m))} (h : WittSubspaceDegreesNs4 p K ι m ω lam x) :
    x.coeff 0 ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

theorem WittSubspaceDegreesNs4.pow (hW : WittSubspaceNs864) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (val_fld_4140 : 0 ≤ lam)
    {x : WittVector p (CoreArithmeticNs16 K (wittPrimeDef_22 ι m))} (hx : WittSubspaceDegreesNs4 p K ι m ω lam x) (n : ℕ) :
    WittSubspaceDegreesNs4 p K ι m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := WittSubspaceDegreesNs4.const (ι := ι) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) val_fld_4140 hx

theorem WittSubspaceDegreesNs4.sum_prod_mem_of_mvpoly_poly_lem (hW : WittSubspaceNs864) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (val_fld_4140 : 0 ≤ lam) {τ' : Type}
    (s : Finset τ') (f : τ' → WittVector p (CoreArithmeticNs16 K (wittPrimeDef_22 ι m))) (hf : ∀ i ∈ s, WittSubspaceDegreesNs4 p K ι m ω lam (f i)) :
    WittSubspaceDegreesNs4 p K ι m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := WittSubspaceDegreesNs4.const (ι := ι) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul, add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω val_fld_4140 (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

theorem convex_measure_eq_of_tendsto_log_lem [CharP K p] (hInv : PolynomialRingsNs1116) (y : WittVector p (CoreArithmeticNs16 K (wittPrimeDef_22 ι m))) :
    ∃ w : WittVector p (CoreArithmeticNs16 K (wittPrimeDef_22 ι m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      ∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → WittSubspaceDegreesNs4 p K ι m ω lam y →
        WittSubspaceDegreesNs4 p K ι m ω (m * lam) w := by
  classical
  obtain ⟨w, h1, h2, -⟩ := hInv p K (wittPrimeDef_22 ι m) m y
  exact ⟨w, h1, fun ω lam val_fld_4140 hω hy j hj => h2 ω lam val_fld_4140 hω hy j hj⟩

end Algebra

section h_step_hyp_13046
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

variable (ι m) in
abbrev IsPrimeCoeffLtPred (y : ι) : ConvexMeasureNs106 (wittPrimeDef_22 ι m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem witt_subspace_eq_lem_812 (y : ι) (N : ℕ) :
    IsPolynomialRingsExistsPred102 p (wittPrimeDef_22 ι m) K (X y) ^ N =
      monomial (Finsupp.single (IsPrimeCoeffLtPred ι m y) (p ^ m * N)) 1 := by
  have h : IsPolynomialRingsExistsPred102 p (wittPrimeDef_22 ι m) K (X y) = X (IsPrimeCoeffLtPred ι m y) ^ p ^ m := by
    simp [IsPolynomialRingsExistsPred102, threeSiteGhzOrWittVar, wittPrimeDef_22, IsPrimeCoeffLtPred]
  rw [h, ← pow_mul, X_pow_eq_monomial]

omit [Fact p.Prime] in
theorem polynomial_rings_eq_of_prime_lem [Fact p.Prime] (y : ι) (N : ℕ) (ω : ι → ℝ) :
    deg_ne_lem p ω (Finsupp.single (IsPrimeCoeffLtPred ι m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]
  simp only [val_iff_lem_160, wittPrimeDef_22, IsPrimeCoeffLtPred]
  push_cast
  field_simp
  ring

theorem matrix_linear_mem_of_mvpoly_poly_lem_12 (ω : ι → ℝ) (y : ι) : IsPolynomialRingsExistsPred102 p (wittPrimeDef_22 ι m) K (X y) ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) K ω (ω y) := by
  have h := witt_subspace_eq_lem_812 (p := p) (K := K) (m := m) y 1
  rw [pow_one] at h
  rw [h]
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), polynomial_rings_eq_of_prime_lem]
  simp

theorem witt_subspace_mem_lem_420 (y : ι) (N : ℕ) {Q R : CoreArithmeticNs16 K (wittPrimeDef_22 ι m)} (ω : ι → ℝ) (γ : ℝ)
    (hQ : Q = IsPolynomialRingsExistsPred102 p (wittPrimeDef_22 ι m) K (X y) ^ N * R) (hmem : Q ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) K ω γ) :
    R ∈ IsSubmoduleAbsLePred p (wittPrimeDef_22 ι m) K ω (γ - N * ω y) := by
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (IsPrimeCoeffLtPred ι m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, witt_subspace_eq_lem_812, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p ω (Finsupp.single (IsPrimeCoeffLtPred ι m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [witt_subspace_le_lem_1044, polynomial_rings_eq_of_prime_lem] at IsPolyCoeffNatDegLePred6
  show deg_ne_lem p ω a ≤ γ - N * ω y
  linarith

end h_step_hyp_13046

end WittSubspaceNs228
end Arithmetic2.Flat.One
