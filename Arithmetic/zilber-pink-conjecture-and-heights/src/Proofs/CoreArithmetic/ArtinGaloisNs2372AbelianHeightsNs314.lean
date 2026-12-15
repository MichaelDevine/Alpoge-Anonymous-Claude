import Proofs.ComplexAnalytic.ArtinGaloisNs2372IdealIdeal
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs2372
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a n R : ℕ} {z : V a} {j : Fin a} {ξ : ℂ} {M T : CombinatoricsGraphNs978 n}

def AbelianHeightsNs314 {l k : Type} (c : ℝ) (M : Matrix l k ℂ) : Prop := ∀ i j, ‖M i j‖ ≤ c
theorem AbelianHeightsNs314.mono {l k : Type} {c c' : ℝ} {M : Matrix l k ℂ} (h : AbelianHeightsNs314 c M) (u : c ≤ c') : AbelianHeightsNs314 c' M := fun i j => (h i j).trans u
theorem AbelianHeightsNs314.mul {l k : Type} {t : ℕ} {c c' : ℝ} {M : Matrix l (Fin t) ℂ} {M' : Matrix (Fin t) k ℂ} (h : AbelianHeightsNs314 c M) (h' : AbelianHeightsNs314 c' M') (u : t ≤ R)
    (p : 0 ≤ c) (p' : 0 ≤ c') : AbelianHeightsNs314 (R * (c * c')) (M * M') := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le_of_le _ (n := fun _ => c * c') fun s _ => (norm_mul_le _ _).trans (mul_le_mul (h i s) (h' s j) (norm_nonneg _) p)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 u) (mul_nonneg p p')
theorem matrix_lt_lem_32 : AbelianHeightsNs314 1 (1 : CombinatoricsGraphNs978 n) := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
theorem core_arithmetic_eq_of_matrix_lem_842 {l k : Type} {t : ℕ} {P : V a → Matrix l (Fin t) ℂ} {Q : V a → Matrix (Fin t) k ℂ} (p : ∀ i j, AnalyticAt ℂ (P · i j) z)
    (q : ∀ i j, AnalyticAt ℂ (Q · i j) z) (i : l) (j : k) : AnalyticAt ℂ (fun w => (P w * Q w) i j) z := by
  simp only [Matrix.mul_apply]; exact Finset.analyticAt_fun_sum _ fun s _ => (p i s).mul (q s j)
theorem matrix_linear_eq_lem_4970 (j : Fin a) : AnalyticAt ℂ (fun w : V a => w j) z := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt z
def WittSubspaceNs304 (M : CombinatoricsGraphNs978 n) (ξ : ℂ) : CombinatoricsGraphNs978 n := 1 + ξ • M + (ξ * (ξ - 1) * 2⁻¹) • (M * M)
theorem artin_galois_eq_lem_10166 (h : M ^ 3 = 0) (ξ η : ℂ) : WittSubspaceNs304 M (ξ + η) = WittSubspaceNs304 M ξ * WittSubspaceNs304 M η := by
  have h3 : M * (M * M) = 0 := by rw [← h, pow_three]
  simp only [WittSubspaceNs304, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, h3, mul_zero, smul_zero, add_zero]
  module
theorem exp_norm_le_lem_104 (h : Commute T M) (ξ : ℂ) : Commute T (WittSubspaceNs304 M ξ) :=
  ((Commute.one_right _).add_right (h.smul_right _)).add_right ((h.mul_right h).smul_right _)
theorem sum_exists_lem_152 (b : ContainsSpecialLinear R) (u : n ≤ R) (h : AbelianHeightsNs314 (2 * R) M) {t : ℝ} (p : 0 ≤ t) (x : ‖ξ‖ ≤ 6 + t) : AbelianHeightsNs314 (R ^ 4 * Real.exp (2 * t)) (WittSubspaceNs304 M ξ) := fun i k => by
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have s := Real.add_one_le_exp t
  have e : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [two_mul, Real.exp_add]
  generalize Real.exp t = σ at s e
  have x1 : ‖ξ‖ ≤ 7 * σ := by linarith
  have core_arithmetic_le_lem_5742 : ‖ξ - 1‖ ≤ 7 * σ := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have s1 : 1 ≤ σ := by linarith
  have matrix_linear_le_lem_238 : (R : ℝ) ≤ R ^ 3 := le_self_pow₀ (by linarith) (by decide)
  have core_arithmetic_le_lem_1694 : ‖ξ‖ * ‖M i k‖ ≤ 7 * (σ * σ) * (2 * R ^ 3) := mul_le_mul (by nlinarith) ((h i k).trans (by linarith)) (norm_nonneg _) (by positivity)
  have y2 : ‖ξ‖ * ‖ξ - 1‖ * 2⁻¹ * ‖(M * M) i k‖ ≤ 7 * σ * (7 * σ) * 2⁻¹ * (R * (2 * R * (2 * R))) := by
    gcongr; exact h.mul h u (by positivity) (by positivity) i k
  have sumDef_200 : 1 ≤ σ * σ * R ^ 3 := one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
  simp only [WittSubspaceNs304, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e]
  refine norm_add₃_le.trans ?_
  simp only [norm_mul, norm_inv, Complex.norm_ofNat]
  nlinarith [matrix_lt_lem_32 i k]
theorem matrixLinearDef_20 (b : ContainsSpecialLinear R) (u : n ≤ R) {N : Fin a → CombinatoricsGraphNs978 n} (h : ∀ j, N j ^ 3 = 0 ∧ (∀ l, Commute (N j) (N l)) ∧ AbelianHeightsNs314 (2 * R) (N j)) (S : Finset (Fin a)) :
    ∃ Θ : V a → CombinatoricsGraphNs978 n, (∀ z w, Θ (z + w) = Θ z * Θ w) ∧ (∀ j ξ, Θ (Pi.single j ξ) = if j ∈ S then WittSubspaceNs304 (N j) ξ else 1) ∧ (∀ j z, Commute (N j) (Θ z)) ∧
      (∀ z i k, AnalyticAt ℂ (Θ · i k) z) ∧ Θ 0 = 1 ∧
        ∀ z (t : Fin a → ℝ), (∀ j, 0 ≤ t j ∧ ‖z j‖ ≤ 6 + t j) → AbelianHeightsNs314 ((R ^ 5) ^ S.card * Real.exp (2 * ∑ j ∈ S, t j)) (Θ z) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp, by simp, by simp, fun _ _ _ => analyticAt_const, rfl, fun _ _ _ => by simpa using matrix_lt_lem_32⟩
  | insert l S c v =>
    obtain ⟨Θ, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := v
    refine ⟨fun z => WittSubspaceNs304 (N l) (z l) * Θ z, fun z w => ?_, fun j ξ => ?_, fun j z => (exp_norm_le_lem_104 ((h j).2.1 l) _).mul_right (h3 j z),
      fun z => core_arithmetic_eq_of_matrix_lem_842 (fun i k => ?_) (h4 z), by simp [WittSubspaceNs304, h5], fun z t x => ?_⟩
    · simp only [Pi.add_apply, artin_galois_eq_lem_10166 (h l).1, h1]
      exact (exp_norm_le_lem_104 (h3 l z).symm _).symm.mul_mul_mul_comm _ _
    · by_cases e : j = l
      · subst e; simp [h2, c]
      · simp [h2, e, Ne.symm e, show WittSubspaceNs304 (N l) 0 = 1 by simp [WittSubspaceNs304]]
    · exact (analyticAt_const.add ((matrix_linear_eq_lem_4970 l).mul analyticAt_const)).add
        ((((matrix_linear_eq_lem_4970 l).mul ((matrix_linear_eq_lem_4970 l).sub analyticAt_const)).mul analyticAt_const).mul analyticAt_const)
    · refine ((sum_exists_lem_152 b u (h l).2.2 (x l).1 (x l).2).mul (core_arithmetic_eq_lem_23628 z t x) u (by positivity) (by positivity)).mono (le_of_eq ?_)
      rw [card_insert_of_notMem c, sum_insert c, mul_add, Real.exp_add]; ring
theorem zmodZmodDef {X : Type} {H : V a → X} (p : ∀ z ∈ U a, ∀ j, H (z + Pi.single j 1) = H z) (c : z ∈ U a) :
    ∃ w ∈ U a, (∀ j, (w j).im = (z j).im) ∧ (∀ j, |(w j).re| ≤ 1) ∧ H w = H z := by
  have u : ∀ k : V a, (∀ j, (k j).im = 0) → ∀ z ∈ U a, z + k ∈ U a := fun k x z y j => by simpa [x] using y j
  let Λ : AddSubgroup (V a) :=
    { carrier := {k | (∀ j, (k j).im = 0) ∧ ∀ z ∈ U a, H (z + k) = H z}
      zero_mem' := by simp
      add_mem' := fun x y => ⟨by simp [x.1, y.1], fun z c => by rw [← add_assoc, y.2 _ (u _ x.1 z c), x.2 z c]⟩
      neg_mem' := fun {k} x => ⟨by simp [x.1], fun z c => by rw [← x.2 _ (u (-k) (by simp [x.1]) z c), neg_add_cancel_right]⟩ }
  have k : ∑ j, (-round (z j).re) • (Pi.single j 1 : V a) ∈ Λ := Λ.sum_mem fun j _ => Λ.zsmul_mem
    ⟨fun l => by rw [Pi.single_apply]; split_ifs <;> rfl, fun z c => p z c j⟩ _
  refine ⟨_, u _ k.1 z c, fun j => by rw [Pi.add_apply, add_im, k.1, add_zero], fun j => ?_, k.2 z c⟩
  simpa [Finset.sum_apply, Pi.single_apply, ← sub_eq_add_neg] using (abs_sub_round (z j).re).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
theorem matrix_linear_lt_lem_356 (η : ℂ) : update z j (ξ + η) = update z j ξ + Pi.single j η := funext fun l => by
  by_cases c : l = j
  exacts [by subst c; simp, by simp [c]]
theorem core_arithmetic_eq_lem_16996 {W : V a → CombinatoricsGraphNs978 n} (p : ∀ z ∈ U a, W (z + Pi.single j 1) = T * W z) (c : z ∈ U a) (i k : Fin n) (r : ℕ) (x : -(3 / 4) < ξ.im) :
    (fwdDiff 1)^[r] (idealIdealDef (W · i k) z j) ξ = ((T - 1) ^ r * W (update z j ξ)) i k := by
  induction r generalizing ξ with
  | zero => simp [idealIdealDef]
  | succ r h =>
    rw [iterate_succ_apply', fwdDiff, h x, h (by simpa using x), matrix_linear_lt_lem_356, p _ (complex_analytic_eventually_lem_36 c j x), pow_succ, mul_assoc, sub_mul, mul_sub, one_mul, Matrix.sub_apply]
theorem core_arithmetic_eq_lem_888 {Y : ℕ} (h : 10 ≤ Y) : 9 * (Y ^ 2 + 1) ≤ 2 ^ Y := by
  induction Y, h using Nat.le_induction with
  | base => norm_num
  | succ Y h u => rw [pow_succ 2]; nlinarith
open PolynomialRingsNs274 in
theorem abelian_heights_le_lem_14 (b : ContainsSpecialLinear R) (h : a ≤ R) : ∃ X L : ℕ, R ≤ X ∧ absDef_436 3 (3 + 2 * R + 9) ≤ X ∧ (R ^ 5) ^ a ≤ X ∧ 3 ^ (8 * R ^ 2) ≤ X ∧
    X ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L ∧ a * L * R + a * (R * R) + a * ((3 * (2 * R + 2) + 1 + 3) * R) ≤ A 1 R := by
  have b' : 65536 ≤ R := b
  have t : ∀ {x y}, x ≤ y → 2 ^ x ≤ tensorPower y := fun l => artin_galois_le_of_nat_deg_lem (by omega) (by omega)
  have s := sqrt_norm_sum_le_lem R
  have matrix_linear_le_lem_238 : R ^ 3 ≤ tensorPower R := artin_galois_le_of_nat_deg_lem (by omega) (by omega)
  have val_fld_864 : R ^ 5 ≤ tensorPower R := artin_galois_le_of_nat_deg_lem (by omega) (by omega)
  have core_arithmetic_le_lem_5742 : tensorPower (tensorPower R) ≤ tensorPower^[4] R := polynomial_rings_le_lem_1484 (k := 2) (by decide) R
  have x1 : tensorPower R ≤ tensorPower^[4] R := polynomial_rings_le_lem_1484 (k := 1) (by decide) R
  have x0 := matrix_linear_exists_lem_1464 R
  have core_arithmetic_le_lem_5120 : tensorPower^[4] (tensorPower^[4] R) ≤ A 1 R := mvpoly_poly_le_lem_174 (k := 8) b
  have k : absDef_436 3 (3 + 2 * R + 9) ≤ tensorPower^[4] R := t (t (t (show 3 + 2 * R + 9 ≤ tensorPower R by nlinarith)))
  generalize tensorPower^[4] R = X at x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5120 k
  have z : X ^ (a + 13) ≤ tensorPower X := artin_galois_le_of_nat_deg_lem (by omega) (by nlinarith)
  refine ⟨X, (tensorPower X + R) ^ 2, x0.trans x1, k, (artin_galois_le_of_nat_deg_lem (by omega) (by omega)).trans core_arithmetic_le_lem_5742, (artin_galois_le_of_nat_deg_lem (by omega) (by nlinarith)).trans core_arithmetic_le_lem_5742, ?_, le_trans ?_ core_arithmetic_le_lem_5120⟩
  · refine (Nat.mul_le_mul (z.trans Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left (core_arithmetic_eq_lem_888 (by omega)) a)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left (tensorPower X + R) h])
  · have core_arithmetic_le_lem_1694 := matrix_linear_exists_lem_1464 X
    have y2 : tensorPower X + R ≤ tensorPower (tensorPower X) := by nlinarith [sqrt_norm_sum_le_lem (tensorPower X)]
    have h_val_hyp_172 : (tensorPower X + R) ^ 2 ≤ tensorPower (tensorPower (tensorPower X)) := artin_galois_le_of_nat_deg_lem (by omega) (by omega)
    have IsWittSubspaceLtPred50 : 7 * R ≤ tensorPower (tensorPower (tensorPower X)) := le_trans (by nlinarith) h_val_hyp_172
    show _ ≤ tensorPower (tensorPower (tensorPower (tensorPower X)))
    generalize (tensorPower X + R) ^ 2 = L at h_val_hyp_172
    generalize tensorPower (tensorPower (tensorPower X)) = W at h_val_hyp_172 IsWittSubspaceLtPred50
    calc _ ≤ W * W * W + W * (W * W) + W * (W * W) := by gcongr <;> omega
      _ = 3 * W ^ 3 := by ring
      _ ≤ W * W ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := (pow_succ' W 3).ge.trans (artin_galois_le_of_nat_deg_lem (by omega) (by omega))

end PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs2372
