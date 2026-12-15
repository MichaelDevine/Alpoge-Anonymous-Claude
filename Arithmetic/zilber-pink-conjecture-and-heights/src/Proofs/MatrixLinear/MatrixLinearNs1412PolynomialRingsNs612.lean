import Proofs.MatrixLinear.MatrixLinearNs1444Rep
import Proofs.CombinatoricsGraph.ArtinGaloisNs1354LogHeightEq
import Proofs.ArtinGalois.PureShimuraBoundsContainsSpecialLinear
import Proofs.CombinatoricsGraph.NMvpolyPolyTot
import Proofs.CoreArithmetic.MatrixLinearNs2644NormIntegralEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs1412
open PureShimura PureShimura.L Matrix
variable {K : Type} [Field K] [CharZero K]
section
variable {n : ℕ} {A E F H H' : CoreArithmeticNs1920 n K} {u v : IsPolynomialRingsEqPred490 n K} {l : ℤ}

def PolynomialRingsNs612 (H : CoreArithmeticNs1920 n K) (v : IsPolynomialRingsEqPred490 n K) : Prop := H *ᵥ H *ᵥ H *ᵥ H *ᵥ H *ᵥ v = (5 : K) • H *ᵥ H *ᵥ H *ᵥ v - (4 : K) • H *ᵥ v
def mvpoly_poly_lin_indep_le_lem (H : CoreArithmeticNs1920 n K) (c : ℤ) (v w : IsPolynomialRingsEqPred490 n K) : IsPolynomialRingsEqPred490 n K := H *ᵥ w + (c : K) • v
def idealSumDef (H : CoreArithmeticNs1920 n K) (l : ℤ) (v : IsPolynomialRingsEqPred490 n K) : IsPolynomialRingsEqPred490 n K :=
  (24 : K)⁻¹ • mvpoly_poly_lin_indep_le_lem H (l ^ 4 - 5 * l ^ 2 + 4) v (mvpoly_poly_lin_indep_le_lem H (l ^ 3 - 5 * l) v (mvpoly_poly_lin_indep_le_lem H (l ^ 2 - 5) v (mvpoly_poly_lin_indep_le_lem H l v v)))
theorem core_arithmetic_eq_lem_6962 (p : PolynomialRingsNs612 H v) (b : |l| ≤ 2) : H *ᵥ idealSumDef H l v = (l : K) • idealSumDef H l v := by
  simp only [idealSumDef, mvpoly_poly_lin_indep_le_lem, mulVec_add, mulVec_smul]
  rw [p]
  obtain ⟨b, c⟩ := abs_le.1 b
  interval_cases l <;> (push_cast; module)
theorem matrix_linear_mem_of_submodule_abs_lem_6 (H : CoreArithmeticNs1920 n K) {W : Submodule K (IsPolynomialRingsEqPred490 n K)} (h : ∀ l : ℤ, |l| ≤ 2 → idealSumDef H l v ∈ W) : v ∈ W := by
  have : v = idealSumDef H (-2) v + (-4 : K) • idealSumDef H (-1) v + (6 : K) • idealSumDef H 0 v + (-4 : K) • idealSumDef H 1 v + idealSumDef H 2 v := by
    simp only [idealSumDef, mvpoly_poly_lin_indep_le_lem, mulVec_add, mulVec_smul]; push_cast; module
  rw [this]
  exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (h _ (by decide)) (W.smul_mem _ (h _ (by decide))))
    (W.smul_mem _ (h _ (by decide)))) (W.smul_mem _ (h _ (by decide)))) (h _ (by decide))
theorem matrix_linear_eq_lem_4746 {μ : K} (c : ∀ v, A *ᵥ H *ᵥ v = H *ᵥ A *ᵥ v) (w : A *ᵥ v = μ • v) : A *ᵥ idealSumDef H l v = μ • idealSumDef H l v := by
  simp only [idealSumDef, mvpoly_poly_lin_indep_le_lem, mulVec_add, mulVec_smul, c, w]; module
theorem matrix_linear_eq_lem_708 {μ : K} (c : ∀ v, A *ᵥ H *ᵥ v = H *ᵥ A *ᵥ v - μ • A *ᵥ v) (w : A *ᵥ v = u) (q : H *ᵥ u = (μ - 2) • u) :
    A *ᵥ idealSumDef H (-2) v = u := by
  simp only [idealSumDef, mvpoly_poly_lin_indep_le_lem, mulVec_add, mulVec_sub, mulVec_smul, c, w, q]; push_cast; module
theorem core_arithmetic_eq_zero_lem_8 (p : PolynomialRingsNs612 H v) (w : H *ᵥ v = (l : K) • v) (b : 2 < |l|) : v = 0 := by
  have z : (((l + 2) * (l + 1) * l * (l - 1) * (l - 2) : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (by
    simp only [ne_eq, mul_eq_zero, not_or]; rcases lt_abs.1 b with b | b <;> omega)
  simp only [PolynomialRingsNs612, w, mulVec_smul] at p
  refine (smul_eq_zero.1 ?_).resolve_left z
  push_cast
  linear_combination (norm := module) p

variable (matrix_linear_eq_lem_9940 : ∀ v, E *ᵥ E *ᵥ E *ᵥ v = 0) (coreArithmeticDef_570 : ∀ v, E *ᵥ F *ᵥ v = F *ᵥ E *ᵥ v + H *ᵥ v)
  (he : ∀ v, H *ᵥ E *ᵥ v = E *ᵥ H *ᵥ v + (2 : K) • E *ᵥ v)
include matrix_linear_eq_lem_9940 coreArithmeticDef_570 he
theorem polynomial_rings_le_lem_2 (v) : E *ᵥ E *ᵥ H *ᵥ v = (-2 : K) • E *ᵥ E *ᵥ v := by
  have := matrix_linear_eq_lem_9940 (F *ᵥ v)
  simp only [coreArithmeticDef_570, he, mulVec_add, mulVec_smul] at this
  rw [matrix_linear_eq_lem_9940, mulVec_zero] at this
  linear_combination (norm := module) (3 : K)⁻¹ • this
theorem matrix_linear_eq_lem_2370 (z : E *ᵥ E *ᵥ v = 0) : H *ᵥ H *ᵥ E *ᵥ v = (3 : K) • H *ᵥ E *ᵥ v - (2 : K) • E *ᵥ v := by
  have : H *ᵥ E *ᵥ E *ᵥ F *ᵥ v = (2 : K) • E *ᵥ E *ᵥ F *ᵥ v := by
    generalize F *ᵥ v = w
    simp only [he, mulVec_add, mulVec_smul, polynomial_rings_le_lem_2 matrix_linear_eq_lem_9940 coreArithmeticDef_570 he]; module
  simp only [coreArithmeticDef_570, he, mulVec_add, mulVec_smul, z, mulVec_zero] at this ⊢
  linear_combination (norm := module) (2 : K)⁻¹ • this
theorem artin_galois_eq_zero_of_mvpoly_poly_lem_112 (z : E *ᵥ v = 0) : H *ᵥ H *ᵥ H *ᵥ v = (3 : K) • H *ᵥ H *ᵥ v - (2 : K) • H *ᵥ v := by
  have e : E *ᵥ F *ᵥ v = H *ᵥ v := by rw [coreArithmeticDef_570, z, mulVec_zero, zero_add]
  refine e ▸ matrix_linear_eq_lem_2370 matrix_linear_eq_lem_9940 coreArithmeticDef_570 he ?_
  simpa only [e, z, mulVec_zero, smul_zero, add_zero] using (he v).symm
theorem matrix_linear_eq_lem_7756 (z : E *ᵥ (H *ᵥ v + (2 : K) • v) = 0) : PolynomialRingsNs612 H v := by
  have k := artin_galois_eq_zero_of_mvpoly_poly_lem_112 matrix_linear_eq_lem_9940 coreArithmeticDef_570 he z
  have k' := congrArg (H *ᵥ ·) k
  simp only [PolynomialRingsNs612, mulVec_add, mulVec_sub, mulVec_smul] at k k' ⊢
  linear_combination (norm := module) k + k'
theorem polynomial_rings_le_lem_12 (v) : E *ᵥ (H *ᵥ H *ᵥ H *ᵥ v + (3 : K) • H *ᵥ H *ᵥ v + (2 : K) • H *ᵥ v) = 0 := by
  have := matrix_linear_eq_lem_2370 matrix_linear_eq_lem_9940 coreArithmeticDef_570 he (v := H *ᵥ v + (2 : K) • v) (by simp only [mulVec_add, mulVec_smul, polynomial_rings_le_lem_2 matrix_linear_eq_lem_9940 coreArithmeticDef_570 he]; module)
  simp only [he, mulVec_add, mulVec_smul] at this ⊢
  linear_combination (norm := module) this
theorem matrix_linear_eq_lem_10522 (v) : PolynomialRingsNs612 H (H *ᵥ v) := by
  have k := artin_galois_eq_zero_of_mvpoly_poly_lem_112 matrix_linear_eq_lem_9940 coreArithmeticDef_570 he (polynomial_rings_le_lem_12 matrix_linear_eq_lem_9940 coreArithmeticDef_570 he v)
  simp only [PolynomialRingsNs612, mulVec_add, mulVec_smul] at k ⊢
  linear_combination (norm := module) k
variable (hf : ∀ v, H *ᵥ F *ᵥ v = F *ᵥ H *ᵥ v - (2 : K) • F *ᵥ v)
include hf
theorem tendsto_norm_eq_lem_4 (z : H *ᵥ H *ᵥ v = 0) : H *ᵥ v = 0 := by
  have h1 : E *ᵥ H *ᵥ v = 0 := by
    have := polynomial_rings_le_lem_12 matrix_linear_eq_lem_9940 coreArithmeticDef_570 he v
    simp only [z, mulVec_add, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (2 : K)⁻¹ • this
  have h2 : E *ᵥ E *ᵥ v = 0 := by
    have := polynomial_rings_le_lem_2 matrix_linear_eq_lem_9940 coreArithmeticDef_570 he v
    rw [h1, mulVec_zero] at this
    linear_combination (norm := module) (2 : K)⁻¹ • this
  have h3 : F *ᵥ H *ᵥ v = 0 := by
    have := matrix_linear_eq_lem_10522 matrix_linear_eq_lem_9940 coreArithmeticDef_570 he (F *ᵥ v)
    simp only [PolynomialRingsNs612, hf, z, mulVec_sub, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (-48 : K)⁻¹ • this
  have h4 : F *ᵥ F *ᵥ v = 0 := by
    have := matrix_linear_eq_lem_10522 matrix_linear_eq_lem_9940 coreArithmeticDef_570 he (F *ᵥ F *ᵥ v)
    simp only [PolynomialRingsNs612, hf, h3, mulVec_sub, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (2880 : K)⁻¹ • this
  have h5 : E *ᵥ E *ᵥ F *ᵥ F *ᵥ v = 0 := by rw [h4, mulVec_zero, mulVec_zero]
  simp only [coreArithmeticDef_570, he, hf, h1, h2, h3, mulVec_add, mulVec_sub, mulVec_smul, mulVec_zero] at h5
  linear_combination (norm := module) (-2 : K)⁻¹ • h5
theorem core_arithmetic_iff_lem_736 (v) : PolynomialRingsNs612 H v := by
  have k := matrix_linear_eq_lem_10522 matrix_linear_eq_lem_9940 coreArithmeticDef_570 he v
  have := tendsto_norm_eq_lem_4 matrix_linear_eq_lem_9940 coreArithmeticDef_570 he hf (v := H *ᵥ H *ᵥ H *ᵥ H *ᵥ v - (5 : K) • H *ᵥ H *ᵥ v + (4 : K) • v) (by
    simp only [PolynomialRingsNs612, mulVec_add, mulVec_sub, mulVec_smul] at k ⊢; linear_combination (norm := module) k)
  simp only [PolynomialRingsNs612, mulVec_add, mulVec_sub, mulVec_smul] at this ⊢
  linear_combination (norm := module) this
end

variable {D : PolynomialRingsNs280}
section
variable {e h f x v : IsPolynomialRingsEqPred490 D.n K} {μ ν : K}
def PolynomialRingsNs1402 (e h f : IsPolynomialRingsEqPred490 D.n K) : Prop := ad D.L K e ^ 3 = 0 ∧ ad D.L K e *ᵥ f = h ∧
  ad D.L K h *ᵥ e = (2 : K) • e ∧ ad D.L K h *ᵥ f = -((2 : K) • f)
omit [CharZero K] in
theorem matrix_linear_eq_lem_12938 (t : ad D.L K e ^ 3 = 0) (v) : ad D.L K e *ᵥ ad D.L K e *ᵥ ad D.L K e *ᵥ v = 0 := by
  rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', t, zero_mulVec]
omit [CharZero K] in
theorem IsCoreArithmeticLtPred24 (t : ad D.L K e *ᵥ f = h) (v) : ad D.L K e *ᵥ ad D.L K f *ᵥ v = ad D.L K f *ᵥ ad D.L K e *ᵥ v + ad D.L K h *ᵥ v := by
  rw [matrix_linear_eq_lem_128, t, add_comm]
omit [CharZero K] in
theorem mvpolyPolyDef_574 (t : ad D.L K h *ᵥ e = μ • e) (v) : ad D.L K h *ᵥ ad D.L K e *ᵥ v = ad D.L K e *ᵥ ad D.L K h *ᵥ v + μ • ad D.L K e *ᵥ v := by
  rw [IsCoreArithmeticLtPred24 t, matrix_linear_eq_zero_lem_1314, smul_mulVec]
omit [CharZero K] in
theorem matrix_linear_eq_lem_3338 (t : ad D.L K h *ᵥ e = μ • e) (s : ad D.L K h *ᵥ v = ν • v) :
    ad D.L K h *ᵥ ad D.L K e *ᵥ v = (ν + μ) • ad D.L K e *ᵥ v := by rw [mvpolyPolyDef_574 t, s, mulVec_smul, add_smul]
omit [CharZero K] in
theorem sum_iff_lem (t : ad D.L K h *ᵥ e = 0) (v) : ad D.L K h *ᵥ ad D.L K e *ᵥ v = ad D.L K e *ᵥ ad D.L K h *ᵥ v := by
  rw [IsCoreArithmeticLtPred24 t, sum_eq_zero_lem_176, zero_mulVec, add_zero]
theorem matrix_linear_eq_zero_lem_1656 (t : PolynomialRingsNs1402 e h f) (v) : PolynomialRingsNs612 (ad D.L K h) v := core_arithmetic_iff_lem_736 (matrix_linear_eq_lem_12938 t.1) (IsCoreArithmeticLtPred24 t.2.1) (mvpolyPolyDef_574 t.2.2.1) (fun v => by
  rw [IsCoreArithmeticLtPred24 t.2.2.2, matrix_linear_eq_lem_11984, matrix_linear_eq_zero_lem_1314, neg_mulVec, smul_mulVec, sub_eq_add_neg]) v
theorem matrix_linear_prop_lem_434 (t : ad D.L K e ^ 3 = 0) (s : (ad D.L K e * ad D.L K e) *ᵥ f = (-2 : K) • e) :
    PolynomialRingsNs1402 e (ad D.L K e *ᵥ f) (idealSumDef (ad D.L K (ad D.L K e *ᵥ f)) (-2) f) := by
  have w : ad D.L K (ad D.L K e *ᵥ f) *ᵥ e = (2 : K) • e := by rw [matrix_eq_lem_1910, mulVec_mulVec, s, neg_smul, neg_neg]
  refine ⟨t, matrix_linear_eq_lem_708 (fun v => eq_sub_of_add_eq (mvpolyPolyDef_574 w v).symm) rfl (by rw [matrix_linear_eq_zero_lem_986, sub_self, zero_smul]), w, ?_⟩
  rw [core_arithmetic_eq_lem_6962 (matrix_linear_eq_lem_7756 (matrix_linear_eq_lem_12938 t) (IsCoreArithmeticLtPred24 rfl) (mvpolyPolyDef_574 w) (by rw [mulVec_add, mulVec_smul, ← mvpolyPolyDef_574 w, matrix_linear_eq_zero_lem_986])) (by decide)]
  push_cast; module
theorem log_prop_of_val_lem (t : PolynomialRingsNs1402 e h f) (o : ∀ l : ℤ, -1 ≤ l → ∀ w, ad D.L K h *ᵥ w = (l : K) • w → w ⬝ᵥ matrix_linear_mem_lem_2370 D.L K *ᵥ x = 0) :
    ad D.L K h *ᵥ x = (2 : K) • x := by
  refine sub_eq_zero.1 (MatrixLinearNs1452.MatrixLinearNs1444.polynomial_rings_dvd_of_mvpoly_poly_lem (det_ne_zero_lem_14 D.mem) fun v => ?_)
  refine matrix_linear_mem_of_submodule_abs_lem_6 (ad D.L K h) (W := LinearMap.ker ((dotProductBilin K K).flip _)) fun l b => ?_
  have g := core_arithmetic_eq_lem_6962 (matrix_linear_eq_zero_lem_1656 t v) b
  show idealSumDef _ l v ⬝ᵥ _ = 0
  generalize idealSumDef _ l v = w at g
  have k := matrix_eq_lem_1636 (L := D.L) h w x
  rw [g, smul_dotProduct] at k
  rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← neg_eq_iff_eq_neg.2 k]
  rcases (abs_le.1 b).1.eq_or_lt with rfl | c
  · push_cast; module
  · rw [o l c w g]; module
theorem matrix_linear_prop_of_mvpoly_poly_lem_2 {h₁ h₂ : IsPolynomialRingsEqPred490 D.n K} {l₁ l₂ : ℤ} (t : ad D.L K e *ᵥ f = h) (p₁ : ∀ v, PolynomialRingsNs612 (ad D.L K h₁) v) (p₂ : ∀ v, PolynomialRingsNs612 (ad D.L K h₂) v)
    (w₁ : ad D.L K h₁ *ᵥ e = (2 : K) • e) (w₂ : ad D.L K h₂ *ᵥ f = (-2 : K) • f) (v₁ : ad D.L K h₁ *ᵥ v = (l₁ : K) • v)
    (v₂ : ad D.L K h₂ *ᵥ v = (l₂ : K) • v) (b₁ : 0 < l₁) (b₂ : l₂ < 0) : ad D.L K h *ᵥ v = 0 := by
  have := IsCoreArithmeticLtPred24 t v
  rw [core_arithmetic_eq_zero_lem_8 (l := l₁ + 2) (p₁ (ad D.L K e *ᵥ v)) (by push_cast; exact matrix_linear_eq_lem_3338 w₁ v₁) (lt_abs.2 (.inl (by omega))),
    core_arithmetic_eq_zero_lem_8 (l := l₂ + -2) (p₂ (ad D.L K f *ᵥ v)) (by push_cast; exact matrix_linear_eq_lem_3338 w₂ v₂) (lt_abs.2 (.inr (by omega))), mulVec_zero, mulVec_zero, zero_add] at this
  exact this.symm
end

open PureShimuraBounds.B PureShimuraBounds.B.ArtinGaloisNs1354 Finset
open CoreArithmeticNs1418 (E)
variable {R Q j k a : ℕ} {e x v w : IsPolynomialRingsEqPred490 D.n ℚ} {q : ℚ}
theorem matrix_linear_eq_lem_12876 (h : PolynomialRingsNs410 R q) : AbelianHeightsNs252 R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, K.MatrixLinearNs2644.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := K.MatrixLinearNs2644.core_arithmetic_eq_lem_90 p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ K.MatrixLinearNs2644.den p1 c' e']
open Polynomial in
theorem matrix_linear_ne_zero_lem_686 (h : AbelianHeightsNs252 R q) : PolynomialRingsNs410 R q := by
  have a0 : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  refine ⟨C (q.den : ℤ) * X + C (-q.num), fun z => a0 ((leadingCoeff_linear a0).symm.trans (leadingCoeff_eq_zero.2 z)),
    natDegree_linear_le.trans (q.den_pos.trans_le h.2), fun i => ?_, by simp⟩
  have := h.1
  have := h.2
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C, Int.abs_eq_natAbs]
  split_ifs <;> omega
theorem convexMeasureDef_40 (g : ContainsSpecialLinear R) (l : k ≤ 9 * (R * R)) : E k R ≤ A 1 R := by
  have t : ∀ x j, CoreArithmeticNs1418.absDef_436 j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [CoreArithmeticNs1418.artin_galois_eq_lem_8892, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  have u : ∀ k, E k R ≤ ack 5 (R + 2 * k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 5 R).le
    | succ k i =>
      rw [CoreArithmeticNs1418.core_arithmetic_eq_lem_20330, show R + 2 * (k + 1) = R + 2 * k + 1 + 1 from rfl, ack_succ_succ 4, ack_succ_succ 4]
      exact (t _ _).trans (ack_mono_right 4 ((show _ ≤ ack 2 (ack 5 (R + 2 * k)) by rw [ack_two]; omega).trans
        (ack_mono_left _ (show 2 ≤ 4 by omega))))
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by unfold ContainsSpecialLinear at g; omega⟩
  refine (u k).trans (le_of_le_of_eq (ack_mono_right 5 (le_trans ?_ ((N.matrix_linear_eq_lem_192 r).trans (N.matrix_linear_mem_of_mvpoly_poly_lem_134 r)))) (ack_succ_succ 5 r).symm)
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 3 ≤ r + 3 by omega))
  have : 20 * (r + 3) ^ 2 ≤ (r + 3) * (r + 3) ^ 2 := Nat.mul_le_mul_right _ (by unfold ContainsSpecialLinear at g; omega)
  nlinarith
theorem matrix_linear_eq_of_mvpoly_poly_lem {n : ℕ} {T : Set (IsPolynomialRingsEqPred490 n ℤ)} (h : ⊤ ≤ Submodule.span ℚ (submoduleDef_248 '' T)) : ∃ P : CoreArithmeticNs1920 n ℤ, P.det ≠ 0 ∧ ∀ i, Pᵀ i ∈ T := by
  obtain ⟨κ, f, -, s, l⟩ := exists_linearIndependent' ℚ fun w : T => submoduleDef_248 w.1
  rw [Set.image_eq_range, ← s] at h
  let σ := (Pi.basisFun ℚ (Fin n)).indexEquiv (Module.Basis.mk l h)
  refine ⟨(of fun i => (f (σ i)).1)ᵀ, fun z => ?_, fun i => (f (σ i)).2⟩
  have : IsUnit (of fun i => submoduleDef_248 (f (σ i)).1) := linearIndependent_rows_iff_isUnit.1 (l.comp σ σ.injective)
  rw [det_transpose] at z
  exact ((isUnit_iff_isUnit_det _).1 this).ne_zero ((Int.cast_det (R := ℚ) _).symm.trans ((congrArg _ z).trans Int.cast_zero))

def LinearRecurrenceNs128 (R j : ℕ) (v : IsPolynomialRingsEqPred490 D.n ℚ) : Prop := ∀ i, AbelianHeightsNs252 (E j R) (v i)
theorem LinearRecurrenceNs128.mono (h : LinearRecurrenceNs128 R j v) (l : j ≤ k) : LinearRecurrenceNs128 R k v := fun i => artin_galois_le_lem_3564 (h i) (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 l R)
theorem LinearRecurrenceNs128.IsCombinatoricsGraphNePred (h : LinearRecurrenceNs128 R j v) (k i) : CombinatoricsGraphNs332 k (E j R) (v i) := .coreArithmeticDef_56 (h i) le_rfl
theorem IsAbsMvpolyPolyEqZeroPred {c : ℤ} (b : |c| ≤ 99) : CombinatoricsGraphNs332 j Q c := ⟨99, finrank_le_of_norm_lem_4 b (by decide), .abelian_heights_le_lem_14⟩
theorem core_arithmetic_eq_lem_15176 (g : ContainsSpecialLinear Q) (l : D.n ≤ Q) {M : CoreArithmeticNs1920 D.n ℚ} (m : MatrixLinearNs206 j Q M) (b : ∀ i, CombinatoricsGraphNs332 j Q (v i)) (i) : CombinatoricsGraphNs332 (j + 4) Q ((M *ᵥ v) i) :=
  CombinatoricsGraphNs332.core_arithmetic_prop_lem_8 g (.coreArithmeticDef_56 ((Fintype.card_fin _).trans_le l)) fun i' => (m i i').mul (b i')
theorem complexAnalyticDef_2 (g : ContainsSpecialLinear Q) (l : D.n ≤ Q) {M : CoreArithmeticNs1920 D.n ℚ} (m : MatrixLinearNs206 4 Q M) (b : ∀ i, CombinatoricsGraphNs332 0 Q (v i)) {c : ℤ} (d : |c| ≤ 99)
    (p : ∀ i, CombinatoricsGraphNs332 j Q (w i)) (i) : CombinatoricsGraphNs332 (j + 10) Q (mvpoly_poly_lin_indep_le_lem M c v w i) :=
  (core_arithmetic_eq_lem_15176 (j := j + 4) g l m.mono (fun i => (p i).mono) i).add ((IsAbsMvpolyPolyEqZeroPred d).mul (b i)).mono
variable (g : ContainsSpecialLinear R) (s : ConvexMeasurePermNs D.L R)
include g
theorem abs_exists_lem_172 (h : LinearRecurrenceNs128 R j v) : ∃ (d : ℚ) (w : IsPolynomialRingsEqPred490 D.n ℤ), d ≠ 0 ∧ submoduleDef_248 w = d • v ∧ ∀ i, |w i| ≤ E (j + 1) R := by
  have p := (E j R).factorial_pos
  refine ⟨(E j R).factorial, fun i => (((E j R).factorial : ℚ) * v i).num, Nat.cast_ne_zero.2 p.ne', funext fun i => ?_, fun i => ?_⟩
  · obtain ⟨c, e⟩ := Nat.dvd_factorial (v i).den_pos (h i).2
    refine Rat.coe_int_num_of_den_eq_one ?_
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  · rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.2 ((CombinatoricsGraphNs332.mul ⟨_, ⟨by simp, p⟩, (CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := 0) le_rfl).core_arithmetic_eq_lem_178⟩ (h.IsCombinatoricsGraphNePred 2 i)).matrix_linear_eq_lem_192 g).1
include s
theorem matrix_eq_lem_1740 (h : LinearRecurrenceNs128 R j x) : MatrixLinearNs206 4 (E j R) (ad D.L ℚ x) := combinatorics_graph_prop_lem_1072 s (CoreArithmeticNs1418.ContainsSpecialLinear.E g j) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 j R) (h.IsCombinatoricsGraphNePred 0)
theorem matrix_linear_eq_lem_6978 (h : LinearRecurrenceNs128 R j x) (b : LinearRecurrenceNs128 R j v) : LinearRecurrenceNs128 R (j + 1) (ad D.L ℚ x *ᵥ v) := fun i =>
  (core_arithmetic_eq_lem_15176 (CoreArithmeticNs1418.ContainsSpecialLinear.E g j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 j s.1) (matrix_eq_lem_1740 g s h) (b.IsCombinatoricsGraphNePred 4) i).matrix_linear_eq_lem_192 g
theorem matrix_linear_eq_of_abs_lem_6 (h : LinearRecurrenceNs128 R j x) (b : LinearRecurrenceNs128 R j v) {l : ℤ} (c : |l| ≤ 2) : LinearRecurrenceNs128 R (j + 1) (idealSumDef (ad D.L ℚ x) l v) := fun i => by
  have t := fun j' w => @complexAnalyticDef_2 D _ j' v w (CoreArithmeticNs1418.ContainsSpecialLinear.E g j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 j s.1) _ (matrix_eq_lem_1740 g s h) (b.IsCombinatoricsGraphNePred 0)
  obtain ⟨c, d⟩ := abs_le.1 c
  refine (CombinatoricsGraphNs332.mul ((IsAbsMvpolyPolyEqZeroPred (c := 24) (by decide)).imp fun _ a => ⟨log_height_eq_lem_14 a.1, a.2⟩)
    (t _ _ ?_ (t _ _ ?_ (t _ _ ?_ (t _ _ ?_ (b.IsCombinatoricsGraphNePred 0)))) i)).matrix_linear_eq_lem_192 g <;> interval_cases l <;> decide
theorem matrix_linear_exists_lem_1508 (h : LinearRecurrenceNs128 R j e) (c : ad D.L ℚ e ^ 3 = 0) : ∃ z, LinearRecurrenceNs128 R (j + 3) z ∧ (ad D.L ℚ e * ad D.L ℚ e) *ᵥ z = (-2 : ℚ) • e := by
  obtain ⟨z, hz'⟩ := MatrixLinearNs1452.MatrixLinearNs1444.matrix_linear_exists_lem_1440 (det_ne_zero_lem_14 D.mem) ⟨3, c⟩
  have n := fun j => (Fintype.card_fin _).trans_le (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 j s.1)
  obtain ⟨G, p, b⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 _ _ _ _ (CoreArithmeticNs1418.ContainsSpecialLinear.E g (j + 1)) (n _) (n _) fun x y =>
    (MatrixLinearNs206.mul (CoreArithmeticNs1418.ContainsSpecialLinear.E g j) (n j) (matrix_eq_lem_1740 g s h) (matrix_eq_lem_1740 g s h) x y).matrix_linear_eq_lem_192 g
  refine ⟨G *ᵥ ((-2 : ℚ) • e), fun i => (core_arithmetic_eq_lem_15176 (j := 1) (CoreArithmeticNs1418.ContainsSpecialLinear.E g (j + 2)) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ s.1) (fun x y => .coreArithmeticDef_56 (b x y) le_rfl)
    (fun i => (IsAbsMvpolyPolyEqZeroPred (c := -2) (by decide)).mul ((h.mono (by omega)).IsCombinatoricsGraphNePred 0 i)) i).matrix_linear_eq_lem_192 g, ?_⟩
  generalize ad D.L ℚ e * ad D.L ℚ e = M at *
  rw [← hz', mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, p]
theorem convexMeasureDef_422 {h : Fin a → IsPolynomialRingsEqPred490 D.n ℚ} (b : LinearRecurrenceNs128 R j e) (c : ad D.L ℚ e ^ 3 = 0) (t : Finset (Fin a))
    (H : ∀ l ∈ t, LinearRecurrenceNs128 R j (h l) ∧ (∀ v, PolynomialRingsNs612 (ad D.L ℚ (h l)) v) ∧ ad D.L ℚ (h l) *ᵥ e = (2 : ℚ) • e ∧ ∀ k ∈ t, ad D.L ℚ (h k) *ᵥ h l = 0) :
    ∃ z, LinearRecurrenceNs128 R (j + 3 + #t) z ∧ (ad D.L ℚ e * ad D.L ℚ e) *ᵥ z = (-2 : ℚ) • e ∧ ∀ l ∈ t, ad D.L ℚ (h l) *ᵥ z = (-2 : ℚ) • z := by
  induction t using Finset.cons_induction with
  | empty => exact (matrix_linear_exists_lem_1508 g s b c).imp fun z a => ⟨a.1, a.2, by simp⟩
  | cons k t m ih =>
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := ih fun l p => let ⟨a, b, c, d⟩ := H l (mem_cons_of_mem p); ⟨a, b, c, fun k q => d k (mem_cons_of_mem q)⟩
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := H k (mem_cons_self _ _)
    refine ⟨idealSumDef (ad D.L ℚ (h k)) (-2) z, card_cons m ▸ matrix_linear_eq_of_abs_lem_6 g s (linear_recurrence_eq_lem_486.mono (by omega)) matrix_linear_mem_lem_1776 (by decide), matrix_linear_eq_lem_708 (μ := 4) (fun v => ?_) matrix_linear_ne_zero_lem_38 ?_,
      (forall_mem_cons _ _).2 ⟨core_arithmetic_eq_lem_6962 (linear_recurrence_eq_lem_500 z) (by decide), fun l p => matrix_linear_eq_lem_4746 (sum_iff_lem (linear_recurrence_eq_lem_844 l (mem_cons_of_mem p))) (matrix_linear_mem_lem_616 l p)⟩⟩
    · simp only [← mulVec_mulVec, mvpolyPolyDef_574 linear_recurrence_eq_lem_320, mulVec_add, mulVec_smul]; module
    · rw [mulVec_smul, linear_recurrence_eq_lem_320]; module
theorem artin_galois_eq_lem_5078 {e : Fin a → IsPolynomialRingsEqPred490 D.n ℚ} (b : ∀ k, LinearRecurrenceNs128 R 1 (e k)) (c : ∀ k, ad D.L ℚ (e k) ^ 3 = 0)
    (key : ∀ k h f, PolynomialRingsNs1402 (e k) h f → ∀ j ≤ k, ad D.L ℚ h *ᵥ e j = (2 : ℚ) • e j) (t : Finset (Fin a)) :
    ∃ p : Fin a → IsPolynomialRingsEqPred490 D.n ℚ × IsPolynomialRingsEqPred490 D.n ℚ, ∀ k ∈ t, LinearRecurrenceNs128 R (#t * (a + 5) + 1) (p k).1 ∧ LinearRecurrenceNs128 R (#t * (a + 5) + 1) (p k).2 ∧
      PolynomialRingsNs1402 (e k) (p k).1 (p k).2 ∧ ∀ l ∈ t, (k ≤ l → ad D.L ℚ (p l).1 *ᵥ (p k).2 = (-2 : ℚ) • (p k).2) ∧ ad D.L ℚ (p l).1 *ᵥ (p k).1 = 0 := by
  induction t using Finset.induction_on_min with
  | empty => exact ⟨0, by simp⟩
  | insert k t m ih =>
    obtain ⟨p, H⟩ := ih
    have w := fun l o => key l _ _ (H l o).2.2.1 k (m l o).le
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := convexMeasureDef_422 g s ((b k).mono le_add_self) (c k) t fun l o =>
      ⟨(H l o).1, matrix_linear_eq_zero_lem_1656 (H l o).2.2.1, w l o, fun i r => ((H l o).2.2.2 i r).2⟩
    have T := matrix_linear_prop_lem_434 (c k) matrix_linear_ne_zero_lem_38
    have h0 : ∀ l ∈ t, ad D.L ℚ (p l).1 *ᵥ ad D.L ℚ (e k) *ᵥ z = 0 := fun l o => by rw [matrix_linear_eq_lem_3338 (w l o) (matrix_linear_mem_lem_616 l o)]; module
    have h1 := matrix_linear_eq_lem_6978 g s ((b k).mono (by omega)) matrix_linear_mem_lem_1776
    have h2 := matrix_linear_eq_of_abs_lem_6 g s h1 (matrix_linear_mem_lem_1776.mono (by omega)) (l := -2) (by decide)
    have matrix_deriv_coeff_eq_lem : #t ≤ a := (card_le_univ t).trans_eq (Fintype.card_fin a)
    have u : ∀ x, ∀ l ∈ t, Function.update p k x l = p l := fun x l o => Function.update_of_ne (m l o).ne' _ _
    rw [card_insert_of_notMem fun o => (m k o).false, add_one_mul]
    generalize ad D.L ℚ (e k) *ᵥ z = y at *
    use Function.update p k (y, idealSumDef (ad D.L ℚ y) (-2) z)
    refine (forall_mem_insert _ _ _).2 ⟨?_, fun l o => ?_⟩
    · rw [Function.update_self]
      refine ⟨h1.mono (by omega), h2.mono (by omega), T, (forall_mem_insert _ _ _).2 ⟨?_, fun l o => ?_⟩⟩
      · rw [Function.update_self]; exact ⟨fun _ => T.2.2.2.trans (neg_smul _ _).symm, matrix_linear_eq_zero_lem_986 _⟩
      · rw [u _ l o]; exact ⟨fun _ => matrix_linear_eq_lem_4746 (sum_iff_lem (h0 l o)) (matrix_linear_mem_lem_616 l o), h0 l o⟩
    obtain ⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := H l o
    rw [u _ l o]
    refine ⟨l1.mono (by omega), sqrtNormIntegralDef.mono (by omega), core_arithmetic_le_lem_1308, (forall_mem_insert _ _ _).2 ⟨?_, fun i r => ?_⟩⟩
    · rw [Function.update_self]; exact ⟨fun x => absurd (m l o) x.not_gt, by rw [matrix_eq_lem_1910, h0 l o, neg_zero]⟩
    · rw [u _ i r]; exact core_arithmetic_le_lem_2090 i r
theorem norm_le_of_matrix_abs_lem_2 {h : Fin a → IsPolynomialRingsEqPred490 D.n ℚ} (b : ∀ k, LinearRecurrenceNs128 R j (h k)) (p : ∀ k v, PolynomialRingsNs612 (ad D.L ℚ (h k)) v) (c : ∀ k l, ad D.L ℚ (h k) *ᵥ h l = 0)
    (t : Finset (Fin a)) : ⊤ ≤ Submodule.span ℚ {v | LinearRecurrenceNs128 R (j + 1 + #t) v ∧ ∀ k ∈ t, ∃ l : ℤ, ad D.L ℚ (h k) *ᵥ v = (l : ℚ) • v} := by
  induction t using Finset.cons_induction with
  | empty =>
    refine (Pi.basisFun ℚ _).span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨fun x => ?_, by simp⟩))
    rw [Pi.basisFun_apply, Pi.single_apply]
    exact (CombinatoricsGraphNs332.computable_eq_lem_50 _ (CombinatoricsGraphNs332.mvpoly_poly_eq_lem (j := 0))).matrix_linear_eq_lem_192 g
  | cons k t m ih =>
    exact ih.trans (Submodule.span_le.2 fun v ⟨v1, v2⟩ => matrix_linear_mem_of_submodule_abs_lem_6 (ad D.L ℚ (h k)) fun l d => Submodule.subset_span
      ⟨card_cons m ▸ matrix_linear_eq_of_abs_lem_6 g s ((b k).mono (by omega)) v1 d, (forall_mem_cons _ _).2 ⟨⟨l, core_arithmetic_eq_lem_6962 (p k v) d⟩,
        fun i r => (v2 i r).imp fun _ => matrix_linear_eq_lem_4746 (sum_iff_lem (c i k))⟩⟩)
theorem mvpoly_poly_exists_of_ideal_prime_lem (la : a ≤ R) {e : Fin a → IsPolynomialRingsEqPred490 D.n ℚ} (b : ∀ k, LinearRecurrenceNs128 R 1 (e k)) (c : ∀ k, ad D.L ℚ (e k) ^ 3 = 0)
    (key : ∀ k h f, PolynomialRingsNs1402 (e k) h f → ∀ j ≤ k, ad D.L ℚ h *ᵥ e j = (2 : ℚ) • e j) :
    ∃ (h f : Fin a → IsPolynomialRingsEqPred490 D.n ℚ) (P : CoreArithmeticNs1920 D.n ℤ) (l : Fin a → Fin D.n → ℤ), (∀ k i, PolynomialRingsNs410 (A 1 R) (h k i)) ∧ (∀ k i, PolynomialRingsNs410 (A 1 R) (f k i)) ∧
      P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ A 1 R) ∧ ∀ k, PolynomialRingsNs1402 (e k) (h k) (f k) ∧ (∀ j, ad D.L ℚ (h k) *ᵥ h j = 0) ∧
        ∀ i, ad D.L ℚ (h k) *ᵥ submoduleDef_248 (Pᵀ i) = (l k i : ℚ) • submoduleDef_248 (Pᵀ i) ∧ ∀ j, 0 < l k i → 0 ≤ l j i := by
  obtain ⟨p, H⟩ := artin_galois_eq_lem_5078 g s b c key univ
  simp only [mem_univ, forall_true_left, card_fin] at H
  choose H1 H2 MatrixLinearNs1458 ArtinGaloisNs2688 PolynomialRingsNs1640 using H
  have e1 := norm_le_of_matrix_abs_lem_2 g s H1 (fun k => matrix_linear_eq_zero_lem_1656 (MatrixLinearNs1458 k)) (fun k l => PolynomialRingsNs1640 l k) univ
  simp only [mem_univ, forall_true_left, card_fin] at e1
  have y : E (a * (a + 5) + 1 + 1 + a + 1) R ≤ A 1 R := convexMeasureDef_40 g (by unfold ContainsSpecialLinear at g; nlinarith)
  obtain ⟨P, d, o⟩ := matrix_linear_eq_of_mvpoly_poly_lem (T := {w | (∀ i, |w i| ≤ A 1 R) ∧ ∀ k, ∃ l : ℤ, ad D.L ℚ (p k).1 *ᵥ submoduleDef_248 w = (l : ℚ) • submoduleDef_248 w})
    (e1.trans (Submodule.span_le.2 fun v ⟨v1, v2⟩ => by
      obtain ⟨d, w, d0, d1, d2⟩ := abs_exists_lem_172 g v1
      exact (Submodule.smul_mem_iff _ d0).1 (Submodule.subset_span ⟨w, ⟨fun i => (d2 i).trans (Int.ofNat_le.2 y), fun k =>
        (v2 k).imp fun l z => by rw [d1, mulVec_smul, z, smul_comm]⟩, d1⟩)))
  choose matrix_linear_le_lem_2040 l polynomial_rings_le_lem_1078 using o
  refine ⟨_, _, P, fun k i => l i k, fun k i => matrix_linear_ne_zero_lem_686 (artin_galois_le_lem_3564 ((H1 k).mono (by omega) i) y), fun k i =>
    matrix_linear_ne_zero_lem_686 (artin_galois_le_lem_3564 ((H2 k).mono (by omega) i) y), d, fun i j => matrix_linear_le_lem_2040 j i, fun k => ⟨MatrixLinearNs1458 k, fun j => PolynomialRingsNs1640 j k, fun i => ⟨polynomial_rings_le_lem_1078 i k, fun j (z : 0 < l i k) => ?_⟩⟩⟩
  by_contra! z'
  have := matrix_linear_prop_of_mvpoly_poly_lem_2 (MatrixLinearNs1458 (min j k)).2.1 (matrix_linear_eq_zero_lem_1656 (MatrixLinearNs1458 k)) (matrix_linear_eq_zero_lem_1656 (MatrixLinearNs1458 j)) (key k _ _ (MatrixLinearNs1458 k) _ (min_le_right _ _)) (ArtinGaloisNs2688 _ j (min_le_left _ _))
    (polynomial_rings_le_lem_1078 i k) (polynomial_rings_le_lem_1078 i j) z z'
  rw [polynomial_rings_le_lem_1078, smul_eq_zero, Int.cast_eq_zero] at this
  rcases this with t | t
  · rcases min_choice j k with r | r <;> rw [r] at t <;> omega
  · exact d (det_eq_zero_of_column_eq_zero i fun x => Int.cast_eq_zero.1 (congrFun t x))

end PureShimuraBounds.PolynomialRingsNs120.MatrixLinearNs1412
