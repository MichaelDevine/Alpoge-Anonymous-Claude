import Proofs.CombinatoricsGraph.QIdeal46
import Proofs.PolynomialRings.QPolynomialRingsEqPart3
set_option autoImplicit false
noncomputable section

namespace PureShimura.MatrixLinearNs1772.Q
open Matrix Complex PureShimura.Z.ConvexMeasureSitesNs
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred CombinatoricsGraphNs12 CombinatoricsGraphNs186 CoreArithmeticNs86 Le CoreArithmeticNs6 CoreArithmeticNs40 PolynomialRingsNs988 ComplexAnalyticNs64 deriv_eq_zero_lem)
open CoreArithmeticNs3740 (ArtinGaloisNs72)
open W.LinearRecurrenceNs124 (exp_norm_le_lem_38)
open PolynomialRingsNs606 (MatrixLinearNs898 IsLogExistsPred14)
variable {D₀ D : PolynomialRingsNs280} {κ κ' : Type} [Fintype κ] [Fintype κ'] {B B' : ℝ}

theorem matrix_linear_eq_lem_598 {A : Type} {X : Set A} {w w₀ k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} {c : A → κ' → ℂ} {d ρ : ℂ} (h : CombinatoricsGraphNs12 X B w a b)
    (h' : ∀ i, CombinatoricsGraphNs12 X B' w₀ (fun x => d * (ρ • b x) i ^ k) c) (linear_recurrence_eq_lem_476 : 0 < k) (polynomial_rings_lt_lem_158 : 0 < w₀) :
    CombinatoricsGraphNs12 X (k * B + w * B') (w * w₀) (fun x => d ^ w * (ρ ^ w * a x) ^ k) c :=
  (exp_norm_le_lem_38 _ _ _ _ _ B' _ _ _ _ c polynomial_rings_lt_lem_158 ((exp_norm_le_lem_38 _ _ κ _ _ 0 _ _ _ _ 0 linear_recurrence_eq_lem_476 (exp_norm_le_lem_38 _ _ κ _ _ 0 _ _ _ _ 0 linear_recurrence_eq_lem_476
    ((exp_norm_le_lem_38 _ _ κ _ _ 0 _ _ _ _ 0 linear_recurrence_eq_lem_476 h).2.2.2.2 fun _ => ρ)).2.1).2.2.2.2 fun _ => d)).1 h'
theorem polynomial_rings_ne_zero_lem_172 {z : κ → ℂ} (h : CoreArithmeticNs86 B z) (l : B ≤ B') : CoreArithmeticNs86 B' z := h.imp_right (.imp fun _ a => ⟨a.1, fun i => W.MatrixLinearNs852.mono (a.2 i) l⟩)
theorem core_arithmetic_eq_lem_22044 {r M w Δ : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (h : CoreArithmeticNs40 D M w z Δ) {x} (q : x ∈ D.X) : z x ≠ 0 :=
  (h.core_arithmetic_eq_zero_lem_48 x q).elim fun a h e => h.1 (by rw [e, dotProduct_zero])
theorem core_arithmetic_le_lem_3348 {r M w Δ Δ' : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (h : CoreArithmeticNs40 D M w z Δ) (l : Δ ≤ Δ') : CoreArithmeticNs40 D M w z Δ' :=
  ⟨⟨h.pos.1, h.pos.2.1, h.pos.2.2.1, h.pos.2.2.2.1, h.pos.2.2.2.2.trans l⟩, h.polynomial_rings_iff_lem_218, h.sep, h.core_arithmetic_eq_lem_19028, h.int, fun M' k n f a b c =>
    (h.dim M' k n f a b c).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)), h.matrix_linear_prop_lem_1924, h.core_arithmetic_eq_zero_lem_48, h.core_arithmetic_eq_lem_25296⟩
theorem exp_le_lem_670 {z : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {Ξ s 𝔇} (h : ComplexAnalyticNs64 D z Ξ B s 𝔇) (l : B ≤ B') : ComplexAnalyticNs64 D z Ξ B' s 𝔇 :=
  ⟨h.1.imp fun _ a => ⟨fun i j => (a.1 i j).trans (Real.exp_le_exp.2 l), a.2⟩, h.2.1.imp fun _ a => ⟨a.1, W.MatrixLinearNs852.mono a.2.1 l,
    fun i => artin_galois_eq_lem_3634 (a.2.2 i) l fun _ _ => rfl⟩, h.2.2.1.trans l, h.2.2.2.1, fun μ => W.MatrixLinearNs852.mono (h.2.2.2.2.1 μ) l, h.2.2.2.2.2⟩
theorem det_lt_lem_14 {α : MatrixLinearNs898 D₀ D} {N N' X X' : ℕ} (h : IsMatrixPrimeNormExistsPred4 D₀ D α N X) (l : N ≤ N') (l' : X ≤ X') : IsMatrixPrimeNormExistsPred4 D₀ D α N' X' :=
  ⟨h.1.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Int.ofNat_le.2 l'), h.2.2.2.2.2⟩
theorem det_prop_lem_4 {α : CoreArithmeticNs1920 D.n ℚ} {N : ℕ} (h : D.MatrixLinearNs62 D α) (p : 0 < N) (d : ∀ i j, (α i j).den ∣ N) :
    IsMatrixPrimeNormExistsPred4 D D α N ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3) := ⟨⟨N, p, le_rfl, d⟩, h.1, h.2.2.1, h.2.2.2, by push_cast; omega, fun v _ =>
  Submodule.subset_span ⟨1, α⁻¹ *ᵥ v, fun _ => (one_mul _).trans (mul_one _).symm, by
    rw [one_mulVec, mulVec_mulVec, mul_nonsing_inv _ (det_mem_lem_28 h), one_mulVec]⟩⟩
theorem det_le_lem_26 : IsMatrixPrimeNormExistsPred4 D D 1 ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3) ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3) :=
  det_prop_lem_4 core_arithmetic_eq_lem_15778 (by omega) (core_arithmetic_dvd_lem_56 (by omega) (nsmul_mem (one_mem _) _))
theorem artin_galois_prop_lem_222 {t : ℝ} (h : 2 ≤ t) (a : ℕ) : (a : ℝ) + 1 ≤ t ^ a := by
  linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
theorem matrix_linear_le_lem_1514 {t : ℝ} (h : 2 ≤ t) (a b c : ℕ) : (b + 1) * (t + a) ^ c ≤ t ^ (b + (a + 1) * c) := by
  rw [pow_add, pow_mul]
  refine mul_le_mul (artin_galois_prop_lem_222 h b) (pow_le_pow_left₀ (by positivity) ?_ c) (by positivity) (by positivity)
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right (artin_galois_prop_lem_222 h a) (show 0 ≤ t by linarith), le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t by linarith)]

end PureShimura.MatrixLinearNs1772.Q
