import Proofs.CoreArithmetic.LinearRecurrenceNs130EchelonDerivEq10
import Proofs.MatrixLinear.LinearRecurrenceNs130SumEq2240

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} {φ f : A} {b : Fin k → A}

theorem ncard_eventually_lem (hF : IsSeparableNatDegEventuallyPred) (hA : CoreArithmeticEchelonNs A γ) (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1)
    (hf : CoreArithmeticEchelonNs2 (k + 1) f.1) : ∀ᶠ T in cofinite, (matrix_linear_nonempty_lem_12 φ T).ncard = k := by
  obtain ⟨-, ⟨c, hc, -⟩, -, h⟩ := hF A γ k φ f hA hk hφ hf
  obtain ⟨h₁, h₂⟩ := h 0 (c, 0) hc
  filter_upwards [h₁] with T hT
  obtain ⟨-, hd, hb⟩ := h₂ T
  rw [(hb hT).ncard_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hT (IsAlgClosed.splits _), hd]

theorem matrix_ncard_sum_ne_zero_lem {P Q : ℂ[X]} (h : ∀ᶠ T in cofinite, P.eval T = Q.eval T) : P = Q :=
  eq_of_infinite_eval_eq P Q (infinite_of_finite_compl h)

theorem sum_mem_of_matrix_ncard_lem (hk : 0 < k) {T : ℂ} (hT : (matrix_linear_nonempty_lem_12 φ T).ncard = k) {h : Fin k → A} (hg : matrixMatrixDef_4 φ h T ≠ 0) {y : A}
    {N : Matrix (Fin k) (Fin k) ℂ[X]} (hN : ∀ l, y * h l = ∑ l', aeval φ (N l l') * h l') :
    ∑ᶠ x ∈ matrix_linear_nonempty_lem_12 φ T, x y = N.trace.eval T := by
  obtain ⟨w, hw, hr⟩ := inj_eq_of_ncard_lem hk hT
  rw [matrix_det_eq_of_inj_lem_2 hw hr] at hg
  set H : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i a => w i (h a) with hH
  have hu : IsUnit H.det := ((pow_ne_zero_iff two_ne_zero).1 hg).isUnit
  have hmul : Matrix.diagonal (fun i => w i y) * H = H * (N.map (eval T)).transpose := by
    ext i l
    have e := congrArg (w i) (hN l)
    rw [map_mul, sum_eq_lem_2240 (hr ▸ mem_range_self i)] at e
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    exact e.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  rw [← hr, finsum_mem_range hw, finsum_eq_sum_of_fintype, ← Matrix.trace_diagonal,
    ← Matrix.mul_nonsing_inv_cancel_right H (Matrix.diagonal _) hu, hmul, Matrix.trace_mul_comm,
    Matrix.nonsing_inv_mul_cancel_left _ _ hu, Matrix.trace_transpose, Matrix.trace, Matrix.trace, eval_finsetSum]
  rfl

theorem det_eq_of_matrix_sum_lem {T : ℂ} (hT : (matrix_linear_nonempty_lem_12 φ T).Finite) {h : Fin k → A} {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') : matrixMatrixDef_4 φ h T = M.det.eval T ^ 2 * matrixMatrixDef_4 φ b T := by
  have := hT.fintype
  let V : (Fin k → A) → Matrix (Fin k) (matrix_linear_nonempty_lem_12 φ T) ℂ := fun v => Matrix.of fun a x => x.1 (v a)
  have hV : ∀ v, matrixMatrixDef_4 φ v T = (V v * (V v).transpose).det := fun v => by
    refine congrArg Matrix.det (Matrix.ext fun a a' => ?_)
    rw [Matrix.of_apply, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Matrix.mul_apply]
    rfl
  have hh : V h = (evalRingHom T).mapMatrix M * V b := Matrix.ext fun a x => by
    rw [Matrix.mul_apply]
    exact (congrArg x.1 (hM a)).trans (sum_eq_lem_2240 x.2 _ _)
  rw [hV, hV, hh, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.det_mul, ← Matrix.mul_assoc, Matrix.det_mul,
    Matrix.det_transpose, ← RingHom.map_det, coe_evalRingHom]
  ring

theorem LinearRecurrenceNs4.ncard_eq_lem_32 (hb : LinearRecurrenceNs4 φ b) (hk : 0 < k) :
    ∃ G : ℂ[X], ∀ T, (matrix_linear_nonempty_lem_12 φ T).ncard = k → matrixMatrixDef_4 φ b T = G.eval T := by
  choose N hN using fun a a' => hb.matrix_exists_lem_84 fun l => b a * b a' * b l
  refine ⟨(Matrix.of fun a a' => (N a a').trace).det, fun T hT => ?_⟩
  rw [← coe_evalRingHom, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun a a' => ?_)
  simpa using sum_mem_of_matrix_ncard_lem hk hT (hb.matrix_linear_ne_zero_of_ncard_lem hk hT) (hN a a')

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
