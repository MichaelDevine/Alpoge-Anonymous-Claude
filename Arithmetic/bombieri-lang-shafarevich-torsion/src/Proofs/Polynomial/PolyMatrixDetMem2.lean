import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixTraceFinrank7
import Proofs.Convex.ConvexMatrixDetIff
import Proofs.Polynomial.PolyMatrixDetEq9
import Proofs.Matrix.MatrixTraceFinrank3
set_option autoImplicit false

namespace aux_sym_9078

open Matrix Complex Polynomial

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma aux_mem_lem_2101 {𝔩 : Lie g} {τ : aux_sym_3628 g} (h : aux_sym_5787 𝔩 τ) {Y : AuxNs196 g ℝ}
    (hY : Y ∈ aux_sym_4713 𝔩) : aux_sym_822 τ * Y - Y * aux_sym_822 τ ∈ aux_sym_4713 𝔩 := by
  unfold aux_sym_4713 submoduleDef_92 at hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    noncomm_ring
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    rw [smul_sub, mul_smul_comm, smul_mul_assoc]

private lemma aux_lem_11891 {𝔩 : Lie g} (h : auxDef_7669 𝔩) {Y : AuxNs196 g ℝ} (hY : Y ∈ aux_sym_4713 𝔩) : aux_sym_2941 Y := by
  unfold aux_sym_4713 submoduleDef_92 at hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' := congrArg (Rat.castHom ℝ).mapMatrix (h A hA)
    rw [map_add, map_mul, map_mul, map_zero] at hA'
    have aux_sym_5952 : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply, apply_ite]
    unfold aux_sym_2941
    simpa [RingHom.mapMatrix_apply, Matrix.transpose_map, aux_sym_5952] using hA'
  | zero => simp [aux_sym_2941]
  | add x y _ _ hx hy =>
    unfold aux_sym_2941 at *
    rw [transpose_add, add_mul, mul_add]
    calc _ = (xᵀ * J (Fin g) ℝ + J (Fin g) ℝ * x) + (yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  | smul c x _ hx =>
    unfold aux_sym_2941 at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

private lemma of_matrix_lem_335 {S : Matrix (Fin g) (Fin g) ℝ} (h : aux_sym_2941 (aux_sym_209 S)) : S.IsSymm := by
  unfold aux_sym_2941 aux_sym_209 at h
  simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add] at h
  have h' := congrArg Matrix.toBlocks₂₂ h
  have h0 : toBlocks₂₂ (0 : AuxNs196 g ℝ) = 0 := by ext; simp [toBlocks₂₂]
  simp [h0] at h'
  exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h')).symm

private lemma eq_zero_of_matrix_lem_34 (S : Matrix (Fin g) (Fin g) ℝ) : aux_sym_209 S * aux_sym_209 S = 0 := by
  simp [aux_sym_209, fromBlocks_multiply]

private lemma complex_of_matrix_lem_27 (τ : aux_sym_3628 g) (S : Matrix (Fin g) (Fin g) ℝ) (a : ℝ) :
    aux_sym_822 (τ + (a : ℂ) • S.map ofReal) =
      aux_sym_822 τ + a • (aux_sym_209 S * aux_sym_822 τ - aux_sym_822 τ * aux_sym_209 S) - a ^ 2 • (aux_sym_209 S * aux_sym_822 τ * aux_sym_209 S) := by
  have aux_sym_8919 : (τ + (a : ℂ) • S.map ofReal).map re = τ.map re + a • S := by ext i j; simp
  have aux_sym_6739 : (τ + (a : ℂ) • S.map ofReal).map im = τ.map im := by ext i j; simp
  simp only [aux_sym_822, aux_sym_209, aux_sym_8919, aux_sym_6739, fromBlocks_multiply, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  generalize τ.map re = x
  generalize (τ.map im)⁻¹ = w
  generalize τ.map im = y
  rw [fromBlocks_inj]
  simp only [zero_mul, mul_zero, zero_add, add_zero, neg_zero, smul_zero, neg_add_rev,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_neg, smul_add, smul_neg, smul_smul, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module

private lemma matrix_det_mem_of_submodule_lem {W : Submodule ℂ (aux_sym_3628 g)} (w S c : aux_sym_3628 g)
    (h : ∀ a : ℝ, (w + (a : ℂ) • S).adjugate - (w + (a : ℂ) • S).det • c ∈ W) (z : ℂ) :
    (w + z • S).adjugate - (w + z • S).det • c ∈ W := by
  let M : Matrix (Fin g) (Fin g) ℂ[X] := w.map C + (X : ℂ[X]) • S.map C
  let F : Matrix (Fin g) (Fin g) ℂ[X] := M.adjugate - M.det • c.map C
  have hF : ∀ t : ℂ, F.map (eval t) = (w + t • S).adjugate - (w + t • S).det • c := by
    intro t
    have hM : (evalRingHom t).mapMatrix M = w + t • S := by ext i j; simp [M]; ring
    have h1 := (evalRingHom t).map_adjugate M
    have h2 := (evalRingHom t).map_det M
    rw [hM] at h1 h2
    ext i j
    have h3 := congrFun (congrFun h1 i) j
    simp only [RingHom.mapMatrix_apply, map_apply, coe_evalRingHom] at h3 h2
    simp [F, h3, h2]
  rw [← hF, ← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  let ψ : aux_sym_3628 g →ₗ[ℂ] ℂ := φ ∘ₗ W.mkQ
  have hψ : ∀ N : aux_sym_3628 g, ψ N = ∑ i, ∑ j, N i j * ψ (single i j 1) := by
    intro N
    conv_lhs => rw [matrix_eq_sum_single N]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  let p : ℂ[X] := ∑ i, ∑ j, F i j * C (ψ (single i j 1))
  have hp : ∀ t, eval t p = ψ (F.map (eval t)) := by
    intro t
    rw [hψ]
    simp only [p, eval_finsetSum, eval_mul, eval_C, map_apply]
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective ofReal_injective)
    rintro _ ⟨a, rfl⟩
    change eval (a : ℂ) p = 0
    rw [hp, hF]
    simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr (h a), map_zero]
  have hz := hp z
  rw [hp0, eval_zero] at hz
  exact hz.symm

theorem aux_lem_26948 : AuxNs3133 := by
  intro g 𝔩 τ S hN hn z hz
  have hτ : τ ∈ aux_sym_5808 g := hN.1
  have hS : S.IsSymm := of_matrix_lem_335 (aux_lem_11891 hN.2.1 hn)
  have h1 : aux_sym_209 S * aux_sym_822 τ - aux_sym_822 τ * aux_sym_209 S ∈ aux_sym_4713 𝔩 := by
    have h := neg_mem (aux_mem_lem_2101 hN hn)
    rwa [neg_sub] at h
  have h2 : aux_sym_209 S * aux_sym_822 τ * aux_sym_209 S ∈ aux_sym_4713 𝔩 := by
    have h3 := ((aux_lem_17026 g).2.2 𝔩).2.2.1 _ hn _ h1
    have hnn := eq_zero_of_matrix_lem_34 S
    have e : aux_sym_822 τ * aux_sym_209 S * aux_sym_209 S = 0 := by rw [mul_assoc, hnn, mul_zero]
    have h4 : aux_sym_209 S * aux_sym_822 τ * aux_sym_209 S = (-(1 / 2 : ℝ)) • (aux_sym_209 S * (aux_sym_209 S * aux_sym_822 τ - aux_sym_822 τ * aux_sym_209 S) -
        (aux_sym_209 S * aux_sym_822 τ - aux_sym_822 τ * aux_sym_209 S) * aux_sym_209 S) := by
      simp only [mul_sub, sub_mul, ← mul_assoc, hnn, zero_mul, e]
      module
    rw [h4]
    exact Submodule.smul_mem _ _ h3
  have h_step_38824 : ∀ a : ℝ, τ + (a : ℂ) • S.map ofReal ∈ aux_sym_179 𝔩 τ := by
    intro a
    have aux_sym_6739 : (τ + (a : ℂ) • S.map ofReal).map im = τ.map im := by ext i j; simp
    refine ⟨⟨hτ.1.add ((hS.map _).smul _), aux_sym_6739 ▸ hτ.2⟩, ?_⟩
    rw [complex_of_matrix_lem_27]
    have e : aux_sym_822 τ + a • (aux_sym_209 S * aux_sym_822 τ - aux_sym_822 τ * aux_sym_209 S) - a ^ 2 • (aux_sym_209 S * aux_sym_822 τ * aux_sym_209 S) - aux_sym_822 τ =
        a • (aux_sym_209 S * aux_sym_822 τ - aux_sym_822 τ * aux_sym_209 S) - a ^ 2 • (aux_sym_209 S * aux_sym_822 τ * aux_sym_209 S) := by abel
    rw [e]
    exact sub_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  set w := τ - aux_sym_2528 τ with hw
  have aux_sym_8282 : ∀ u : ℂ, co τ (τ + u • S.map ofReal) = (w + u • S.map ofReal)⁻¹ - w⁻¹ := by
    intro u
    rw [co, hw]
    congr 2
    abel
  have aux_sym_6395 : ∀ u : ℂ, τ + u • S.map ofReal ∈ aux_sym_5808 g → (w + u • S.map ofReal).det ≠ 0 := by
    intro u hu h0
    have h := ((aux_lem_3374 g τ hτ).2.1 _ ((aux_lem_3374 g τ hτ).1 _ hu).1).2.2
    rw [aux_sym_8282, ← hw, show w⁻¹ + ((w + u • S.map ofReal)⁻¹ - w⁻¹) = (w + u • S.map ofReal)⁻¹ by abel,
      det_nonsing_inv, h0, Ring.inverse_zero] at h
    exact h rfl
  have h_step_2030 : ∀ a : ℝ, (w + (a : ℂ) • S.map ofReal).adjugate -
      (w + (a : ℂ) • S.map ofReal).det • w⁻¹ ∈ slice 𝔩 τ := by
    intro a
    have hs := (aux_lem_11274 g 𝔩 τ hN _ (h_step_38824 a).1).1 (h_step_38824 a)
    have hd := aux_sym_6395 a (h_step_38824 a).1
    rw [aux_sym_8282] at hs
    convert Submodule.smul_mem _ (w + (a : ℂ) • S.map ofReal).det hs using 1
    rw [Matrix.inv_def (w + (a : ℂ) • S.map ofReal), smul_sub, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hd,
      one_smul]
  have hd := aux_sym_6395 z hz
  rw [aux_lem_11274 g 𝔩 τ hN _ hz, aux_sym_8282]
  convert Submodule.smul_mem (slice 𝔩 τ) ((w + z • S.map ofReal).det)⁻¹
    (matrix_det_mem_of_submodule_lem w (S.map ofReal) w⁻¹ h_step_2030 z) using 1
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hd, one_smul, Matrix.inv_def (w + z • S.map ofReal),
    Ring.inverse_eq_inv']

end aux_sym_9078
