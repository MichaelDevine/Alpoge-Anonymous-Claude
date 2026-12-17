import Proofs.Matrix.MatrixLinearMapComplexDefs
import Proofs.MvPolynomial.MvpolyMatrixDetIff

namespace AuxNs4304

open AuxNs2092.K Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)} {Λ : AddSubgroup (V (Fin g))}

private theorem aux_iff_lem_123 {z : Fin g → ℂ} : z ∈ auxDef_170 Ω ↔ ∃ l, aux_sym_5201 Ω (aux_sym_5846 l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      aux_sym_5201 Ω (aux_sym_5846 (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [aux_sym_5201, aux_sym_5846, aux_sym_822, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, aux_sym_6589⟩ => ⟨_, (e v).symm.trans aux_sym_6589⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem complex_deriv_lem_171 (h : aux_sym_4990 Ω) (N : ℕ) : Differentiable ℂ (aux_sym_7047 N Ω) :=
  differentiableOn_univ.1 (complex_of_matrix_deriv_lem_6 (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) N).differentiableOn

private theorem eq_of_complex_lem_475 (t x y : ℂ) (m : ℕ) : ex t * x * (ex t * y) ^ m = ex ((m + 1) * t) * (x * y ^ m) := by
  rw [mul_pow, add_mul, aux_sym_6445.aux_lem_32162, one_mul, ex, ex, ← Complex.exp_nat_mul, mul_left_comm (m : ℂ)]
  ring

private theorem complex_sum_eq_lem_81 (h : aux_sym_4990 Ω) (hN : Even N) (N₀ : N ≠ 0) : ∃ m : ℕ, ∀ b b', ∃ u : aux_sym_6119 (Fin g) N → ℂ,
    ∀ z, aux_sym_7047 2 Ω z b * aux_sym_7047 2 Ω z b' ^ m = ∑ i, u i * aux_sym_7047 N Ω z i := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m : ℂ) + 1) * 2 ^ 2 = N ^ 2 := by
    obtain ⟨k, rfl⟩ := hN
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (show k ≠ 0 by omega))
    refine ⟨m, ?_⟩
    rw [← Nat.cast_succ, ← hm]
    push_cast
    ring
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have N₂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have e (a b b') : aux_sym_317 2 Ω a b * aux_sym_317 2 Ω a b' ^ m =
      ex (N ^ 2 * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)) * (aux_sym_7047 2 Ω (aux_sym_5201 Ω a) b * aux_sym_7047 2 Ω (aux_sym_5201 Ω a) b' ^ m) := by
    simp only [h.aux_eq_lem_3278, Pi.smul_apply, smul_eq_mul, eq_of_complex_lem_475]
    rw [← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm]
  refine ⟨m, fun b b' => ?_⟩
  have d (b) : Differentiable ℂ fun z => aux_sym_7047 2 Ω ((N : ℂ)⁻¹ • z) b :=
    differentiable_pi.1 ((complex_deriv_lem_171 h 2).comp (by fun_prop)) b
  obtain ⟨u, hu⟩ := h.aux_decl_369 (F := fun x => aux_sym_317 2 Ω ((N : ℝ)⁻¹ • x) b * aux_sym_317 2 Ω ((N : ℝ)⁻¹ • x) b' ^ m) hN N₀
    ⟨_, (d b).mul ((d b').pow m), fun a => by
      simp only [e, complex_eq_lem_304, Prod.smul_fst, complex_eq_lem_32, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        Pi.mul_apply, Pi.pow_apply]
      push_cast
      congr 2
      field_simp⟩ fun l => funext fun a => by
      simp only [aux_sym_79, smul_add, inv_smul_smul₀ N₁, h.aux_eq_lem_8871 even_two, Pi.smul_apply, smul_eq_mul, eq_of_complex_lem_475]
      rw [← mul_assoc, ← aux_sym_6445.aux_lem_32162, ← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_6377,
        aux_sym_6445.aux_eq_lem_2536]
      convert one_mul _
      convert aux_sym_6445.aux_eq_lem_5043
      push_cast
      field_simp
      ring
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  refine ⟨u, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k := congrFun hu ((N : ℝ) • a)
  simp only [inv_smul_smul₀ N₁, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at k
  refine mul_left_cancel₀ (aux_sym_6445.aux_ne_zero_lem_866 _) (hP ▸ k.trans ?_)
  rw [Finset.mul_sum, hP]
  exact Finset.sum_congr rfl fun i _ => (congrArg _ (congrFun (h.aux_eq_lem_3278 N a) i)).trans (mul_left_comm _ _ _)

theorem aux_lem_1779 (h : aux_sym_4990 Ω) (hN : Even N) (N₀ : N ≠ 0) : AuxNs1173 (aux_sym_7047 N Ω) (auxDef_170 Ω) := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  have e : ∀ a, aux_sym_7047 N Ω (P a) = ex (-((N : ℂ) ^ 2 * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a))) • aux_sym_317 N Ω a := fun a => by
    rw [h.aux_eq_lem_3278, smul_smul, ← aux_sym_6445.aux_lem_32162, neg_add_cancel, aux_sym_6445.aux_eq_lem_5043, one_smul, hP]
  have ne : ∀ z, aux_sym_7047 N Ω z ≠ 0 := fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (aux_sym_6445.aux_ne_zero_lem_866 _) (h.aux_ne_zero_lem_1108 hN N₀ a)
  obtain ⟨m, hm⟩ := complex_sum_eq_lem_81 h hN N₀
  refine ⟨complex_deriv_lem_171 h N, ne, fun z t κ k => ?_, fun z w => ⟨fun ⟨κ, k⟩ => ?_, fun k => ?_⟩,
    (aux_lem_6342 h).compact⟩
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((aux_lem_6342 h).ne_zero z)
    have b₁ : aux_sym_7047 2 Ω z b' ^ m ≠ 0 := pow_ne_zero _ b₀
    refine h.eq_zero_of_complex_deriv_lem_17 (z := z) (c := κ - m * aux_sym_7047 2 Ω z b' ^ (m - 1) * fderiv ℂ (aux_sym_7047 2 Ω) z t b' / aux_sym_7047 2 Ω z b' ^ m)
      (funext fun b => ?_)
    obtain ⟨u, hu⟩ := hm b b'
    have d₁ := hasDerivAt_pi.1 (complex_deriv_of_norm_lem_13 (complex_deriv_lem_171 h 2) z 0 t)
    have d₂ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.1 (complex_deriv_of_norm_lem_13 (complex_deriv_lem_171 h N) z 0 t) i).const_mul (u i)
    simp only [← hu] at d₂
    have d₃ := d₂.unique ((d₁ b).fun_mul ((d₁ b').fun_pow m))
    simp only [add_zero, zero_smul, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, ← Finset.mul_sum, ← hu] at d₃
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -d₃
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((aux_lem_6342 h).ne_zero w)
    have key (b) : aux_sym_7047 2 Ω z b * aux_sym_7047 2 Ω z b' ^ m = κ * (aux_sym_7047 2 Ω w b * aux_sym_7047 2 Ω w b' ^ m) := by
      obtain ⟨u, hu⟩ := hm b b'
      simp only [hu, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, Finset.mul_sum]
    have b₁ : aux_sym_7047 2 Ω z b' ^ m ≠ 0 := right_ne_zero_of_mul (key b' ▸ mul_ne_zero
      (fun o => ne z (by rw [k, o, zero_smul])) (mul_ne_zero b₀ (pow_ne_zero _ b₀)))
    refine ((aux_lem_6342 h).fibre z w).1 ⟨κ * aux_sym_7047 2 Ω w b' ^ m / aux_sym_7047 2 Ω z b' ^ m, funext fun b => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff b₁, key]
    ring
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨l, hl⟩ := aux_iff_lem_123.1 k
    rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
    rw [e, e, ← hl, h.aux_eq_lem_8871 hN, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (aux_sym_6445.aux_ne_zero_lem_866 _)]⟩

theorem AuxNs5788.complex_iff_lem_49 (h_step_54887 : aux_sym_4990 Ω) (h : AuxNs5788 Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, ∃ l', T (δ • aux_sym_5846 l) = aux_sym_5846 l') : ∃ f L, AuxNs1173 f L ∧
      (∀ a, aux_sym_5201 Ω' a ∈ L ↔ ∃ l, T a = (N : ℝ) • aux_sym_5846 l) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ f (aux_sym_5201 Ω' a) = κ • aux_sym_296 N Ω (T a) := by
  obtain ⟨P, hP⟩ := h_step_54887.aux_lem_29120
  obtain ⟨Q, hQ⟩ := h.aux_sym_5808.aux_lem_29120
  obtain ⟨A, hA⟩ := h.linear
  have E := aux_lem_1779 h_step_54887 hN N₀
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := (N : ℂ)⁻¹ • A.mulVecLin.toContinuousLinearMap
  have hB (a) : B (aux_sym_5201 Ω' a) = aux_sym_5201 Ω ((N : ℝ)⁻¹ • T a) := by
    rw [complex_eq_lem_304, hA]
    simp [B]
  have mem (a) : B (aux_sym_5201 Ω' a) ∈ auxDef_170 Ω ↔ ∃ l, T a = (N : ℝ) • aux_sym_5846 l := by
    rw [hB, aux_iff_lem_123, ← hP]
    exact exists_congr fun l => by rw [P.injective.eq_iff, eq_inv_smul_iff₀ N₁, eq_comm]
  refine ⟨aux_sym_7047 N Ω ∘ B, (auxDef_170 Ω).comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ k => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (N * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩, mem,
    fun a => ⟨(ex ((N : ℂ) ^ 2 * (aux_sym_822 ((N : ℝ)⁻¹ • T a).1 ⬝ᵥ aux_sym_5201 Ω ((N : ℝ)⁻¹ • T a))))⁻¹,
      inv_ne_zero (aux_sym_6445.aux_ne_zero_lem_866 _), ?_⟩⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at k
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.complex_fld_17 _ _ _ k
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, smul_eq_zero_iff_right (inv_ne_zero N₁)] at e
    have e' := h.form a (-a.2, a.1)
    rw [e] at e'
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add, sub_zero] at e'
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Q.map_eq_zero_iff.2 (Prod.ext (dotProduct_self_eq_zero.1 (by linarith))
      (dotProduct_self_eq_zero.1 (by linarith)))
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < N * δ := by positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((N : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((N : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin c → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · obtain ⟨l, hl⟩ := exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋)
      rw [← map_sub, hQ]
      refine (mem _).2 ⟨l, ?_⟩
      rw [← hl, ← map_smul, ← smul_sub, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ]
      refine congrArg (fun y => T ((N : ℝ) • δ • y)) ?_
      ext i <;> simp [aux_sym_5846]
  · rw [Function.comp_apply, hB, eq_inv_smul_iff₀ (aux_sym_6445.aux_ne_zero_lem_866 _), ← h_step_54887.aux_eq_lem_3278]
    funext b
    rw [aux_eq_lem_13289 h_step_54887, AuxNs2092.K.aux_sym_317, smul_inv_smul₀ N₁]

end AuxNs4304
