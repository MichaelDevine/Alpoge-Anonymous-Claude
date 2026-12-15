module
public import Proofs.MatrixLinear.CurveReductionMatrixLinearLePart4
public import Proofs.WittSubspace.CurveReductionInfPlaceDiscr

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain AbcStatement
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

private theorem matrix_linear_prop_of_inf_place_submodule_lem {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : ArtinGaloisNs2306 E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v x, 0 ≤ N v x) :
    ArtinGaloisNs2306 E Λ N Q' f lam where
  linearIndependent := h.linearIndependent
  span_eq := h.span_eq
  mem := h.mem
  index := by
    obtain ⟨N₀, h0, hle, hs⟩ := h.index
    exact ⟨N₀, h0, hle.trans hQ, hs⟩
  norm_le := h.norm_le
  sum_le_lem_1390 v c a := (h.sum_le_lem_1390 v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _))

theorem MatrixLinearNs2866.matrix_linear_prop_of_discr_finrank_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {Φ : Type} [Finite Φ] {J : ℝ} {S : MatrixLinearNs2866 F K Φ} {E : Submodule F K}
    {k m n D B : ℕ} {u : Fin m → K} (hΦ : Nat.card Φ ≤ b) (hm : m ≤ b) (hn : n ≤ b) (hB : B ≤ b)
    (hd : finrank ℚ F ≤ b) (h_le_hyp_7018 : n * D ≤ B) (hdisc : Real.log (discr F).natAbs ≤ max 1 J)
    (hE : S.PrimeSpectrumInfPlaceStruct E k n D) (hu : LinearIndependent F u) (h_mem_hyp_2074 : Submodule.span F (Set.range u) = E)
    (matrix_linear_mem_lem_1702 : ∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size
      ((S.frame c).artinGaloisDef_116 (∏ a, (S.frame c).triv k (u a) ^ γ a)) ≤ b) :
    ∃ (f : Fin m → K) (lam : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) F),
      ArtinGaloisNs2306 E (S.submodule_eq_lem_8 E k) (S.norm B k)
        ((jump^[2] G b : ℕ) * ((discr F).natAbs : ℝ) ^ jump^[2] G b) f lam ∧
      (∀ a, f a = ∑ c, P a c • u c) ∧ (∀ a c, (coreArithmeticDef_1356 F J).size (P a c) ≤ jump^[2] G b) ∧
      ∀ a, 0 < lam a ∧ |Real.log (lam a)| ≤ (jump^[2] G b : ℕ) * max 1 J := by
  set L := max 1 J with h_log_abs_hyp_20
  have hL : (1 : ℝ) ≤ L := le_max_left _ _
  have hH := hG.jump
  set c := jump G b with h_step_hyp_53444
  set q := jump^[2] G b with h_step_hyp_4582
  have norm_le_lem_26 : 2 ≤ c := by have := hH.witt_subspace_le_lem_236 b; omega
  have h_le_hyp_6364 : G^[1 + 40] b ≤ c := hG.core_arithmetic_le_lem_386 (by norm_num) le_rfl
  have h_le_hyp_2628 : 11 * c ≤ q := by
    have h1 : c ≤ (jump G)^[2] b := hH.up (i := 1) le_rfl (by omega)
    have h2 : 11 ≤ (jump G)^[2] b := hH.combinatorics_graph_le_lem_30 (i := 0) (by norm_num)
    exact hG.core_arithmetic_le_lem_1664 (k := 1) (n := 3) (by norm_num) (hH.tensor_liouville_le_lem_8 h2 h1)
  obtain ⟨M, hM, h_step_hyp_14074⟩ := MatrixLinearNs2866.matrix_linear_prop_of_finrank_lin_indep_lem hG (i := 1) (hG.core_arithmetic_le_lem_78 1 hΦ) (hG.core_arithmetic_le_lem_78 1 hm)
    (hG.core_arithmetic_le_lem_78 1 hn) (hG.core_arithmetic_le_lem_78 1 hB) (hG.core_arithmetic_le_lem_78 1 hd) h_le_hyp_7018 hE hu h_mem_hyp_2074
    fun c γ hγ j => (coreArithmeticDef_1356 F J).coeff_abs_le_of_finrank_lem hG (i := 0) (matrix_linear_mem_lem_1702 c γ hγ) j
  obtain ⟨f, lam, hf⟩ := h_step_hyp_14074.inf_place_discr_finrank_exists_lem hG hd hm (fun v s t => MatrixLinearNs2866.abs_le_lem_18 s t)
    (fun v a s => MatrixLinearNs2866.matrix_linear_eq_lem_100 a s)
  obtain ⟨P, -, hP, -, h_step_hyp_40060, -⟩ := h_step_hyp_14074.matrix_linear_eq_lem_478 hf
  have hD1 : (1 : ℝ) ≤ ((discr F).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero F)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have prop_fld_2202 : (c : ℝ) ≤ c * L := le_mul_of_one_le_right hc0.le hL
  have h_log_hyp_64 : Real.log ((c : ℝ) * ((discr F).natAbs : ℝ) ^ c) ≤ 2 * (c * L) := by
    rw [Real.log_mul hc0.ne' (pow_ne_zero _ (by positivity)), Real.log_pow]
    have h1 := Real.log_le_self hc0.le
    have h2 := mul_le_mul_of_nonneg_left hdisc hc0.le
    linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast h_step_hyp_14074.pos
  have h_le_hyp_3986 : Real.log M ≤ c * L :=
    hM.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_6364) (zero_le_one.trans hL))
  have h_log_eq_hyp := Real.log_nonneg hM1
  have h_ne_zero_hyp_30 : 11 * (c * L) ≤ q * L := by
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_2628 : ((11 * c : ℕ) : ℝ) ≤ q) (zero_le_one.trans hL)
    push_cast at this
    linarith
  have h_val_hyp_218 : c ≤ q := by omega
  refine ⟨f, lam, P, matrix_linear_prop_of_inf_place_submodule_lem hf ?_ fun v x => MatrixLinearNs2866.abs_iff_lem x, hP,
    fun a i => core_arithmetic_iff_lem_228.mpr ((h_step_hyp_40060 a i).trans (by linarith)), fun a => ?_⟩
  · exact mul_le_mul (by exact_mod_cast h_val_hyp_218) (pow_le_pow_right₀ hD1 h_val_hyp_218) (by positivity) (by positivity)
  have hlo := h_step_hyp_14074.matrix_linear_le_lem_716 hf a
  have hhi := h_step_hyp_14074.convex_measure_le_lem_22 hf a
  have prop_fld_1538 : (0 : ℝ) < M := by exact_mod_cast h_step_hyp_14074.pos
  have hpos : 0 < lam a := lt_of_lt_of_le (by positivity) hlo
  refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have := Real.log_le_log (by positivity) hlo
    rw [Real.log_inv, Real.log_pow] at this
    push_cast at this
    linarith
  · have := Real.log_le_log hpos hhi
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith

end Arithmetic2.CurveReduction
