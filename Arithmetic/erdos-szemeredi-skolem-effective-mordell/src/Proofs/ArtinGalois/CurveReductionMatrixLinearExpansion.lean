module
public import Proofs.ArtinGalois.CurveReductionMatrixLinearNePart2

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}
variable [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] in
variable (R) in
structure MatrixLinearExpansionNs (t : L) (P : CoreArithmeticNs226 k L) (Q : CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380) : Prop where
  le_one : P.1 t ≤ 1
  matrix_linear_mem_of_coeff_lem : P.ev t ∈ R.matrixLinearDef_1540
  prop_fld_878 : Q.1 (R.combinatoricsGraphDef_30 t) ≤ 1
  prop_fld_912 : ∀ f ∈ artinGaloisDef_962 k t, f ∈ R.W → Q.ev (R.combinatoricsGraphDef_30 f) = R.submoduleDef_212 (P.ev f)

variable {t : L}

theorem ArtinGaloisNs1984.polynomial_rings_prop_of_mvpoly_poly_lem_470 (ht : R.ArtinGaloisNs1984 t) (hg : genus k L = genus coreArithmeticDef_352 MatrixLinearNs380) {P : CoreArithmeticNs226 k L}
    (hP : P.1 t ≤ 1) (core_arithmetic_eq_lem_15176 : P.ev t ∈ R.matrixLinearDef_1540) : ∃ Q, R.MatrixLinearExpansionNs t P Q := by
  have htA : R.combinatoricsGraphDef_30 t ∈ artinGaloisDef_962 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t) := artin_galois_le_lem_1960.2 fun _ h => h
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ f ∈ artinGaloisDef_962 k t, f ∈ R.W → f - algebraMap k L (P.ev f) ∈ artinGaloisDef_962 k t ∧
      f - algebraMap k L (P.ev f) ∈ R.W ∧
      R.combinatoricsGraphDef_30 (f - algebraMap k L (P.ev f)) = R.combinatoricsGraphDef_30 f - algebraMap coreArithmeticDef_352 MatrixLinearNs380 (R.submoduleDef_212 (P.ev f)) ∧
      R.artinGaloisDef_2 (algebraMap k L (P.ev (f - algebraMap k L (P.ev f)))) < 1 := by
    intro f hf h_mem_hyp_3396
    have he := ht.matrix_linear_mem_of_coeff_lem hf h_mem_hyp_3396 hP core_arithmetic_eq_lem_15176
    refine ⟨sub_mem hf (Subalgebra.algebraMap_mem _ _), sub_mem h_mem_hyp_3396 he, by
      rw [artin_galois_eq_lem_4492 h_mem_hyp_3396 he, artin_galois_eq_lem_10354], ?_⟩
    rw [P.mvpoly_poly_eq_lem_994 (a := 0) (by simpa using P.schemes_curves_le_lem_178 (hf P hP))]
    simp
  let I : Ideal (artinGaloisDef_962 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t)) :=
    { carrier := {b | ∃ f ∈ artinGaloisDef_962 k t, f ∈ R.W ∧ R.combinatoricsGraphDef_30 f = b ∧
        R.artinGaloisDef_2 (algebraMap k L (P.ev f)) < 1}
      add_mem' := by
        rintro a b ⟨f, hf, h_mem_hyp_3396, matrix_eq_lem_2288, hfv⟩ ⟨g, hg', h_mem_hyp_906, hgb, h_step_hyp_15664⟩
        refine ⟨f + g, add_mem hf hg', add_mem h_mem_hyp_3396 h_mem_hyp_906, by
          rw [polynomial_rings_eq_lem_3710 h_mem_hyp_3396 h_mem_hyp_906, matrix_eq_lem_2288, hgb, Subalgebra.coe_add], ?_⟩
        rw [P.matrix_linear_eq_lem_3936 (hf P hP) (hg' P hP), map_add]
        exact R.artinGaloisDef_2.map_add_lt hfv h_step_hyp_15664
      zero_mem' := ⟨0, zero_mem _, zero_mem _, by simp, by
        rw [P.mvpoly_poly_eq_lem_994 (a := 0) (by simp)]
        simp⟩
      smul_mem' := by
        rintro c b ⟨f, hf, h_mem_hyp_3396, hfb, hfv⟩
        obtain ⟨g, hg', h_mem_hyp_906, matrix_linear_mem_lem_2216⟩ := ht.artin_galois_exists_lem_258 hg c.2
        have IsSumExistsPred28 := ht.matrix_linear_mem_of_coeff_lem hg' h_mem_hyp_906 hP core_arithmetic_eq_lem_15176
        refine ⟨g * f, mul_mem hg' hf, mul_mem h_mem_hyp_906 h_mem_hyp_3396, by
          rw [polynomial_rings_eq_lem_2366 h_mem_hyp_906 h_mem_hyp_3396, matrix_linear_mem_lem_2216, hfb, smul_eq_mul, Subalgebra.coe_mul], ?_⟩
        rw [P.matrix_linear_prop_lem_644 (hg' P hP) (hf P hP), map_mul, map_mul]
        exact (mul_le_of_le_one_left' (val_iff_lem_396.1 IsSumExistsPred28)).trans_lt hfv }
  have h0 : I ≠ ⊥ := by
    refine (Submodule.ne_bot_iff I).2 ⟨⟨R.combinatoricsGraphDef_30 t - algebraMap coreArithmeticDef_352 MatrixLinearNs380 (R.submoduleDef_212 (P.ev t)),
      sub_mem htA (Subalgebra.algebraMap_mem _ _)⟩, ?_, fun e => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12 t (artin_galois_le_lem_1960.2 fun _ h => h) ht.mem
      exact ⟨_, h1, h2, h3, h4⟩
    · have e' : R.combinatoricsGraphDef_30 t = algebraMap coreArithmeticDef_352 MatrixLinearNs380 (R.submoduleDef_212 (P.ev t)) :=
        sub_eq_zero.1 (congrArg Subtype.val e)
      exact ht.transcendental (e' ▸ isAlgebraic_algebraMap _)
  have h1 : I ≠ ⊤ := by
    refine (Ideal.ne_top_iff_one I).2 fun ⟨f, hf, h_mem_hyp_3396, hf1, hfv⟩ => ?_
    have h_mem_hyp_906 : f - 1 ∈ R.W := sub_mem h_mem_hyp_3396 (one_mem _)
    have h_step_hyp_15664 : R.artinGaloisDef_2 (f - 1) < 1 := by
      rw [← val_iff_lem_16 h_mem_hyp_906, artin_galois_eq_lem_4492 h_mem_hyp_3396 (one_mem _), hf1]
      simp
    rcases eq_or_ne (f - 1) 0 with h | h
    · rw [sub_eq_zero.1 h, P.mvpoly_poly_eq_lem_994 (a := 1) (by simp), map_one, map_one] at hfv
      exact lt_irrefl _ hfv
    obtain ⟨c, hc⟩ := ht.matrix_linear_eq_lem_2412 h
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have h_step_hyp_42952 : c • (f - 1) ∈ R.W := val_iff_lem_396.2 hc.le
    have h_step_hyp_61688 : c • (f - 1) ∈ artinGaloisDef_962 k t := Subalgebra.smul_mem _ (sub_mem hf (one_mem _)) c
    have hce := ht.matrix_linear_mem_of_coeff_lem h_step_hyp_61688 h_step_hyp_42952 hP core_arithmetic_eq_lem_15176
    have h_step_hyp_60808 : R.artinGaloisDef_2 (algebraMap k L c⁻¹) = R.artinGaloisDef_2 (f - 1) := by
      rw [Algebra.smul_def, map_mul] at hc
      rw [map_inv₀, map_inv₀, eq_inv_of_mul_eq_one_right hc]
    have hf' : f = 1 + algebraMap k L c⁻¹ * (c • (f - 1)) := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      ring
    have hPc : P.1 (algebraMap k L c⁻¹) ≤ 1 := (P.2.2 _ (inv_ne_zero hc0)).le
    rw [hf', P.matrix_linear_eq_lem_3936 (by simp) ((map_mul _ _ _).trans_le (mul_le_one' hPc (h_step_hyp_61688 P hP))),
      P.matrix_linear_prop_lem_644 hPc (h_step_hyp_61688 P hP), P.mvpoly_poly_eq_lem_994 (f := (1 : L)) (a := 1) (by simp),
      P.mvpoly_poly_eq_lem_994 (f := algebraMap k L c⁻¹) (a := c⁻¹) (by simp), map_add, map_one,
      R.artinGaloisDef_2.map_one_add_of_lt] at hfv
    · exact lt_irrefl _ hfv
    rw [map_mul, map_mul, h_step_hyp_60808]
    exact (mul_le_of_le_one_right' (val_iff_lem_396.1 hce)).trans_lt h_step_hyp_15664
  obtain ⟨Q, h_le_hyp_8790, h_lt_hyp_1592⟩ := artin_galois_le_of_ideal_lem_6 (artinGaloisDef_962 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t)) I h0 h1
  refine ⟨Q, hP, core_arithmetic_eq_lem_15176, h_le_hyp_8790 _ htA, fun f hf h_mem_hyp_3396 => Q.mvpoly_poly_eq_lem_994 ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12 f hf h_mem_hyp_3396
  exact h_lt_hyp_1592 ⟨_, sub_mem (ht.artin_galois_mem_lem_1358 hf) (Subalgebra.algebraMap_mem _ _)⟩
    ⟨_, h1, h2, h3, h4⟩

theorem ArtinGaloisNs1984.artin_galois_eq_lem_6562 (ht : R.ArtinGaloisNs1984 t) (hg : genus k L = genus coreArithmeticDef_352 MatrixLinearNs380) {P : CoreArithmeticNs226 k L}
    {Q Q' : CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380} (h : R.MatrixLinearExpansionNs t P Q) (h' : R.MatrixLinearExpansionNs t P Q') : Q = Q' := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨m₀, hm⟩ := artin_galois_exists_lem_156 ht.transcendental h.prop_fld_878
  obtain ⟨b, hb, matrix_linear_eq_lem_4104, h_eq_hyp_9456, h_mem_hyp_728⟩ := hm m₀ le_rfl {Q'}
  have h_step_hyp_30120 : Q'.nat_deg_exists_lem b = 0 := by
    rw [h_mem_hyp_728 Q' (Finset.mem_singleton_self _) (Ne.symm coeff_ne_zero_of_val_lem), Finsupp.smul_apply,
      artin_galois_iff_lem_302.2 h'.prop_fld_878, smul_zero, neg_zero]
  have h_mvpoly_poly_mem_hyp_4 : b ∈ artinGaloisDef_962 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t) := fun Q'' h_step_hyp_18628 => (hb Q'').trans (by
    rw [Finsupp.smul_apply, artin_galois_iff_lem_302.2 h_step_hyp_18628, smul_zero, WithZero.exp_zero])
  obtain ⟨f, hf, h_mem_hyp_3396, rfl⟩ := ht.artin_galois_exists_lem_258 hg h_mvpoly_poly_mem_hyp_4
  have h_ne_zero_hyp_604 : Q.ev (R.combinatoricsGraphDef_30 f) = 0 :=
    (Q.artin_galois_iff_lem_356 ((Q.val_eq_zero_lem_16 _).1 (by omega))).2 ((Q.val_lt_lem_2 matrix_linear_eq_lem_4104).1 (by omega))
  have h_lt_hyp_2238 : Q'.ev (R.combinatoricsGraphDef_30 f) ≠ 0 := fun e =>
    absurd ((Q'.val_lt_lem_2 matrix_linear_eq_lem_4104).2 ((Q'.artin_galois_iff_lem_356 ((Q'.val_eq_zero_lem_16 _).1 h_step_hyp_30120.ge)).1 e)) (by omega)
  exact h_lt_hyp_2238 ((h'.prop_fld_912 f hf h_mem_hyp_3396).trans ((h.prop_fld_912 f hf h_mem_hyp_3396).symm.trans h_ne_zero_hyp_604))

end MatrixLinearNs112

end Arithmetic2.CurveReduction
