import Proofs.PolynomialRings.CoreArithmeticNs2522AbsExistsPred338
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticLt

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Arithmetic2.AbelianHeights MvPolynomial CombinatoricsGraphNs334

variable {g M : ℕ}

private theorem card_le_lem_518 (hM : M ≠ 0) (p : CoreArithmeticNs160 g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → MatrixLinearNs1568 (Fin g) M → MatrixLinearNs1568 (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.combinatorics_graph_eq_lem_258 b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| CoreArithmeticNs160.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (MatrixLinearNs1568 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem norm_eq_lem_56 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (b : MatrixLinearNs1568 (Fin g) M) :
    ‖s.phase b * coreArithmeticDef_2526 (s.map b)‖ = 1 := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (s.combinatorics_graph_eq_lem_258 b) (by positivity),
    Complex.norm_eq_one_of_pow_eq_one (abs_ne_zero_lem_282 _) (by positivity), one_mul]

private theorem norm_eq_of_matrix_lem_30 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω)
    (b : MatrixLinearNs1568 (Fin g) M) : ‖s.null Ω b‖ = ‖CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 (s.map b))‖ := by
  rw [CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 h.1, ← mul_assoc, norm_mul, norm_eq_lem_56 hM, one_mul]

private theorem norm_le_of_matrix_lem_26 (hM : M ≠ 0) (hL : coreArithmeticDef_1530 g ≤ M) (s : CoreArithmeticNs160 g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CombinatoricsGraphNs10 Ω) : 1 / 2 ≤ ‖s.null Ω‖ := by
  obtain ⟨b, hb⟩ := h.norm_exists_lem_194 hL
  obtain ⟨a, rfl⟩ := s.surjective b
  exact (hb.trans_eq (norm_eq_of_matrix_lem_30 hM _ h.absDef_314 a).symm).trans (norm_le_pi_norm _ a)

private theorem matrix_linear_ne_zero_of_matrix_lem {s t : CoreArithmeticNs160 g M} {Ω W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.CoreArithmeticNs3616 Ω W)
    (ht : t.CoreArithmeticNs3616 Ω Z) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z := by
  obtain ⟨c, hc, h₁, -⟩ := hs
  obtain ⟨d, hd, k₁, -⟩ := ht
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, by rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]⟩

theorem AbsStruct98 (hL : coreArithmeticDef_1530 g ≤ M) (h₄ : 4 ∣ M) : ∃ (S : Type) (_ : Fintype S)
    (X : System (Sym2 (Fin g)) (CoreArithmeticNs3768 g M) S (polynomialRingsDef_148 g M)) (o : S), X.domain = {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} ∧
      X.domain.Nonempty ∧ X.cone_2 = IsAbsExistsPred338 g M ∧ X.IsHasDerivEqZeroPred id ∧ (∀ χ, PolynomialRingsNs452 χ → X.IsPolynomialRingsPropPred2 χ) ∧
      (∀ ξ, X.value o ξ = matrixDef_668 M (matrixSumDef M ξ)) ∧
      ∀ s i, ∃ (c : ℂ) (j : CoreArithmeticNs3768 g M), ∀ ξ, X.value o ξ i = c * X.value s ξ j := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)
  obtain ⟨fin, card⟩ := card_le_lem_518 (g := g) hM CoreArithmeticNs160.CoreArithmeticNs44
  let := Fintype.ofFinite {s : CoreArithmeticNs160 g M // s.CoreArithmeticNs44}
  have MatrixLinearNs1918 : 4 * (g + 1).factorial ≠ 0 := by positivity
  let X : System (Sym2 (Fin g)) (CoreArithmeticNs3768 g M) {s : CoreArithmeticNs160 g M // s.CoreArithmeticNs44} (polynomialRingsDef_148 g M) :=
    { domain := {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)}
      reduced := {ξ | CombinatoricsGraphNs10 (matrixSumDef M ξ)}
      value := fun s ξ => s.1.null (matrixSumDef M ξ)
      pos := by unfold polynomialRingsDef_148; positivity
      card_abs_ne_zero_lem_2 := by
        refine (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (le_add_left ?_)
        rw [Fintype.card_prod, Fintype.card_fin]
        nlinarith
      card_le_lem_416 := by
        rw [← Nat.card_eq_fintype_card, polynomialRingsDef_148]
        omega
      isOpen := cont_abs_eq_lem_4
      isPreconnected := convex_abs_eq_lem_2
      val_fld_4358 := fun ξ hξ => CombinatoricsGraphNs10.absDef_314 hξ
      abelian_heights_mem_lem_42 := fun ξ hξ t ht => matrix_linear_le_lem_154 hξ ht
      combinatorics_graph_exists_lem_66 := fun s b => by
        refine ((((combinatorics_graph_eq_lem_328 g M (s.1.map b) none).combinatorics_graph_eq_lem_8 (isOfFinOrder_iff_pow_eq_one.2
          ⟨_, by positivity, abs_ne_zero_lem_282 (s.1.map b)⟩)).combinatorics_graph_eq_lem_8 (isOfFinOrder_iff_pow_eq_one.2
            ⟨_, by positivity, s.1.combinatorics_graph_eq_lem_258 b⟩)).congr fun ξ hξ => ?_).mono (le_add_left (by nlinarith))
        rw [CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 hξ.1, matrix_linear_eq_lem_10374 hξ.1, Option.elim_none, one_mul]
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM k₁.1
        exact ⟨val_fld_48, k₁, matrix_linear_ne_zero_of_matrix_lem h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := witt_subspace_prop_of_prime_spectrum_ideal_lem h₁
        obtain ⟨t, k₃, k₄⟩ := combinatorics_graph_prop_lem_666 hM h₂ h₁ k₂
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM k₁.symm
        exact ⟨⟨t, k₃⟩, val_fld_48, k₁, matrix_linear_ne_zero_of_matrix_lem h₃ k₄⟩
      lower := fun ξ hξ t ht => by
        have im := ((matrix_abs_prop_lem g).val_fld_1818 _ hξ).shift (by simpa using MatrixLinearNs1918) (B := polynomialRingsDef_148 g M)
          (by rw [polynomialRingsDef_148]; omega) ht
        have k := MatrixLinearNs242.sumDef_8 (by positivity) im
        refine ⟨k, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_⟩
        rw [norm_eq_of_matrix_lem_30 hM _ k, ← core_arithmetic_eq_lem_7624 k.1]
        have e : ((2 * 12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ polynomialRingsDef_148 g M :=
          Nat.cast_le.2 (by rw [polynomialRingsDef_148]; omega)
        push_cast at e
        refine (norm_le_lem_460 MatrixLinearNs1918 im _ _).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (norm_le_of_matrix_lem_26 hM hL s.1 hξ) (Nat.cast_nonneg _)))
        linarith }
  obtain ⟨o, o₁, o₂⟩ := CoreArithmeticNs160.core_arithmetic_eq_lem_7642 (g := g) (M := M)
  refine ⟨_, inferInstance, X, ⟨o, o₁⟩, rfl, ?_, Set.ext fun p => ⟨?_, ?_⟩, fun s ξ hξ u v hd => ?_,
    fun χ hχ s δ hδ => ?_, fun ξ => (o₂ _).1, fun s i => ?_⟩
  · have h : MatrixLinearNs1282 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := ⟨Matrix.isSymm_one.smul _, by
      convert Matrix.PosDef.one (n := Fin g) (R := ℝ) using 1
      ext i j
      by_cases e : i = j <;> simp [Matrix.one_apply, e]⟩
    obtain ⟨ξ, hξ⟩ := matrix_linear_exists_of_matrix_lem_44 hM h.1
    exact ⟨ξ, show MatrixLinearNs1282 (matrixSumDef M ξ) from hξ.symm ▸ h⟩
  · rintro ⟨s, ξ, hξ, c, hc, rfl⟩
    obtain ⟨Ω, h₁, d, hd, h₃, -⟩ := s.2.2 _ hξ
    exact ⟨Ω, h₁, c * d⁻¹, mul_ne_zero hc (inv_ne_zero hd), by rw [mul_smul, h₃, inv_smul_smul₀ hd]⟩
  · rintro ⟨Ω, h, c, hc, rfl⟩
    obtain ⟨ξ, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM h.1
    exact ⟨⟨o, o₁⟩, ξ, h, c, hc, congrArg (c • ·) (o₂ _).1.symm⟩
  · refine matrix_linear_ne_zero_lem_468 hM (CombinatoricsGraphNs10.combinatorics_graph_eq_zero_of_has_deriv_lem_2 hξ hL (matrix_linear_eq_lem_8514 v) (c := u) fun b => ?_)
    obtain ⟨a, rfl⟩ := s.1.surjective b
    have p0 : s.1.phase a * coreArithmeticDef_2526 (s.1.map a) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_eq_lem_56 hM]
      exact one_ne_zero
    have k := (hd a).const_mul (s.1.phase a * coreArithmeticDef_2526 (s.1.map a))⁻¹
    simp only [X, id, CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 (matrix_linear_eq_lem_8514 _), ← mul_assoc (s.1.phase a),
      mul_left_comm u, inv_mul_cancel_left₀ p0] at k
    simpa only [matrix_lt_lem_158] using k
  · obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 12 ^ (2 * (g + 1).factorial * g) := ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
    have ρ₀ : 0 < ρ := by rw [hρ]; positivity
    refine ⟨_, compact_abs_mem_of_matrix_lem hM (compact_abs_le_lem_2 g (C / (δ * (1 / 2)) / ρ)), fun ξ hξ => hξ.1.absDef_314,
      fun ξ hξ => norm_pos_iff.1 (one_half_pos.trans_le (norm_le_of_matrix_lem_26 hM hL s.1 hξ.1)), fun ξ hξ h => ⟨hξ, ?_⟩⟩
    obtain ⟨a, ha⟩ := s.1.IsAbsExistsPred210 χ hχ (core_arithmetic_eq_lem_118 4 (1, 0)) ⟨_, sub_zero _⟩
    have e := ((mul_le_mul_of_nonneg_left (norm_le_of_matrix_lem_26 hM hL s.1 hξ) hδ.le).trans (h a)).trans
      ((norm_eq_of_matrix_lem_30 hM _ (CombinatoricsGraphNs10.absDef_314 hξ) _).trans_le (CombinatoricsGraphNs10.exp_norm_le_lem_34 hξ ha))
    rw [← hC, ← hρ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ (by positivity)] at e
    rw [le_div_iff₀' ρ₀]
    linarith [Real.add_one_le_exp (ρ * matrixSumMatrixDef_2 (matrixSumDef M ξ))]
  · obtain ⟨j, rfl⟩ := s.1.surjective i
    refine ⟨(s.1.phase j)⁻¹, j, fun ξ => (congrFun (o₂ _).1 _).trans (inv_mul_cancel_left₀ (fun e => ?_) _).symm⟩
    simpa [e] using norm_eq_lem_56 hM s.1 j

end CoreArithmeticNs2522
