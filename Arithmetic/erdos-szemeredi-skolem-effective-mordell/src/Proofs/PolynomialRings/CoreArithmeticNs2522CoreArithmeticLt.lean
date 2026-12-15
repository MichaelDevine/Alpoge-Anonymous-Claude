import Proofs.PolynomialRings.CombinatoricsGraphNs334TripleProdExists28
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart11
import Proofs.CoreArithmetic.CoreArithmeticNs2522DetEqMatrix
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522SumEq2024
import Proofs.CoreArithmetic.CoreArithmeticNs2522ExpNormEq
import Proofs.CoreArithmetic.CoreArithmeticNs2522DegLePred2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CardLt10

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights CombinatoricsGraphNs334

variable {g M : ℕ}

private theorem core_arithmetic_lt_lem_454 (hM : M ≠ 0) : Finite (CoreArithmeticNs1942 g M) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  refine Finite.of_injective (β := (MatrixLinearNs1568 (Fin g) M → MatrixLinearNs1568 (Fin g) M) × (MatrixLinearNs1568 (Fin g) M → MatrixLinearNs1568 (Fin g) M) ×
    (PolynomialRingsStruct48 g M → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ))) (fun s => (s.left, s.right,
      fun b => ⟨s.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.combinatorics_graph_eq_lem_258 b)⟩)) fun s t e => ?_
  exact CoreArithmeticNs1942.ext (congrArg (·.1) e) (congrArg (·.2.1) e)
    (funext fun b => congrArg Subtype.val (congrFun (congrArg (·.2.2) e) b))

private theorem norm_eq_lem_50 (hM : M ≠ 0) (s : CoreArithmeticNs1942 g M) (P : MatrixStruct36 g) (r : PolynomialRingsStruct48 g M)
    (t : PolynomialRingsStruct196 g) : ‖s.polynomial_rings_eq_lem_4394 P r t‖ = ‖derivAbsDef_20 M P (r.map s.left s.right) t‖ := by
  rw [CoreArithmeticNs1942.polynomial_rings_eq_lem_4394, Pi.smul_apply, norm_smul, norm_eq_one_of_pow_eq_one (s.combinatorics_graph_eq_lem_258 r) (by positivity),
    one_mul]

private theorem norm_eq_of_matrix_lem_18 (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (b : MatrixLinearNs1568 (Fin g) M) :
    ‖matrixDef_668 M Ω b‖ = ‖CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b)‖ := by
  rw [core_arithmetic_eq_lem_9660 h.1, norm_mul, norm_eq_one_of_pow_eq_one (abs_ne_zero_lem_282 b) (by positivity),
    one_mul]

private theorem norm_eq_lem_244 (hM : M ≠ 0) (s : CoreArithmeticNs1942 g M) {P : MatrixStruct36 g} (h : MatrixLinearNs1282 P.1)
    (a : MatrixLinearNs1568 (Fin g) M) : ‖s.polynomial_rings_eq_lem_4394 P (.inl a) (.inl (.inl false))‖ = ‖CoreArithmeticNs1748 P.1 (IsConvexMeasureExistsPred2 (s.left a))‖ :=
  (norm_eq_lem_50 hM s P (.inl a) (.inl (.inl false))).trans (norm_eq_of_matrix_lem_18 hM h (s.left a))

private theorem has_deriv_deriv_prop_of_diff_lem_2 {F : ℂ → ℂ} {η c x : ℂ} {n : ℕ} (hn : n ≠ 0) (hη : η ^ n = 1)
    (h : HasDerivAt (fun t => η * F t) (c * (η * x)) 0) : HasDerivAt F (c * x) 0 := by
  have h0 : η ≠ 0 := fun e => by simp [e, hn] at hη
  simpa only [mul_left_comm c, inv_mul_cancel_left₀ h0] using h.const_mul η⁻¹

theorem det_eq_of_card_lem (hL : coreArithmeticDef_1530 g ≤ M) (h₄ : 4 ∣ M) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → PolynomialRingsStruct48 g M) (u : ι → PolynomialRingsStruct196 g) {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0)
    (hf : (Finset.univ.filter fun i => (f i).isRight).card = m)
    (law : ∀ (s : CoreArithmeticNs1942 g M) c d P Q, s.CoreArithmeticNs3430 c d P Q →
      (of fun i j => derivAbsDef_20 M P (f i) (u j)).det ^ 4 =
        c ^ (4 * k) * d ^ (4 * m) * (of fun i j => s.polynomial_rings_eq_lem_4394 Q (f i) (u j)).det ^ 4) :
    IsAbsEqPred28 M k m fun P => (of fun i j => derivAbsDef_20 M P (f i) (u j)).det := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  have := core_arithmetic_lt_lem_454 (g := g) hM
  have := Fintype.ofFinite {s : CoreArithmeticNs1942 g M // s.CoreArithmeticNs44}
  rcases Set.eq_empty_or_nonempty {P : MatrixStruct36 g | Siegel P.1} with e | ⟨P₀, h₀⟩
  · exact ⟨1, Polynomial.monic_one, fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
  obtain ⟨χ, hχ, ne⟩ := core_arithmetic_ne_zero_lem_420 core_arithmetic_eq_lem_21238 core_arithmetic_eq_lem_9618 hM h₄ h₀
  obtain ⟨o, o₁, o₂⟩ := CoreArithmeticNs1942.core_arithmetic_eq_lem_7642 (g := g) (M := M)
  obtain ⟨R, MatrixLinearNs1918, hR⟩ := compact_exists_lem_2 g
  have hC := norm_le_lem_1174 g hM (mul_ne_zero two_ne_zero MatrixLinearNs1918)
  generalize ((3 ^ ((g + 4) * (2 * R)) * 4 ^ g : ℕ) : ℝ) = C at hC
  obtain ⟨n, hn⟩ : ∃ n, n = M ^ (8 * Fintype.card ι) := ⟨_, rfl⟩
  have both : ∀ {s t : CoreArithmeticNs1942 g M} {P Q Z}, s.CoreArithmeticNs3616 P Q → t.CoreArithmeticNs3616 P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.polynomial_rings_eq_lem_4394 Q (.inl a) (.inl (.inl false))) = c • (fun a => t.polynomial_rings_eq_lem_4394 Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.polynomial_rings_eq_lem_4394 Q (.inr b) (.inl (.inl true))) = d • (fun b => t.polynomial_rings_eq_lem_4394 Z (.inr b) (.inl (.inl true))) ∧
      n * (of fun i j => s.polynomial_rings_eq_lem_4394 Q (f i) (u j)).det ^ 4 =
        c ^ (4 * k) * d ^ (4 * m) * (n * (of fun i j => t.polynomial_rings_eq_lem_4394 Z (f i) (u j)).det ^ 4) := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_, ?_⟩
    · have e : c * _ = c' * _ := (h₁.value_2 (.inl a) false).symm.trans (h₃.value_2 (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.value_2 (.inr b) true).symm.trans (h₃.value_2 (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div, ← law _ _ _ _ _ h₃, law _ _ _ _ _ h₁,
        mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : CombinatoricsGraphNs742 (Sym2 (Fin g) ⊕ Fin g) (MatrixLinearNs1568 (Fin g) M) (MatrixLinearNs1568 (Fin g) M) (MatrixLinearNs1568 (Fin g) 2)
      {s : CoreArithmeticNs1942 g M // s.CoreArithmeticNs44} (4 * k) (4 * m) :=
    { domain := {ξ | MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1}
      reduced := {ξ | CoreArithmeticNs3140 M (coreArithmeticDef_1602 M ξ)}
      base := fun s ξ a => s.1.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ => n * (of fun i j => s.1.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (f i) (u j)).det ^ 4
      denominator := coreArithmeticDef_618 g M
      matrix_linear_le_of_mvpoly_poly_lem_2 := χ
      isOpen := cont_abs_eq_lem_10
      isPreconnected := convex_abs_eq_lem
      val_fld_4358 := fun ξ hξ => (CoreArithmeticNs3140.reduced hξ).absDef_314
      abelian_heights_mem_lem_42 := fun ξ hξ t ht => matrix_linear_eq_lem_12110 hξ ht
      prop_fld_250 := fun s a => ⟨_, by simpa using s.1.abs_eq_lem_94 hM (.inl a) false⟩
      prop_fld_386 := fun s b => ⟨_, by simpa using s.1.abs_eq_lem_94 hM (.inr b) true⟩
      card_abs_exists_lem_10 := fun s => ⟨_, hf ▸ hn ▸ s.1.card_abs_eq_lem_20 hM f u⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨Q, k₁, k₃⟩ := s'.2.1 P h₁
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_lem_762 hM k₁.1
        exact ⟨val_fld_48, k₁, both h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨t, Q, k₁, k₂, k₃⟩ := core_arithmetic_exists_lem_1136 hM h₂ h₁
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_lem_762 hM k₂.reduced.symm
        exact ⟨⟨t, k₁⟩, val_fld_48, k₂, both h₃ k₃⟩
      upper := by
        refine ⟨M ^ 2 * (4 * g + 8) * R, max C (n * ((Fintype.card ι).factorial • C ^ Fintype.card ι) ^ 4),
          {ξ | MatrixLinearNs1794 M (2 * R) (coreArithmeticDef_1602 M ξ)}, fun ξ hξ => (hR M hM _ hξ).convex_measure_eventually_lem_2 MatrixLinearNs1918,
          fun ξ hξ => MatrixLinearNs1794.sumDef_8 (mul_ne_zero two_ne_zero MatrixLinearNs1918) hξ,
          fun ξ hξ B hB t ht => (hR M hM _ hξ).shift MatrixLinearNs1918 hB ht, fun s ξ hξ => ?_⟩
        have k : ∀ r t, ‖s.1.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) r t‖ ≤ C := fun r t =>
          (norm_eq_lem_50 hM _ _ r t).trans_le (hC _ (MatrixLinearNs1794.sumDef_8 (mul_ne_zero two_ne_zero MatrixLinearNs1918) hξ) hξ _ _)
        refine ⟨fun a => le_max_of_le_left (k _ _), fun b => le_max_of_le_left (k _ _), le_max_of_le_right ?_⟩
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        gcongr
        exact det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (CoreArithmeticNs3140.reduced hξ).norm_exists_lem_194 hL
        obtain ⟨b, hb⟩ := CoreArithmeticNs3140.norm_exists_lem_194 hξ hL
        obtain ⟨a, rfl⟩ := s.1.surj_fld a
        obtain ⟨b, rfl⟩ := s.1.surj_fld_2 b
        exact ⟨⟨a, ha.trans_eq (norm_eq_lem_244 hM _ (CoreArithmeticNs3140.reduced hξ).absDef_314 a).symm⟩, b,
          hb.trans_eq (norm_eq_lem_50 hM s.1 (coreArithmeticDef_1602 M ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun δ hδ => by
        obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
        have t0 : 0 < t := by rw [ht]; positivity
        obtain ⟨K, k₁, k₂, k₃⟩ := compact_le_lem (g := g) hM
          (12 ^ (2 * (g + 1).factorial * g) / δ / t)
        refine ⟨_, compact_abs_mem_lem hM k₁, fun ξ hξ => k₂ _ hξ, fun s ξ hξ h => k₃ _ hξ ?_⟩
        obtain ⟨c, hc⟩ := s.1.IsAbsExistsPred210 χ hχ (core_arithmetic_eq_lem_118 4 (1, 0)) ⟨_, sub_zero _⟩
        have e := (h c).trans ((norm_eq_lem_244 hM _ (CoreArithmeticNs3140.reduced hξ).absDef_314 _).trans_le
          ((CoreArithmeticNs3140.reduced hξ).exp_norm_le_lem_34 hc))
        rw [← ht, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ hδ] at e
        rw [le_div_iff₀' t0]
        linarith [Real.add_one_le_exp (t * matrixSumMatrixDef_2 (coreArithmeticDef_1602 M ξ).1)]
      matrix_linear_ne_zero_lem_518 := by
        obtain ⟨ξ, rfl⟩ := matrix_linear_exists_lem_762 hM h₀.1
        refine ⟨⟨o, o₁⟩, ξ, h₀, fun c => ?_⟩
        rw [o₂, ← norm_ne_zero_iff]
        exact (norm_eq_of_matrix_lem_18 hM h₀ _).trans_ne (norm_ne_zero_iff.2 (ne c))
      prop_fld_526 := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * M ^ 2 ≠ 0 := by positivity
        simp only [matrix_linear_eq_lem_13794] at hc hd
        refine matrix_linear_eq_zero_lem_52 hM ((CoreArithmeticNs3140.reduced hξ).core_arithmetic_eq_zero_of_has_deriv_lem hL
          (matrix_linear_eq_lem_6302 v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.surj_fld b
          exact has_deriv_deriv_prop_of_diff_lem_2 h4 (s.1.combinatorics_graph_eq_lem_258 (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.surj_fld_2 b
          exact has_deriv_deriv_prop_of_diff_lem_2 h4 (s.1.combinatorics_graph_eq_lem_258 (.inr a)) (hd a) }
  refine PolynomialRingsNs454.polynomial_rings_prop_lem_414 (n := n) (hn ▸ pow_ne_zero _ hM) four_ne_zero
    ((X.polynomial_rings_eq_of_card_norm_lem (by omega) (by omega) ⟨o, o₁⟩).transfer MvPolynomial.X fun ⟨P, c, d⟩ hP => ?_)
  obtain ⟨ξ, rfl⟩ := matrix_linear_exists_lem_762 (P := P) hM hP.1
  refine ⟨(ξ, c, d), hP, ?_, fun r => ?_⟩
  · simp only [X, o₂]
    ring
  · rw [MvPolynomial.aeval_X]
    cases r <;> simp only [X, o₂] <;> rfl

end CoreArithmeticNs2522
