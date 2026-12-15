import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic1674
import Proofs.PolynomialRings.CombinatoricsGraphNs334Sized2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522SumMem500
import Proofs.CoreArithmetic.CoreArithmeticUnitPart31

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.CoreArithmeticNs3868 CombinatoricsGraphNs334

open private card_le_lem_518 norm_eq_lem_50 norm_eq_of_matrix_lem_18 norm_eq_lem_244 has_deriv_deriv_prop_of_diff_lem_2 from Proofs.CombinatoricsGraph.CoreArithmeticNs2522CoreArithmeticEq

variable {g M : ℕ}

private theorem polynomial_rings_exists_lem_346 (hL : coreArithmeticDef_1530 g ≤ M) (h₄ : 4 ∣ M) {O : Subring ℂ}
    (hO : ∀ z : ℂ, z ^ (4 * M ^ 2) = 1 → z ∈ O) (f : Option (Fin g) → MatrixLinearNs1568 (Fin g) M) {P₀ : MatrixStruct36 g} (h₀ : MatrixLinearNs1282 P₀.1) :
    ∃ (S : Type) (_ : Fintype S) (X : CombinatoricsGraphNs742 (Sym2 (Fin g) ⊕ Fin g) (MatrixLinearNs1568 (Fin g) M) (MatrixLinearNs1568 (Fin g) M) (MatrixLinearNs1568 (Fin g) 2) S
      8 (4 * (g + 1))), X.Sized2 (core_arithmetic_eq_lem_14880 g M) ∧ X.Over O ∧ ∃ s : S, ∀ P : MatrixStruct36 g, MatrixLinearNs1282 P.1 → ∃ ξ ∈ X.domain,
        X.base s ξ = matrixDef_668 M P.1 ∧ X.fibre s ξ = matrixDef_362 M P.1 P.2 ∧
          X.form s ξ = (M ^ (8 * (g + 1)) : ℕ) * detDef_32 M f P ^ 4 := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  obtain ⟨fin, card⟩ := card_le_lem_518 (g := g) hM CoreArithmeticNs1942.CoreArithmeticNs44
  let := Fintype.ofFinite {s : CoreArithmeticNs1942 g M // s.CoreArithmeticNs44}
  obtain ⟨χ, hχ, ne⟩ := core_arithmetic_ne_zero_lem_420 core_arithmetic_eq_lem_21238 core_arithmetic_eq_lem_9618 hM h₄ h₀
  obtain ⟨o, o₁, o₂⟩ := CoreArithmeticNs1942.core_arithmetic_eq_lem_7642 (g := g) (M := M)
  obtain ⟨MatrixLinearNs1918, hR⟩ := combinatorics_graph_prop_lem_648 g
  have hC := norm_le_lem_1174 g hM (mul_ne_zero two_ne_zero MatrixLinearNs1918)
  generalize hn : M ^ (8 * (g + 1)) = n
  let W (s : CoreArithmeticNs1942 g M) (P : MatrixStruct36 g) : ℂ :=
    (of fun i t : Option (Fin g) => s.polynomial_rings_eq_lem_4394 P (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det
  have c₁ : Fintype.card (Sym2 (Fin g) ⊕ Fin g) ≤ (g + 2) ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have c₂ : Fintype.card (MatrixLinearNs1568 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : M ^ (2 * g) ≤ M ^ (2 * g * (g + 1)) := Nat.pow_le_pow_right hM.bot_lt (by nlinarith)
  have ex : ∀ s : CoreArithmeticNs1942 g M, CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1} (core_arithmetic_eq_lem_14880 g M) fun ξ =>
      sumDef_510 (coreArithmeticDef_618 g M) ξ ^ (4 * (g + 1)) * (n * W s (coreArithmeticDef_1602 M ξ) ^ 4) := fun s => by
    have k := s.card_abs_eq_lem_20 hM (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
    simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin, hn] at k
    refine k.mono (le_trans ?_ (show 4 * ((g + 2) * (M ^ 2 + M + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) ≤ _ by
      unfold core_arithmetic_eq_lem_14880; omega))
    nlinarith [Nat.mul_le_mul_left (g + 1) c₁]
  have up : ∀ (s : CoreArithmeticNs1942 g M) ξ, MatrixLinearNs1794 M (2 * IsCombinatoricsGraphNeZeroPred8 g) (coreArithmeticDef_1602 M ξ) →
      (∀ r t, ‖s.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) r t‖ ≤ core_arithmetic_eq_lem_14880 g M) ∧
        ‖n * W s (coreArithmeticDef_1602 M ξ) ^ 4‖ ≤ core_arithmetic_eq_lem_14880 g M := fun s ξ hξ => by
    have k := fun r t => (norm_eq_lem_50 hM s _ r t).trans_le (hC _ (MatrixLinearNs1794.sumDef_8 (mul_ne_zero two_ne_zero MatrixLinearNs1918) hξ) hξ _ _)
    have le : n * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * IsCombinatoricsGraphNeZeroPred8 g)) * 4 ^ g) ^ (g + 1)) ^ 4 ≤ core_arithmetic_eq_lem_14880 g M := by
      rw [← hn]
      exact Nat.le_add_left _ _
    generalize 3 ^ ((g + 4) * (2 * IsCombinatoricsGraphNeZeroPred8 g)) * 4 ^ g = C at k le
    refine ⟨fun r t => (k r t).trans (Nat.cast_le.2 (le_trans ?_ le)), le_trans ?_ (Nat.cast_le.2 le)⟩
    · exact (((Nat.le_self_pow g.succ_ne_zero C).trans (Nat.le_mul_of_pos_left _ (g + 1).factorial_pos)).trans
        (Nat.le_self_pow four_ne_zero _)).trans (Nat.le_mul_of_pos_left _ (hn ▸ pow_pos hM.bot_lt _))
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      gcongr
      exact (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _).trans_eq (by simp)
  have both : ∀ {s t : CoreArithmeticNs1942 g M} {P Q Z}, s.CoreArithmeticNs3616 P Q → t.CoreArithmeticNs3616 P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.polynomial_rings_eq_lem_4394 Q (.inl a) (.inl (.inl false))) = c • (fun a => t.polynomial_rings_eq_lem_4394 Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.polynomial_rings_eq_lem_4394 Q (.inr b) (.inl (.inl true))) = d • (fun b => t.polynomial_rings_eq_lem_4394 Z (.inr b) (.inl (.inl true))) ∧
      n * W s Q ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) * (n * W t Z ^ 4) := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_, ?_⟩
    · have e : c * _ = c' * _ := (h₁.value_2 (.inl a) false).symm.trans (h₃.value_2 (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.value_2 (.inr b) true).symm.trans (h₃.value_2 (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div, ← h₃.abs_le_lem_6 f, h₁.abs_le_lem_6 f,
        mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : CombinatoricsGraphNs742 (Sym2 (Fin g) ⊕ Fin g) (MatrixLinearNs1568 (Fin g) M) (MatrixLinearNs1568 (Fin g) M) (MatrixLinearNs1568 (Fin g) 2)
      {s : CoreArithmeticNs1942 g M // s.CoreArithmeticNs44} 8 (4 * (g + 1)) :=
    { domain := {ξ | MatrixLinearNs1282 (coreArithmeticDef_1602 M ξ).1}
      reduced := {ξ | CoreArithmeticNs3140 M (coreArithmeticDef_1602 M ξ)}
      base := fun s ξ a => s.1.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.polynomial_rings_eq_lem_4394 (coreArithmeticDef_1602 M ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ => n * W s.1 (coreArithmeticDef_1602 M ξ) ^ 4
      denominator := coreArithmeticDef_618 g M
      matrix_linear_le_of_mvpoly_poly_lem_2 := χ
      isOpen := cont_abs_eq_lem_10
      isPreconnected := convex_abs_eq_lem
      val_fld_4358 := fun ξ hξ => (CoreArithmeticNs3140.reduced hξ).absDef_314
      abelian_heights_mem_lem_42 := fun ξ hξ t ht => matrix_linear_eq_lem_12110 hξ ht
      prop_fld_250 := fun s a => ⟨_, by simpa using s.1.abs_eq_lem_94 hM (.inl a) false⟩
      prop_fld_386 := fun s b => ⟨_, by simpa using s.1.abs_eq_lem_94 hM (.inr b) true⟩
      card_abs_exists_lem_10 := fun s => ⟨_, ex s.1⟩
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
      upper := ⟨M ^ 2 * (4 * g + 8) * IsCombinatoricsGraphNeZeroPred8 g, core_arithmetic_eq_lem_14880 g M,
        {ξ | MatrixLinearNs1794 M (2 * IsCombinatoricsGraphNeZeroPred8 g) (coreArithmeticDef_1602 M ξ)}, fun ξ hξ => (hR M hM _ hξ).convex_measure_eventually_lem_2 MatrixLinearNs1918,
        fun ξ hξ => MatrixLinearNs1794.sumDef_8 (mul_ne_zero two_ne_zero MatrixLinearNs1918) hξ, fun ξ hξ B hB t ht => (hR M hM _ hξ).shift MatrixLinearNs1918 hB ht,
        fun s ξ hξ => ⟨fun _ => (up s.1 ξ hξ).1 _ _, fun _ => (up s.1 ξ hξ).1 _ _, (up s.1 ξ hξ).2⟩⟩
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
  have two : (g + 2) ^ 2 + 2 * g ≤ core_arithmetic_eq_lem_14880 g M := le_trans (by nlinarith [Nat.zero_le (M ^ 2 + M)])
    (show 4 * ((g + 2) * (M ^ 2 + M + 2 + 2 * g + (g + 2) ^ 2)) ≤ _ by unfold core_arithmetic_eq_lem_14880; omega)
  have sized : X.Sized2 (core_arithmetic_eq_lem_14880 g M) :=
    { card := ⟨by omega, by unfold core_arithmetic_eq_lem_14880; omega, by unfold core_arithmetic_eq_lem_14880; omega, by
        rw [← Nat.card_eq_fintype_card, core_arithmetic_eq_lem_14880]; omega⟩
      degree := le_trans (b := g * M ^ 2) (by simp [X, coreArithmeticDef_618, Finsupp.degree_eq_sum])
        (by unfold core_arithmetic_eq_lem_14880; omega)
      base := fun s a => by simpa using (s.1.abs_eq_lem_94 hM (.inl a) false).mono (B := core_arithmetic_eq_lem_14880 g M) (by omega)
      fibre := fun s b => by simpa using (s.1.abs_eq_lem_94 hM (.inr b) true).mono (B := core_arithmetic_eq_lem_14880 g M) (by omega)
      form := fun s => ex s.1
      upper := fun ξ hξ B hB t ht => by
        have k := (hR M hM _ hξ).shift MatrixLinearNs1918 (le_trans (by unfold core_arithmetic_eq_lem_14880; omega) hB) ht
        exact ⟨MatrixLinearNs1794.sumDef_8 (mul_ne_zero two_ne_zero MatrixLinearNs1918) k, fun s =>
          ⟨fun _ => (up s.1 _ k).1 _ _, fun _ => (up s.1 _ k).1 _ _, (up s.1 _ k).2⟩⟩ }
  have inside : X.Over O :=
    { base := fun s a => by simpa using s.1.core_arithmetic_mem_lem_138 hO (.inl a) false
      fibre := fun s b => by simpa using s.1.core_arithmetic_mem_lem_138 hO (.inr b) true
      form := fun s => by
        have k := s.1.det_card_mem_of_submodule_matrix_lem hO (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
        simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
          hn] at k
        exact k }
  refine ⟨_, _, X, sized, inside, ⟨o, o₁⟩, fun P hP => ?_⟩
  obtain ⟨ξ, rfl⟩ := matrix_linear_exists_lem_762 hM hP.1
  refine ⟨ξ, hP, ?_, ?_, ?_⟩ <;> simp only [X, W, o₂] <;> rfl

private theorem diff_eq_of_matrix_lem_32 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (b : MatrixLinearNs1568 (Fin g) M) :
    Differentiable ℂ fun z => matrixDef_362 M Ω z b := by
  obtain ⟨f, f₁, f₂⟩ := h.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h (IsConvexMeasureExistsPred2 b)
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  have e : (fun z => matrixDef_362 M Ω z b) = fun z => coreArithmeticDef_2526 b * f z := by
    funext z
    obtain ⟨a, rfl⟩ := P.surjective z
    have e := congrFun (matrix_linear_eq_lem_2634 (P := (Ω, convex_measure_exists_lem_240 Ω a)) h b) (.inl (.inl true))
    simp only [derivAbsDef_20, derivAbsDef_14, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, matrixDef_430,
      matrixAbsDef_4, one_mul] at e
    have e' := (sum_eq_lem_754 h.1 (IsConvexMeasureExistsPred2 b) a).symm.trans (f₂ a)
    rw [ofReal_one, one_mul] at e'
    rw [hP, e, mul_left_cancel₀ (matrix_linear_ne_zero_lem_362 _) e']
  rw [e]
  exact f₁.const_mul _

private theorem polynomial_rings_eq_of_matrix_lem_116 {τ : Matrix (Fin g) (Fin g) ℂ} (h : Siegel τ) (z : Fin g → ℂ)
    (f : Option (Fin g) → CoreArithmeticNs3768 g M) :
    detDef_32 M f (τ, z) = matrixDef_878 M τ z f / (2 * Real.pi * Complex.I) ^ g := by
  have e := det_mul_row (fun t : Option (Fin g) => t.elim (1 : ℂ) fun _ => (2 * Real.pi * Complex.I)⁻¹)
    (of fun s t : Option (Fin g) => t.elim (matrixDef_362 M τ z (f s)) fun j =>
      fderiv ℂ (fun w => matrixDef_362 M τ w (f s)) z (Pi.single j 1))
  rw [Fintype.prod_option] at e
  simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [div_eq_inv_mul, ← inv_pow, matrixDef_878, ← e, detDef_32]
  congr 1
  ext s t
  cases t with
  | none => simp [derivAbsDef_20, derivAbsDef_14]
  | some j =>
    have d := ((diff_eq_of_matrix_lem_32 h (f s)) z).hasFDerivAt.hasLineDerivAt (Pi.single j 1)
    simp only [HasLineDerivAt, ← Pi.single_smul, smul_eq_mul, mul_one] at d
    simp only [of_apply, Option.elim_some, derivAbsDef_20, derivAbsDef_14, Sum.elim_inr, d.deriv, div_eq_inv_mul]

theorem polynomial_rings_prop_lem_826 :
    IsPolynomialRingsLtPred38 coreArithmeticDef_1674 coreArithmeticDef_2858 := by
  intro g
  refine ⟨by unfold coreArithmeticDef_1674 coreArithmeticDef_1530; positivity, fun M hM hd => ⟨Nat.factorial_pos _, fun f => ?_⟩⟩
  have le : 4 * coreArithmeticDef_1530 g ≤ M := Nat.le_of_dvd hM hd
  have h4 : 4 * M ^ 2 ≠ 0 := by positivity
  have hζ := Complex.isPrimitiveRoot_exp _ h4
  generalize exp (2 * Real.pi * I / (4 * M ^ 2 : ℕ)) = ζ at hζ
  have key : CombinatoricsGraphNs942 (coreArithmeticDef_142 g M) (abelianHeightsDef_650 (core_arithmetic_eq_lem_4970 g M) * (4 * M ^ 2) * 4 ^ g * 4)
      {d : MatrixStruct36 g × ℂˣ × ℂˣ | Siegel d.1.1}
      (fun d => Sum.elim (fun c => (d.2.1 : ℂ) * matrixDef_668 M d.1.1 c)
        fun c => (d.2.2 : ℂ) * matrixDef_362 M d.1.1 d.1.2 c)
      fun d => d.2.1 ^ 2 * d.2.2 ^ (g + 1) * detDef_32 M f d.1 := by
    rcases Set.eq_empty_or_nonempty {P : MatrixStruct36 g | Siegel P.1} with e | ⟨P₀, h₀⟩
    · refine ⟨1, 1, one_ne_zero, Nat.succ_le_of_lt ?_, by simp, by simp,
        fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
      unfold coreArithmeticDef_142 abelianHeightsDef_400
      positivity
    have := NeZero.mk h4
    obtain ⟨S, _, X, hA, hO, s, hX⟩ := polynomial_rings_exists_lem_346 (by omega) ((dvd_mul_right _ _).trans hd)
      (O := (Algebra.adjoin ℤ {ζ}).toSubring) (fun z hz => by
        obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
        exact pow_mem (Algebra.self_mem_adjoin_singleton ℤ ζ) i) f h₀
    refine CombinatoricsGraphNs942.polynomial_rings_prop_lem_414 (pow_ne_zero _ hM.ne') four_ne_zero ((X.IsMvpolyPolySuppNeZeroPred hA h4 hζ.pow_eq_one hO (by omega)
      (by omega) (e := 4 ^ g) (by positivity) ?_ s).transfer MvPolynomial.X fun ⟨P, c, d⟩ hP => ?_)
    · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
      omega
    · obtain ⟨ξ, hξ, e₁, e₂, e₃⟩ := hX P hP
      refine ⟨(ξ, c, d), hξ, ?_, fun r => by simp only [e₁, e₂, MvPolynomial.aeval_X]⟩
      simp only [e₃]
      ring
  obtain ⟨q, h₁, h₂, h₃⟩ := key.mvpoly_poly_coeff_eq_zero_lem_16
  refine ⟨q, h₁, h₂, fun τ z s t hτ => ?_⟩
  rw [← polynomial_rings_eq_of_matrix_lem_116 hτ]
  exact h₃ ((τ, z), s, t) hτ

end CoreArithmeticNs2522
