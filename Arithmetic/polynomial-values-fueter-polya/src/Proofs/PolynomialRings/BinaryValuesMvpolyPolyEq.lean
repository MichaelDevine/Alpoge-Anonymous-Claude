module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section

namespace Arithmetic2.Deduction.BinaryValues

open scoped Polynomial

namespace PolynomialRingsNs2302

theorem mvpoly_poly_eq_lem_1440 (f : BinaryPolynomial) (p q : ℚ[X]) (t : ℚ) :
    (MvPolynomial.aeval ![p, q] f).eval t = ev f (p.eval t, q.eval t) := by
  change _ = MvPolynomial.eval ![p.eval t, q.eval t] f
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => fin_cases i <;> simp [hf]

theorem mvpoly_poly_eq_lem_1582 (f : BinaryPolynomial) (p q s : ℚ[X]) :
    MvPolynomial.aeval ![p.comp s, q.comp s] f = (MvPolynomial.aeval ![p, q] f).comp s := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg, Polynomial.add_comp]
  | mul_X f i hf => fin_cases i <;> simp [hf, Polynomial.mul_comp]

theorem polynomial_rings_exists_lem_752 {H : BinaryPolynomial} (hH : H ≠ 0) {z : ℤ × ℤ} (h : val H z = 0) :
    ∃ G ∈ UniqueFactorizationMonoid.factors H, val G z = 0 := by
  simp only [val, ev] at h ⊢
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hH
  set φ := MvPolynomial.eval ![((z.1 : ℤ) : ℚ), ((z.2 : ℤ) : ℚ)]
  have hu' : φ (UniqueFactorizationMonoid.factors H).prod * φ (u : BinaryPolynomial) = 0 := by
    rw [← map_mul, hu, h]
  have coeff_ne_zero_of_val_lem : φ (u : BinaryPolynomial) ≠ 0 := (u.isUnit.map φ).ne_zero
  have h0 := (mul_eq_zero.mp hu').resolve_right coeff_ne_zero_of_val_lem
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
  exact h0

theorem card_le_of_abs_lem_24 (V : Finset ℚ) (P : ℚ → Prop) (C : ℝ)
    (hC : ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ, (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ P r) →
      (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ))
    (N : ℝ) (hN : 1 ≤ N) (T : Finset ℚ) (hT : ∀ r ∈ T, |(r : ℝ)| ≤ N ∧ (r ∉ V → P r)) :
    (T.card : ℝ) ≤ (V.card + C) * N ^ (1 / 2 : ℝ) := by
  classical
  have h1 : T ⊆ V ∪ T.filter (fun r => r ∉ V) := by
    intro r hr
    by_cases h : r ∈ V
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h⟩)
  have h2 : (T.card : ℝ) ≤ V.card + (T.filter (fun r => r ∉ V)).card := by
    exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 := hC N hN (T.filter (fun r => r ∉ V)) fun r hr => by
    obtain ⟨h_mem_hyp_1330, h_step_hyp_27662⟩ := Finset.mem_filter.mp hr
    exact ⟨(hT r h_mem_hyp_1330).1, (hT r h_mem_hyp_1330).2 h_step_hyp_27662⟩
  have h4 : (1 : ℝ) ≤ N ^ (1 / 2 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have h5 : (V.card : ℝ) ≤ V.card * N ^ (1 / 2 : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) h4
  rw [add_mul]
  linarith

theorem card_abs_exists_of_nat_deg_lem (SL : IsPolyDerivCardExistsPred) (g : ℚ[X]) (hg : 2 ≤ g.natDegree) :
    ∃ C : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
      (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ t : ℤ, g.eval (t : ℚ) = r) →
        (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ) := by
  classical
  set d := g.natDegree with hd
  set matrixDef_32 : ℝ[X] := g.map (algebraMap ℚ ℝ) with h_eq_hyp_9244
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hd
    omega
  have hlc : (g.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hg0
  set PolynomialRingsNs2010 : ℝ := |(d.factorial : ℝ) * (g.leadingCoeff : ℝ)| with hLc
  have h_lt_hyp_998 : 0 < PolynomialRingsNs2010 := abs_pos.mpr (mul_ne_zero (by exact_mod_cast d.factorial_ne_zero) hlc)
  have diff_deriv_eq_lem_12 : ∀ x : ℝ,
      (Polynomial.derivative^[d] matrixDef_32).eval x = (d.factorial : ℝ) * (g.leadingCoeff : ℝ) := by
    intro x
    have IsPolyCoeffNatDegLePred6 : (Polynomial.derivative^[d] matrixDef_32).natDegree = 0 := by
      have h1 := Polynomial.natDegree_iterate_derivative matrixDef_32 d
      have h2 : matrixDef_32.natDegree = d := Polynomial.natDegree_map _
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero IsPolyCoeffNatDegLePred6, Polynomial.eval_C,
      Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul, h_eq_hyp_9244,
      Polynomial.coeff_map]
    rw [hd, Polynomial.coeff_natDegree]
    simp
  obtain ⟨C, hC⟩ := SL d (by omega)
  set K : ℝ := 1 + 1 / PolynomialRingsNs2010 ^ (1 / (d : ℝ)) with hK
  refine ⟨max C 0 * K, fun N hN T hT => ?_⟩
  have val_fld_4070 : (0 : ℝ) ≤ N := by linarith
  choose! matrix_linear_eq_zero_of_norm_lem_2 htf using fun r hr => (hT r hr).2
  have hinj : Set.InjOn matrix_linear_eq_zero_of_norm_lem_2 T := by
    intro r₁ h₁ r₂ h₂ he
    rw [← htf r₁ h₁, ← htf r₂ h₂, he]
  have hcard : (T.image matrix_linear_eq_zero_of_norm_lem_2).card = T.card := Finset.card_image_of_injOn hinj
  set M : ℝ := ∑ n ∈ T.image matrix_linear_eq_zero_of_norm_lem_2, |(n : ℝ)| with hM
  have h_mem_hyp_2430 : ∀ n ∈ T.image matrix_linear_eq_zero_of_norm_lem_2, (n : ℝ) ∈ Set.Icc (-M) M ∧ |matrixDef_32.eval (n : ℝ)| ≤ N := by
    intro n hn
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
    have hle : |((matrix_linear_eq_zero_of_norm_lem_2 r : ℤ) : ℝ)| ≤ M :=
      Finset.single_le_sum (f := fun n : ℤ => |(n : ℝ)|) (fun _ _ => abs_nonneg _) hn
    refine ⟨abs_le.mp hle, ?_⟩
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : matrixDef_32.eval ((matrix_linear_eq_zero_of_norm_lem_2 r : ℤ) : ℝ) = ((g.eval ((matrix_linear_eq_zero_of_norm_lem_2 r : ℤ) : ℚ) : ℚ) : ℝ) := by
      rw [h_eq_hyp_9244, Polynomial.eval_map]
      simp
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, htf r hr]
    exact (hT r hr).1
  have hbound := hC matrixDef_32 (-M) M PolynomialRingsNs2010 N (T.image matrix_linear_eq_zero_of_norm_lem_2) h_lt_hyp_998 val_fld_4070 (fun x _ => by rw [diff_deriv_eq_lem_12]) h_mem_hyp_2430
  rw [hcard] at hbound
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hg
  have he : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hdR
  have hX : (N / PolynomialRingsNs2010) ^ (1 / (d : ℝ)) ≤ N ^ (1 / 2 : ℝ) / PolynomialRingsNs2010 ^ (1 / (d : ℝ)) := by
    rw [Real.div_rpow val_fld_4070 h_lt_hyp_998.le]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN he) (by positivity)
  have h1 : (1 : ℝ) ≤ N ^ (1 / 2 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have h_step_hyp_61424 : 0 ≤ (N / PolynomialRingsNs2010) ^ (1 / (d : ℝ)) := by positivity
  have hsum : 1 + (N / PolynomialRingsNs2010) ^ (1 / (d : ℝ)) ≤ K * N ^ (1 / 2 : ℝ) := by
    have : N ^ (1 / 2 : ℝ) / PolynomialRingsNs2010 ^ (1 / (d : ℝ)) = 1 / PolynomialRingsNs2010 ^ (1 / (d : ℝ)) * N ^ (1 / 2 : ℝ) := by
      ring
    rw [hK, add_mul, one_mul]
    linarith
  calc (T.card : ℝ) ≤ C * (1 + (N / PolynomialRingsNs2010) ^ (1 / (d : ℝ))) := hbound
    _ ≤ max C 0 * (1 + (N / PolynomialRingsNs2010) ^ (1 / (d : ℝ))) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * (K * N ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hsum (le_max_right _ _)
    _ = max C 0 * K * N ^ (1 / 2 : ℝ) := by ring

theorem card_abs_exists_of_mvpoly_poly_lem (CoreArithmeticNs2008 : IsPolynomialRingsExistsPred120) (MatrixLinearNs1270 : IsIrredAbsExistsPred) (f G : BinaryPolynomial) (hG : Irreducible G)
    (hno : ¬ ∃ p q : ℚ[X], (0 < p.natDegree ∨ 0 < q.natDegree) ∧ MvPolynomial.aeval ![p, q] G = 0) :
    ∃ C : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
      (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r) →
        (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨E, C₀, A, hE⟩ := MatrixLinearNs1270 f G hG
  set ε : ℝ := 1 / (2 * ((A : ℝ) + 1)) with hε
  have h_lt_hyp_2054 : 0 < ε := by positivity
  obtain ⟨C₁, hC₁⟩ := CoreArithmeticNs2008 G ε hG.ne_zero h_lt_hyp_2054
  set K : ℝ := max 1 (|C₀| * 2 ^ A) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hAε : (A : ℝ) * ε ≤ 1 / 2 := by
    rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have key : ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
      (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r ∧ r ∉ E) →
        (T.card : ℝ) ≤ max C₁ 0 * K ^ ε * N ^ (1 / 2 : ℝ) := by
    intro N hN T hT
    have val_fld_4070 : (0 : ℝ) ≤ N := by linarith
    choose! schemesCurvesDef_654 hzf using fun r hr => (hT r hr).2
    have hinj : Set.InjOn schemesCurvesDef_654 T := by
      intro r₁ h₁ r₂ h₂ he
      rw [← (hzf r₁ h₁).2.1, ← (hzf r₂ h₂).2.1, he]
    have hcard : (T.image schemesCurvesDef_654).card = T.card := Finset.card_image_of_injOn hinj
    set Y : ℝ := K * N ^ A with hY
    have h_le_hyp_11368 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ hN)
    have h_mem_hyp_2430 : ∀ z ∈ T.image schemesCurvesDef_654, matrix_linear_le_lem_4 z ≤ Y ∧ val G z = 0 ∧ ¬ ∃ p q : ℚ[X],
        (0 < p.natDegree ∨ 0 < q.natDegree) ∧ p.eval 0 = z.1 ∧ q.eval 0 = z.2 ∧
          MvPolynomial.aeval ![p, q] G = 0 := by
      intro z hz
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨h_ne_zero_hyp_1506, hfr, h_step_hyp_8888⟩ := hzf r hr
      refine ⟨?_, h_ne_zero_hyp_1506, ?_⟩
      · have h1 := hE (schemesCurvesDef_654 r) h_ne_zero_hyp_1506 (by rw [hfr]; exact h_step_hyp_8888)
        have h2 : |(val f (schemesCurvesDef_654 r) : ℝ)| ≤ N := by rw [hfr]; exact (hT r hr).1
        have h3 : (1 + |(val f (schemesCurvesDef_654 r) : ℝ)|) ^ A ≤ (2 * N) ^ A :=
          pow_le_pow_left₀ (by positivity) (by linarith) A
        calc matrix_linear_le_lem_4 (schemesCurvesDef_654 r) ≤ C₀ * (1 + |(val f (schemesCurvesDef_654 r) : ℝ)|) ^ A := h1
          _ ≤ |C₀| * (1 + |(val f (schemesCurvesDef_654 r) : ℝ)|) ^ A :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |C₀| * (2 * N) ^ A := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
          _ = |C₀| * 2 ^ A * N ^ A := by rw [mul_pow]; ring
          _ ≤ K * N ^ A := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · rintro ⟨p, q, hpq, -, -, h_dvd_hyp_36⟩
        exact hno ⟨p, q, hpq, h_dvd_hyp_36⟩
    have hbound := hC₁ Y h_le_hyp_11368 (T.image schemesCurvesDef_654) h_mem_hyp_2430
    rw [hcard] at hbound
    have h_le_hyp_13054 : Y ^ ε ≤ K ^ ε * N ^ (1 / 2 : ℝ) := by
      rw [hY, Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast_mul val_fld_4070]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hAε) (by positivity)
    calc (T.card : ℝ) ≤ C₁ * Y ^ ε := hbound
      _ ≤ max C₁ 0 * Y ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C₁ 0 * (K ^ ε * N ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h_le_hyp_13054 (le_max_right _ _)
      _ = max C₁ 0 * K ^ ε * N ^ (1 / 2 : ℝ) := by ring
  refine ⟨E.card + max C₁ 0 * K ^ ε, fun N hN T hT => ?_⟩
  refine card_le_of_abs_lem_24 E (fun r => ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r ∧ r ∉ E) _ key N hN T
    fun r hr => ⟨(hT r hr).1, fun h_step_hyp_8888 => ?_⟩
  obtain ⟨z, hz, hfz⟩ := (hT r hr).2
  exact ⟨z, hz, hfz, h_step_hyp_8888⟩

def CombinatoricsGraphNs292 (f G : BinaryPolynomial) (L : Finset (ℚ[X] × ℚ[X])) (C : ℝ) : Prop :=
  ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
    (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r ∧
      ∀ l ∈ L, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ))) →
    (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_474 (SL : IsPolyDerivCardExistsPred) (f G : BinaryPolynomial) (p₀ q₀ : ℚ[X]) (E : Finset (ℤ × ℤ))
    (hE : ∀ z : ℤ × ℤ, val G z = 0 → z ∉ E →
      ∃ t : ℤ, (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))) :
    ∃ L : Finset (ℚ[X] × ℚ[X]), (∀ l ∈ L, MvPolynomial.aeval ![l.1, l.2] f = Polynomial.X) ∧
      ∃ C : ℝ, CombinatoricsGraphNs292 f G L C := by
  classical
  set g := MvPolynomial.aeval ![p₀, q₀] f with hg
  set V : Finset ℚ := E.image (val f) with hV
  have hbase : ∀ z : ℤ × ℤ, val G z = 0 → val f z ∉ V → ∃ t : ℤ, val f z = g.eval (t : ℚ) ∧
      (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z hz hzV
    have h_abs_hyp_52 : z ∉ E := fun h => hzV (Finset.mem_image_of_mem _ h)
    obtain ⟨t, ht⟩ := hE z hz h_abs_hyp_52
    refine ⟨t, ?_, ht⟩
    rw [hg, mvpoly_poly_eq_lem_1440, ht]
    rfl
  by_cases h2 : 2 ≤ g.natDegree
  · obtain ⟨C, hC⟩ := card_abs_exists_of_nat_deg_lem SL g h2
    refine ⟨∅, by simp, V.card + C, fun N hN T hT => card_le_of_abs_lem_24 V
      (fun r => ∃ t : ℤ, g.eval (t : ℚ) = r) C hC N hN T fun r hr => ⟨(hT r hr).1, fun h_step_hyp_27662 => ?_⟩⟩
    obtain ⟨z, hz, hfz, -⟩ := (hT r hr).2
    obtain ⟨t, ht, -⟩ := hbase z hz (by rw [hfz]; exact h_step_hyp_27662)
    exact ⟨t, by rw [← ht, hfz]⟩
  by_cases h1 : g.natDegree = 1
  · set a := g.coeff 1 with h_step_hyp_7092
    set b := g.coeff 0 with h_step_hyp_47810
    have h_step_hyp_4618 : g = Polynomial.C a * Polynomial.X + Polynomial.C b :=
      Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
    have ha : a ≠ 0 := by
      have hg0 : g ≠ 0 := by
        rintro h
        rw [h] at h1
        simp at h1
      have := Polynomial.leadingCoeff_ne_zero.mpr hg0
      rwa [Polynomial.leadingCoeff, h1] at this
    set s : ℚ[X] := Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C b) with h_step_hyp_21154
    refine ⟨{(p₀.comp s, q₀.comp s)}, ?_, V.card + 0, fun N hN T hT => card_le_of_abs_lem_24 V
      (fun _ => False) 0 ?_ N hN T fun r hr => ⟨(hT r hr).1, fun h_step_hyp_27662 => ?_⟩⟩
    · intro l hl
      rw [Finset.mem_singleton] at hl
      subst hl
      change MvPolynomial.aeval ![p₀.comp s, q₀.comp s] f = Polynomial.X
      rw [mvpoly_poly_eq_lem_1582]
      change g.comp s = _
      rw [h_step_hyp_4618, h_step_hyp_21154]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1, one_mul]
      ring
    · intro N _ T hT
      have val_fld_2864 : T = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => (hT r hr).2
      simp [val_fld_2864]
    · obtain ⟨z, hz, hfz, hL⟩ := (hT r hr).2
      obtain ⟨t, ht, matrix_linear_exists_lem_288⟩ := hbase z hz (by rw [hfz]; exact h_step_hyp_27662)
      apply hL _ (Finset.mem_singleton_self _)
      have hst : s.eval r = t := by
        rw [h_step_hyp_21154, ← hfz, ht, h_step_hyp_4618]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_add]
        field_simp
        ring
      simp only [Polynomial.eval_comp, hst]
      exact matrix_linear_exists_lem_288
  · have h0 : g.natDegree = 0 := by omega
    refine ⟨∅, by simp, V.card + 1, fun N hN T hT =>
      card_le_of_abs_lem_24 V (fun r => r          = g.coeff 0) 1 ?_ N hN T
        fun r hr => ⟨(hT r hr).1, fun h_step_hyp_27662 => ?_⟩⟩
    · intro N hN T hT
      have hle : T.card ≤ 1 := Finset.card_le_one.mpr fun r₁ h₁ r₂ h₂ => by
        rw [(hT r₁ h₁).2, (hT r₂ h₂).2]
      have h4 : (1 : ℝ) ≤ N ^ (1 / 2 : ℝ) := Real.one_le_rpow hN (by norm_num)
      calc (T.card : ℝ) ≤ 1 := by exact_mod_cast hle
        _ ≤ 1 * N ^ (1 / 2 : ℝ) := by linarith
    · obtain ⟨z, hz, hfz, -⟩ := (hT r hr).2
      obtain ⟨t, ht, -⟩ := hbase z hz (by rw [hfz]; exact h_step_hyp_27662)
      rw [← hfz, ht]
      nth_rewrite 1 [Polynomial.eq_C_of_natDegree_eq_zero h0]
      exact Polynomial.eval_C

theorem polynomial_rings_mem_of_has_deriv_deriv_lem (CoreArithmeticNs2008 : IsPolynomialRingsExistsPred120) (SL : IsPolyDerivCardExistsPred) (MatrixLinearNs922 : PolynomialRingsNs42) (MatrixLinearNs1270 : IsIrredAbsExistsPred) (f G : BinaryPolynomial)
    (hG : Irreducible G) :
    ∃ L : Finset (ℚ[X] × ℚ[X]), (∀ l ∈ L, MvPolynomial.aeval ![l.1, l.2] f = Polynomial.X) ∧
      ∃ C : ℝ, CombinatoricsGraphNs292 f G L C := by
  by_cases coreArithmeticDef_1500 : ∃ p q : ℚ[X], (0 < p.natDegree ∨ 0 < q.natDegree) ∧
      MvPolynomial.aeval ![p, q] G = 0
  · obtain ⟨p, q, hpq, h_dvd_hyp_36⟩ := coreArithmeticDef_1500
    obtain ⟨p₀, q₀, E, hE⟩ := MatrixLinearNs922 G p q hG hpq h_dvd_hyp_36
    exact polynomial_rings_prop_of_mvpoly_poly_lem_474 SL f G p₀ q₀ E hE
  · obtain ⟨C, hC⟩ := card_abs_exists_of_mvpoly_poly_lem CoreArithmeticNs2008 MatrixLinearNs1270 f G hG coreArithmeticDef_1500
    refine ⟨∅, by simp, C, fun N hN T hT => hC N hN T fun r hr => ?_⟩
    obtain ⟨h1, z, hz, hfz, -⟩ := hT r hr
    exact ⟨h1, z, hz, hfz⟩

end PolynomialRingsNs2302

open PolynomialRingsNs2302 in
theorem mvpoly_poly_irred_exists_lem_4 : IsPolynomialRingsEqPred62 := by
  intro CoreArithmeticNs2008 SL MatrixLinearNs922 MatrixLinearNs1270 f H hH
  classical
  have hc : ∀ G : BinaryPolynomial, ∃ L : Finset (ℚ[X] × ℚ[X]), ∃ C : ℝ, Irreducible G →
      (∀ l ∈ L, MvPolynomial.aeval ![l.1, l.2] f = Polynomial.X) ∧ CombinatoricsGraphNs292 f G L C := by
    intro G
    by_cases hG : Irreducible G
    · obtain ⟨L, hL, C, hC⟩ := polynomial_rings_mem_of_has_deriv_deriv_lem CoreArithmeticNs2008 SL MatrixLinearNs922 MatrixLinearNs1270 f G hG
      exact ⟨L, C, fun _ => ⟨hL, hC⟩⟩
    · exact ⟨∅, 0, fun h => absurd h hG⟩
  choose SchemesCurvesNs922 MatrixLinearNs730 h_ne_zero_hyp_538 using hc
  set F := (UniqueFactorizationMonoid.factors H).toFinset with hF
  have hirr : ∀ G ∈ F, Irreducible G := fun G hG =>
    UniqueFactorizationMonoid.irreducible_of_factor G (Multiset.mem_toFinset.mp hG)
  refine ⟨F.biUnion SchemesCurvesNs922, ∑ G ∈ F, MatrixLinearNs730 G, ?_, fun N hN T hT => ?_⟩
  · intro l hl
    obtain ⟨G, hG, hl⟩ := Finset.mem_biUnion.mp hl
    exact (h_ne_zero_hyp_538 G (hirr G hG)).1 l hl
  · set MatrixLinearNs948 : BinaryPolynomial → Finset ℚ := fun G => T.filter fun r => ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r ∧
      ∀ l ∈ SchemesCurvesNs922 G, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ)) with h_supp_finite_hyp_2
    have hsub : T ⊆ F.biUnion MatrixLinearNs948 := by
      intro r hr
      obtain ⟨-, z, h_step_hyp_24646, hfz, hL⟩ := hT r hr
      obtain ⟨G, h_measurable_hyp_90, h_step_hyp_8710⟩ := polynomial_rings_exists_lem_752 hH h_step_hyp_24646
      have h_le_hyp_14450 : G ∈ F := Multiset.mem_toFinset.mpr h_measurable_hyp_90
      exact Finset.mem_biUnion.mpr ⟨G, h_le_hyp_14450, Finset.mem_filter.mpr ⟨hr, z, h_step_hyp_8710, hfz,
        fun l hl => hL l (Finset.mem_biUnion.mpr ⟨G, h_le_hyp_14450, hl⟩)⟩⟩
    have hcard : (T.card : ℝ) ≤ ∑ G ∈ F, ((MatrixLinearNs948 G).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hG : ∀ G ∈ F, ((MatrixLinearNs948 G).card : ℝ) ≤ MatrixLinearNs730 G * N ^ (1 / 2 : ℝ) := fun G hG =>
      (h_ne_zero_hyp_538 G (hirr G hG)).2 N hN (MatrixLinearNs948 G) fun r hr => by
        obtain ⟨h_mem_hyp_1330, hw⟩ := Finset.mem_filter.mp hr
        exact ⟨(hT r h_mem_hyp_1330).1, hw⟩
    calc (T.card : ℝ) ≤ ∑ G ∈ F, ((MatrixLinearNs948 G).card : ℝ) := hcard
      _ ≤ ∑ G ∈ F, MatrixLinearNs730 G * N ^ (1 / 2 : ℝ) := Finset.sum_le_sum hG
      _ = (∑ G ∈ F, MatrixLinearNs730 G) * N ^ (1 / 2 : ℝ) := (Finset.sum_mul _ _ _).symm

end Arithmetic2.Deduction.BinaryValues
