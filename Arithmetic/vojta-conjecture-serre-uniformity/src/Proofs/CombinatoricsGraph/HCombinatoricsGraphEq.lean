module
public import Proofs.MatrixLinear.HPrimeZmodExists
public import Proofs.CoreArithmetic.DMatrix10

@[expose] public section

open Corollaries UpperHalfPlane Matrix Module Real
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.H
noncomputable section

variable {p : ℕ} [Fact p.Prime] {φ : matrixZmodDef_32 p}

theorem combinatorics_graph_eq_of_det_zmod_lem {h : matrixZmodDef_32 p} {t : ZMod p} (tr : φ.trace = 0) (d : h.det ≠ 0) (e : h * φ = t • φ) : MatrixLinearNs1586 φ h := by
  have a : φ.adjugate = -φ := by
    rw [trace_fin_two] at tr
    simp [artinGaloisDef_934, adjugate_fin_two, eq_neg_of_add_eq_zero_left tr]
  have b := congrArg (adjugate · * h) e
  simp only [adjugate_mul_distrib, adjugate_smul, a, mul_assoc, adjugate_mul, Fintype.card_fin, mul_smul_one,
    smul_mul_assoc, neg_mul, smul_neg, neg_inj, Nat.add_one_sub_one, pow_one] at b
  exact ⟨t / h.det * t, by rw [mul_smul, ← b, smul_smul, div_mul_cancel₀ _ d, e]⟩

theorem combinatorics_graph_eq_of_det_lem {P Q Q' : MatrixLinearNs718} {σ σ' : ℂ ≃+* ℂ} {M M' : matrixZmodDef_32 p} {X X' : MatrixLinearNs2774} (cm : WithoutComplexMultiplication P.τ) (n0 : φ ≠ 0)
    (tr : φ.trace = 0) (c : IsCardLePred12 p P.τ) (r : MatrixLinearNs100 σ P Q p M) (r' : MatrixLinearNs100 σ' P Q' p M') (a : MatrixLinearNs120 X) (a' : MatrixLinearNs120 X')
    (b : CoreArithmeticNs3616 X P.τ Q.τ) (b' : CoreArithmeticNs3616 X' P.τ Q'.τ) (t : PolynomialRingsNs104 φ (M⁻¹ * zmodZmodDef p X) X.det)
    (t' : PolynomialRingsNs104 φ (M'⁻¹ * zmodZmodDef p X') X'.det) (e : X'.det = X.det) :
    discrMatrixDef Q'.τ = discrMatrixDef Q.τ ∧ (Q'.c₄ = Q.c₄ → Q'.c₆ = Q.c₆ → ConvexMeasureFixedNs (σ'.trans σ.symm) P.τ φ ∧
      σ'.trans σ.symm P.c₄ = P.c₄ ∧ σ'.trans σ.symm P.c₆ = P.c₆) := by
  have hp := (Fact.out : p.Prime)
  have u := r.2.2.1
  have u' := r'.2.2.1
  rw [e] at t'
  obtain ⟨g, g1, g2⟩ := IsCoreArithmeticEqPred2 hp c (t := ![Q.τ, P.τ, Q'.τ]) (Fin.forall_fin_succ.2 ⟨⟨σ, prime_ne_zero_lem_6 r⟩,
    Fin.forall_fin_two.2 ⟨⟨.refl _, rfl⟩, σ', prime_ne_zero_lem_6 r'⟩⟩) (D.det_eq_lem_290 a) a' (det_eq_lem_244 b) b' (e.trans D.det_eq_lem_62.symm) (by
      rw [D.det_eq_lem_62]
      rcases t with t | ⟨z, d, d2, k, hk⟩
      · exact .inl t.1
      obtain ⟨-, -, -, k', hk'⟩ := t'.resolve_left (·.1 d)
      refine .inr ⟨d2, ?_⟩
      rw [zmod_le_lem_74, sum_zmod_le_lem_14, ← mul_nonsing_inv_cancel_left M (zmodZmodDef p X) u, ← mul_nonsing_inv_cancel_left M' (zmodZmodDef p X') u',
        hk, hk', adjugate_mul_distrib, adjugate_smul, mul_assoc, ← mul_assoc (k' • φ), smul_mul_smul_comm,
        mul_adjugate, z]
      simp)
  replace g2 : Q'.τ = g • Q.τ := g2
  refine ⟨(D.artin_galois_eq_lem_82 (g2 ▸ matrix_linear_eq_lem_12986 g Q.τ) g.2).symm, fun h4 core_arithmetic_eq_lem_23628 => ?_⟩
  have x : X' = g.1 * X := smul_right_injective _ b.1.ne' (by
    have := congrArg (· * X) g1
    simpa only [mul_assoc, adjugate_mul, mul_smul_one, D.det_eq_lem_62, smul_mul_assoc] using this)
  obtain ⟨R, ArtinGaloisNs1956, ArtinGaloisNs2846, MatrixLinearNs1518, hR⟩ := abs_le_of_sum_lem hp.one_lt r' g2
  obtain rfl := abelian_heights_eq_lem_96 (D.core_arithmetic_eq_lem_17518 cm b) ArtinGaloisNs1956 (ArtinGaloisNs2846.trans h4) (MatrixLinearNs1518.trans core_arithmetic_eq_lem_23628)
  have k := det_eq_lem_20 (hR p M' hp.one_lt r') (core_arithmetic_eq_lem_7344 r)
  have y : M⁻¹ * (zmodZmodDef p g.1.adjugate * M') * (M'⁻¹ * zmodZmodDef p X') = M⁻¹ * zmodZmodDef p X := by
    rw [mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ u', ← zmod_le_lem_74, x, ← mul_assoc, adjugate_mul, g.2,
      one_smul, one_mul]
  have n : M'⁻¹ * zmodZmodDef p X' ≠ 0 := fun z => D.abelian_heights_ne_zero_lem_304 (l := p) a' (by
    rw [← mul_nonsing_inv_cancel_left M' (zmodZmodDef p X') u', z, mul_zero])
  have dt : (M'⁻¹ * zmodZmodDef p X').det = M'⁻¹.det * X.det := by rw [det_mul, det_zmod_eq_lem, e]
  generalize M⁻¹ * (zmodZmodDef p g.1.adjugate * M') = h at k y
  generalize M'⁻¹ * zmodZmodDef p X' = A' at y n dt t'
  obtain ⟨s, hs⟩ : MatrixLinearNs1586 φ h := by
    rcases t with t | ⟨z, d, d2, l, hl⟩
    · have d : A'.det ≠ 0 := dt ▸ mul_ne_zero (isUnit_nonsing_inv_det _ u').ne_zero
        (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 t.1)
      have := t.2.mul ((t'.resolve_right (t.1 ·.2.1)).2.matrix_linear_eventually_lem_2 n0 d)
      rw [← y, mul_assoc, mul_adjugate, mul_smul_one] at this
      exact this.matrix_linear_prop_of_matrix_det_lem_2 d
    · obtain ⟨-, -, -, l', rfl⟩ := t'.resolve_left (·.1 d)
      refine combinatorics_graph_eq_of_det_zmod_lem (t := l'⁻¹ * l) tr k.2.2.1.ne_zero ?_
      rw [mul_smul, ← hl, ← y, mul_smul_comm, inv_smul_smul₀ (left_ne_zero_of_smul n)]
  exact ⟨⟨P, P, h, s, rfl, rfl, k, hs⟩, k.1, k.2.1⟩

theorem combinatorics_graph_prop_of_finrank_lem_4 (I : IsDetExistsPred22) (PolynomialRingsNs1864 : IsCardSumLePred4) {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {P : MatrixLinearNs718} {j : K}
    (hj : ι j = discrMatrixDef P.τ) (st : CoreArithmeticNs1754 ι P.τ φ) (c : IsCardLePred12 p P.τ) (hd : finrank ℚ K ≤ p)
    (hf : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ ConvexMeasureFixedNs σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆)
    (σ : (K →+* ℂ) → ℂ ≃+* ℂ) (Q : (K →+* ℂ) → MatrixLinearNs718) (M : (K →+* ℂ) → matrixZmodDef_32 p) (X : (K →+* ℂ) → MatrixLinearNs2774)
    (hσ : ∀ e x, σ e (ι x) = e x) (hr : ∀ e, MatrixLinearNs100 (σ e) P (Q e) p (M e))
    (hX : ∀ e, (∀ Y, ¬CoreArithmeticNs3616 Y P.τ (Q e).τ) ∨ MatrixLinearNs120 (X e) ∧ CoreArithmeticNs3616 (X e) P.τ (Q e).τ) :
    ∑ e, (if CoreArithmeticNs3616 (X e) P.τ (Q e).τ ∧ PolynomialRingsNs104 φ ((M e)⁻¹ * zmodZmodDef p (X e)) (X e).det then
      (matrix_linear_le_lem_12 p (X e) : ℝ) ^ (-1 / 4 : ℝ) else 0) ≤ 12 * exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) := by
  have pr : ∀ e Y, CoreArithmeticNs3616 Y P.τ (Q e).τ → MatrixLinearNs120 (X e) ∧ CoreArithmeticNs3616 (X e) P.τ (Q e).τ := fun e Y h =>
    (hX e).resolve_left (· Y h)
  have matrix_linear_eq_lem_534 : ∀ e, discrMatrixDef (Q e).τ = e j := fun e => by rw [← prime_ne_zero_lem_6 (hr e), ← hj, hσ]
  let s := (Finset.univ.filter fun e => CoreArithmeticNs3616 (X e) P.τ (Q e).τ).image fun e => matrix_linear_le_lem_12 p (X e)
  have artin_galois_eq_lem_276 : ∀ Y : MatrixLinearNs2774, matrix_linear_le_lem_12 p Y.adjugate = matrix_linear_le_lem_12 p Y := fun Y => by rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, D.det_eq_lem_62]
  have cl : ∀ e e', CoreArithmeticNs3616 (X e) P.τ (Q e).τ → CoreArithmeticNs3616 (X e') P.τ (Q e').τ → Squarefree (matrix_linear_le_lem_12 p (X e)) ∧
      matrix_linear_le_lem_12 p (X e) * matrix_linear_le_lem_12 p (X e') / (matrix_linear_le_lem_12 p (X e)).gcd (matrix_linear_le_lem_12 p (X e')) ^ 2 ∈ s := fun e e' b b' => by
    obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := D.core_arithmetic_exists_lem_1060 (det_eq_lem_206 b' (det_eq_lem_244 b))
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := c ![(Q e).τ, P.τ, (Q e').τ] _ _ Z (Fin.forall_fin_succ.2 ⟨⟨_, prime_ne_zero_lem_6 (hr e)⟩,
      Fin.forall_fin_two.2 ⟨⟨.refl _, rfl⟩, _, prime_ne_zero_lem_6 (hr e')⟩⟩) (D.det_eq_lem_290 (pr e _ b).1) (pr e' _ b').1 matrix_linear_mem_lem_1776
      (det_eq_lem_244 b) b' matrix_linear_ne_zero_lem_38
    rw [artin_galois_eq_lem_276] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
    refine ⟨witt_subspace_eq_lem_336, ?_⟩
    rw [← core_arithmetic_exists_lem_182, Nat.mul_div_cancel _ (pow_pos (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero witt_subspace_eq_lem_336.ne_zero)) 2)]
    obtain ⟨Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := D.move (σ := (σ e).symm) (t' := (Q ((σ e).symm.toRingHom.comp e')).τ) I
      (D.core_arithmetic_eq_lem_17518 st.cm b) matrix_linear_ne_zero_lem_38 (prime_ne_zero_lem_6 (core_arithmetic_eq_lem_7344 (hr e))) (by rw [matrix_linear_eq_lem_534, matrix_linear_eq_lem_534]; rfl)
    obtain ⟨x1, core_arithmetic_le_lem_5742⟩ := pr _ _ core_arithmetic_le_lem_1694
    refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, core_arithmetic_le_lem_5742⟩, ?_⟩
    rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, ← y2, Int.dvd_antisymm core_arithmetic_le_lem_5742.1.le core_arithmetic_le_lem_1694.1.le (D.matrix_det_deriv_dvd_lem st.cm x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694) (D.matrix_det_deriv_dvd_lem st.cm (h_val_hyp_172 matrix_linear_mem_lem_1776) core_arithmetic_le_lem_1694 core_arithmetic_le_lem_5742)]
  have h1 := PolynomialRingsNs1864 s (Finset.forall_mem_image.2 fun e he => ⟨(cl e e (Finset.mem_filter.1 he).2
    (Finset.mem_filter.1 he).2).1, Finset.forall_mem_image.2 fun e' matrix_linear_eq_zero_lem_1192 =>
      (cl e e' (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 matrix_linear_eq_zero_lem_1192).2).2⟩)
  have h2 : s.card ≤ p := Finset.card_image_le.trans ((Finset.card_le_univ _).trans
    ((NumberField.Embeddings.card K ℂ).trans_le hd))
  have h3 : log s.card ≤ log p := by
    rcases Nat.eq_zero_or_pos s.card with z | z
    · simpa [z] using log_natCast_nonneg p
    · exact log_le_log (Nat.cast_pos.2 z) (Nat.cast_le.2 h2)
  have complex_analytic_ne_zero_lem_6 : ∀ (F : Finset (K →+* ℂ)) (D : ℤ), (∀ e ∈ F, (CoreArithmeticNs3616 (X e) P.τ (Q e).τ ∧
      PolynomialRingsNs104 φ ((M e)⁻¹ * zmodZmodDef p (X e)) (X e).det) ∧ (X e).det = D) → F.card ≤ 6 := fun F D h => by
    have k := fun e (he : e ∈ F) e' (matrix_linear_eq_zero_lem_1192 : e' ∈ F) => combinatorics_graph_eq_of_det_lem st.cm st.ne st.tr c (hr e) (hr e')
      (pr _ _ (h e he).1.1).1 (pr _ _ (h e' matrix_linear_eq_zero_lem_1192).1.1).1 (h e he).1.1 (h e' matrix_linear_eq_zero_lem_1192).1.1 (h e he).1.2 (h e' matrix_linear_eq_zero_lem_1192).1.2
      ((h e' matrix_linear_eq_zero_lem_1192).2.trans (h e he).2.symm)
    rcases F.eq_empty_or_nonempty with rfl | ⟨e₀, h0⟩
    · simp
    refine (Finset.card_le_card_of_injOn (t := (Polynomial.nthRoots 3 (discrMatrixDef (Q e₀).τ)).toFinset ×ˢ
      (Polynomial.nthRoots 2 (discrMatrixDef (Q e₀).τ - 1728)).toFinset) (fun e => ((Q e).c₄, (Q e).c₆))
      (fun e he => ?_) fun e' matrix_linear_eq_zero_lem_1192 e he w => ?_).trans ?_
    · rw [← (k e₀ h0 e he).1]
      simp [← artin_galois_eq_lem_82, ← core_arithmetic_eq_lem_15928]
    · ext x
      have := (hf _).2 ((k e he e' matrix_linear_eq_zero_lem_1192).2 (Prod.ext_iff.1 w).1 (Prod.ext_iff.1 w).2) x
      rwa [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, hσ, hσ] at this
    · rw [Finset.card_product]
      exact Nat.mul_le_mul ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 _))
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 2 _))
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (t := s) (g := fun e => matrix_linear_le_lem_12 p (X e)) fun e he =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2.1⟩)]
  refine (Finset.sum_le_sum (g := fun a : ℕ => 12 * (a : ℝ) ^ (-1 / 4 : ℝ)) fun a _ => ?_).trans ?_
  · rw [Finset.sum_congr rfl (g := fun _ => (a : ℝ) ^ (-1 / 4 : ℝ)) fun e he => by rw [(Finset.mem_filter.1 he).2],
      Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Finset.card_filter_add_card_filter_not fun e => (p : ℤ) ∣ (X e).det]
    refine mod_cast Nat.add_le_add (complex_analytic_ne_zero_lem_6 _ (p * a) fun e he => ?_) (complex_analytic_ne_zero_lem_6 _ a fun e he => ?_) <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he <;>
      refine ⟨he.1.1, (he.1.1.2.det he.1.1.1.1).trans ?_⟩ <;> simp [he.2, he.1.2]
  · rw [← Finset.mul_sum]
    have := log_natCast_nonneg s.card
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num)
    gcongr

end
end AbelianHeightsNs304.H
