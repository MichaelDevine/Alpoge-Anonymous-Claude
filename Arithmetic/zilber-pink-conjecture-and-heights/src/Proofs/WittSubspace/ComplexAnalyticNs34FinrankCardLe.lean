import Proofs.ComplexAnalytic.ComplexAnalyticNs34MatrixLinear920
import Proofs.PolynomialRings.MatrixLinearNs790PolynomialRingsEqPart2

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ComplexAnalyticNs34
open Filter Topology Matrix Complex MatrixLinearNs2372 OptimalSubvarieties.MatrixLinearNs1842 NumberField MatrixLinearNs2372.ComplexAnalyticNs108.I
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym mvpolyPolySuppDef_10 complexAnalyticDef_36 ArtinGaloisNs2080 ComplexAnalyticNs60)
open MatrixLinearNs2372.CurveReduction (mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsCardExistsPred94 AbelianHeightsNs314 IsExpAbsExistsPred mvpolyPolyDef_574 mvpolyPolyMvpolyDef_4 mvpolyPolyMvpolyDef_446 PolynomialRingsNs10)
open MatrixLinearNs2372.ComplexAnalyticNs108.R (matrix_eq_lem_2478)
variable {g r M m n : ℕ}

theorem finrank_card_le_of_norm_lem {k κ : Type} [Field k] [NumberField k] [Fintype κ] {x : κ → k} {η : ℝ} (h0 : 0 ≤ η)
    (h : ∀ i, IsIntegral ℤ (x i) ∧ ∀ φ : k →+* ℂ, ‖φ (x i)‖ ≤ Real.exp η) :
    Height.logHeight x ≤ Module.finrank ℚ k * η := by
  obtain rfl | x0 := eq_or_ne x 0
  · rw [Height.logHeight_zero]; positivity
  have : Nonempty κ := ⟨(Function.ne_iff.1 x0).choose⟩
  rw [Height.logHeight_eq_log_mulHeight, Real.log_le_iff_le_exp (Height.mulHeight_pos _),
    NumberField.mulHeight_eq x0, Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  have f := finprod_induction (f := fun v : FinitePlace k => ⨆ i, v (x i)) (fun t : ℝ => 0 ≤ t ∧ t ≤ 1)
    ⟨zero_le_one, le_rfl⟩ (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) fun v =>
    ⟨Real.iSup_nonneg fun i => apply_nonneg v _, ciSup_le fun i => by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one k v.maximalIdeal ⟨_, (h i).1⟩⟩
  have a : ∀ v : InfinitePlace k, 0 ≤ ⨆ i, v (x i) := fun v => Real.iSup_nonneg fun i => apply_nonneg v _
  refine (mul_le_of_le_one_right (Finset.prod_nonneg fun v _ => pow_nonneg (a v) _) f.2).trans
    (Finset.prod_le_prod₀ (fun v _ => pow_nonneg (a v) _) fun v _ => pow_le_pow_left₀ (a v) (ciSup_le fun i => ?_) _)
  rw [← InfinitePlace.norm_embedding_eq]
  exact (h i).2 v.embedding

theorem core_arithmetic_eq_lem_12598 (X : ℕ) : (2 : ℝ) ^ X ≤ Real.exp X := by
  rw [← mul_one (X : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X

theorem norm_le_lem_362 {a b c R : Type} [Fintype b] [SeminormedRing R] {A : Matrix a b R} {B : Matrix b c R} {x y : ℝ}
    (h : AbelianHeightsNs314 x A) (h' : AbelianHeightsNs314 y B) : AbelianHeightsNs314 (Fintype.card b * (x * y)) (A * B) := fun i j =>
  (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (norm_mul_le _ _).trans
    (mul_le_mul (h i l) (h' l j) (norm_nonneg _) ((norm_nonneg _).trans (h i l)))).trans_eq (nsmul_eq_mul _ _))

theorem abs_exists_lem_498 (R : Type) [NormedField R] : AbelianHeightsNs314 1 (J (Fin g) R) := by
  rintro (i | i) (j | j) <;> simp [J, one_apply, apply_ite norm] <;> split_ifs <;> simp

theorem abs_le_lem_504 (val_fld_1812 : IsDetIffPred6) : ∃ K : ℕ, ∀ (T : ArtinGaloisNs1088 (g + r)) (c P : ℝ), IsSubmoduleMatrixAbsLePred c T → 1 ≤ P → AbelianHeightsNs314 P (artinGaloisDef_132 (tau_2 T)) →
    (∀ i j, |(matrixLinearDef_1370 T i j).im| ≤ P) → AbelianHeightsNs314 (K * P) (matrixLinearDef_1292 T) := by
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (artinGaloisDef_1040 g) = q := ⟨_, rfl⟩
  refine ⟨q ^ 3 + q ^ 2 + q + 4, fun T c P h PolynomialRingsNs244 h1 h2 => ?_⟩
  have v : AbelianHeightsNs314 1 (polynomial_rings_eq_lem_2610 T) := h.2.2.1
  have w := norm_le_lem_362 h1 v
  have x : AbelianHeightsNs314 (1 + Fintype.card (artinGaloisDef_1040 g) * (P * 1)) (I • matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) - matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T)) := fun i j =>
    (norm_sub_le _ _).trans (add_le_add (by simpa [matrixMatrixDef_14] using v i j) ((norm_real _).trans_le (w i j)))
  have x' := norm_le_lem_362 (A := _ᵀ) (fun i j => x j i) (abs_exists_lem_498 ℂ)
  have y := norm_le_lem_362 (norm_le_lem_362 (A := _ᵀ) (fun i j => w j i) (abs_exists_lem_498 ℝ)) v
  have y' := norm_le_lem_362 (norm_le_lem_362 (A := _ᵀ) (fun i j => v j i) (abs_exists_lem_498 ℝ)) w
  rw [hq] at x x' y y'
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have := mul_le_mul_of_nonneg_left PolynomialRingsNs244 q0
  have := mul_nonneg (pow_nonneg q0 2) (zero_le_one.trans PolynomialRingsNs244)
  have := mul_nonneg (pow_nonneg q0 3) (zero_le_one.trans PolynomialRingsNs244)
  have o : ∀ (c : ℂ) (a b : Fin r), ‖c‖ = 1 → ‖(c • (1 : MatrixLinearNs1734 r ℂ)) a b‖ ≤ 1 := fun c a b h => by
    rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [h]
  rw [(val_fld_1812 g r T h.1).2.2.1]
  intro i j
  rw [linearRecurrenceDef, core_arithmetic_eq_lem_17920, reindex_apply, submatrix_apply]
  generalize (matrix_linear_eq_lem_9940 g r).symm i = a, (matrix_linear_eq_lem_9940 g r).symm j = b
  push_cast
  obtain a | a | a := a <;> obtain b | b | b := b
  exacts [((norm_real _).trans_le (h1 a b)).trans (by linarith), norm_zero.trans_le (by linarith),
    (x a b).trans (by linarith), ((norm_neg _).trans_le (x' a b)).trans (by linarith),
    (o _ a b (by simp)).trans (by linarith), ((norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le
      (mul_le_mul (show ‖(2 * I : ℂ)‖ ≤ 2 by simp) ((norm_le_abs_re_add_abs_im _).trans (add_le_add (h.2.2.2 a b) (h2 a b)))
        (norm_nonneg _) zero_le_two)) ((norm_mul _ _).trans_le (mul_le_mul (show ‖(2 : ℂ)⁻¹‖ ≤ 2⁻¹ by simp)
      ((norm_real _).trans_le ((norm_sub_le _ _).trans (add_le_add (y a b) (y' a b)))) (norm_nonneg _)
        (by norm_num))))).trans (by linarith), norm_zero.trans_le (by linarith), norm_zero.trans_le (by linarith),
    (o _ a b (by simp)).trans (by linarith)]

theorem witt_subspace_ne_zero_lem_296 {I : MatrixLinearNs1768 g r M m} {c₀ T T'} {s : Fin m → ℂ} (h : ArtinGaloisNs1958 I c₀ T T' s) (j) : cond j T' T ∈ absDef_574 g r ∧
    OptimalSubvarieties.co M (cond j T' T) (none, c₀) ≠ 0 ∧ F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) (cond j T' T) = s ∘ cond j I.u' I.u :=
  j.rec ⟨h.1, h.2.2.1, funext fun c => (h.2.2.2.2.2 c).1.symm⟩
    ⟨h.2.1, h.2.2.2.1, funext fun c => (h.2.2.2.2.2 c).2.symm⟩

theorem artin_galois_eq_lem_3910 (sqrtNormIntegralDef : ArtinGaloisNs94) (artin_galois_eq_lem_10278 : MatrixLinearNs1854.ArtinGaloisNs678) (artin_galois_eq_lem_1364 : MatrixLinearNs1854.CoreArithmeticNs2394) (f2 : MatrixLinearNs790.MatrixLinearNs1124) (c1 : MatrixLinearNs790.SchemesCurvesNs34) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6)
    (val_fld_146 : IsMatrixLinearIffPred48) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {c 𝒯} (tac_step_4 : CoreArithmeticNs3170 g M c 𝒯) (b : DetStruct g r M 𝒯) (lc : IsFinrankExistsPred108 (g + g) M) :
    ∃ C e : ℕ, ∀ (I : MatrixLinearNs1768 g r M m) c₀ T T' (s : Fin m → ℂ) (k : AlgClosureLoc10) [FiniteDimensional ℚ k] (D : ℂ) (η P : ℝ),
      ArtinGaloisNs1958 I c₀ T T' s → D ≠ 0 → 1 ≤ η → (∀ i, s i ∈ k ∧ D * s i ∈ k ∧ IsIntegral ℤ (D * s i) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * s i)‖ ≤ Real.exp η) → C * ((Module.finrank ℚ k + 1) * η + 1) ≤ P →
      (∃ N : ℕ, MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (zmodDef_96 T T')) N ∧ (N : ℝ) ≤ P ^ e) ∧
        ∀ j, ∃ α : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 α ∧ AbelianHeightsNs314 P (matrixLinearDef_1292 (arithmeticAction α.1 (cond j T' T))) := by
  obtain ⟨C1, H1⟩ := artin_galois_eq_lem_1364 g M c 𝒯 tac_step_4.base tac_step_4.red.1
  obtain ⟨h_step_hyp_54312, h1⟩ := exists_nat_ge C1
  obtain ⟨ArtinGaloisNs674, H2⟩ := submodule_mem_lem_284 b tac_step_4.base.card
  obtain ⟨K, IsMatrixLinearExistsPred430⟩ := abs_le_lem_504 (g := g) (r := r) val_fld_1812
  obtain ⟨e, MatrixLinearNs2648⟩ := lc (r + r)
  obtain ⟨π₁, π₂, hπ, -⟩ := (mvpoly_poly_eq_lem_1986 g r).2 g r M
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (tensorLiouvilleDef_74 (g + g) (r + r) M × tensorLiouvilleDef_74 (g + g) (r + r) M) = q := ⟨_, rfl⟩
  refine ⟨K * (h_step_hyp_54312 + ArtinGaloisNs674 + 1) + (2 * q + 2), e, fun I c₀ T T' s k _ D η P h CoreArithmeticNs646 hη hs hP => ?_⟩
  have : NumberField k := ⟨⟩
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have IsNormLePred22 : ∀ j c, OptimalSubvarieties.co M (cond j T' T) c = OptimalSubvarieties.co M (cond j T' T) (none, c₀) / D * (D * s (cond j I.u' I.u c)) :=
    fun j c => by
      rw [← show _ = s (cond j I.u' I.u c) from congrFun (witt_subspace_ne_zero_lem_296 h j).2.2 c, F.linear_recurrence_le_lem, ← mul_assoc,
        div_mul_cancel₀ _ CoreArithmeticNs646, mul_div_cancel₀ _ (witt_subspace_ne_zero_lem_296 h j).2.1]
  have n0 := fun j => div_ne_zero (witt_subspace_ne_zero_lem_296 h j).2.1 CoreArithmeticNs646
  have CoreArithmeticNs3744 := mul_le_mul_of_nonneg_left hη d0.le
  obtain ⟨E, hE⟩ : ∃ E, (Module.finrank ℚ k + 1) * η + 1 = E := ⟨_, rfl⟩
  have PolynomialRingsNs1206 : 1 ≤ E := by linarith
  rw [hE] at hP
  push_cast at hP
  refine ⟨?_, fun j => ?_⟩
  · let a : tensorLiouvilleDef_74 (g + g) (r + r) M → k := fun c =>
      ⟨D * s (I.u (π₁ c)) * (D * s (I.u' (π₂ c))), mul_mem (hs _).2.1 (hs _).2.1⟩
    have ha : ∀ c, IsIntegral ℤ (a c) ∧ ∀ φ : k →+* ℂ, ‖φ (a c)‖ ≤ Real.exp (η + η) := fun c =>
      ⟨(isIntegral_algHom_iff (algebraMap k ℂ).toIntAlgHom Subtype.val_injective).1
        ((hs _).2.2.1.mul (hs _).2.2.1), fun φ => by
        obtain ⟨σ, e⟩ := MatrixLinearNs790.polynomial_rings_eq_lem_2162 c1 k φ.toRatAlgHom
        rw [← show σ (_ * _) = φ (a c) from e (a c), map_mul, norm_mul, Real.exp_add]
        exact mul_le_mul ((hs _).2.2.2 σ) ((hs _).2.2.2 σ) (norm_nonneg _) (Real.exp_nonneg _)⟩
    obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ := MatrixLinearNs2648 (zmodDef_96 T T') k (fun i => a i.1 / a i.2) ⟨((val_fld_146 g r g r).1 _ _).1.2 ⟨h.1, h.2.1⟩,
      h.2.2.2.2.1 ▸ (hs _).1, fun i => by
        have : ∀ c, OptimalSubvarieties.co M (zmodDef_96 T T') c = _ * _ * (a c : ℂ) := fun c => (hπ T h.1 T' h.2.1 c).trans
          ((congrArg₂ _ (IsNormLePred22 false _) (IsNormLePred22 true _)).trans (mul_mul_mul_comm _ _ _ _))
        rw [IsMvpolyPolyCoeffNeZeroPred, this, this, mul_div_mul_left _ _ (mul_ne_zero (n0 false) (n0 true))]
        rfl⟩
    have t0 : 0 ≤ ht fun i : _ × _ => a i.1 / a i.2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) d0.le
    have t1 : (ht fun i : _ × _ => a i.1 / a i.2) ≤ q * (η + η) := (div_le_iff₀ d0).2 ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => (Height.logHeight₁_div_eq_logHeight _ _).trans_le (finrank_card_le_of_norm_lem (by linarith)
        (Fin.forall_fin_two.2 ⟨ha _, ha _⟩))).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, hq]; ring))
    refine ⟨N, n1, polynomial_rings_not_lem_24.trans (pow_le_pow_left₀ (by positivity) ?_ e)⟩
    have := mul_le_mul_of_nonneg_left (show η ≤ E by linarith) q.cast_nonneg
    have : 0 ≤ K * (h_step_hyp_54312 + ArtinGaloisNs674 + 1) * E := by positivity
    linarith
  · obtain ⟨t1, t2, -⟩ := witt_subspace_ne_zero_lem_296 h j
    replace IsNormLePred22 := IsNormLePred22 j
    replace n0 := n0 j
    generalize cond j T' T = T₀, cond j I.u' I.u = u at t1 t2 IsNormLePred22 n0
    have nu : ∀ c, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T₀) c = _ := fun c => (((mvpoly_poly_eq_lem_1986 g r).1 T₀ t1).2.2.2 M (none, c)).2.symm.trans (IsNormLePred22 _)
    obtain ⟨α, a1, a2⟩ := (abelian_heights_eq_lem_2914 g r).2.2.2.2.2.2 c tac_step_4.red.2 T₀ t1
    obtain ⟨-, -, ⟨γ, a3⟩, polynomial_rings_le_lem_1128⟩ := polynomial_rings_mem_lem_434 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 a1 t1
    obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := (artin_galois_eq_lem_10278 g γ (tau_2 T₀)).2 M c 𝒯 k tac_step_4.base tac_step_4.polynomial_rings_prop_lem_952.1 ⟨t1.2, ‹_›, 
      (h.2.2.2.2.1 ▸ (hs I.ζ).1 : MatrixLinearNs1842.hasDerivDef_8 M ∈ k), fun c c' => by
      rw [artin_galois_eq_lem_56, nu, nu, mul_div_mul_left _ _ n0]
      exact div_mem (hs _).2.1 (hs _).2.1⟩
    have mvpoly_poly_eq_lem_1986 := H1 _ k η (a3 ▸ a2.2.1) core_arithmetic_le_lem_4728 (core_arithmetic_le_lem_2850 η ⟨by linarith, _, inv_ne_zero n0, fun c => by
      rw [nu, inv_mul_cancel_left₀ n0]; exact (hs _).2⟩)
    have polynomial_rings_eq_lem_4406 := H2 T₀ t1 (OptimalSubvarieties.co M T₀ · ≠ 0) E PolynomialRingsNs1206 ((b.off _ t1).1.imp fun U h =>
      ⟨h.1, Finset.prod_ne_zero_iff.1 h.2⟩) (b.off _ t1).2 fun c hc c' => by
        rw [IsNormLePred22 c, IsNormLePred22 c', norm_mul, norm_mul _ (D * _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left (((hs _).2.2.2 (RingEquiv.refl ℂ)).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (f2 k _ η (hs _).2.1 (right_ne_zero_of_mul (IsNormLePred22 c ▸ hc)) (by linarith)
            (hs _).2.2.1 (hs _).2.2.2) (Real.exp_nonneg _)))) (norm_nonneg _)
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    rw [hE, ← a3] at mvpoly_poly_eq_lem_1986
    have := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans PolynomialRingsNs1206)
    have : 0 ≤ h_step_hyp_54312 * E := by positivity
    have : 0 ≤ ArtinGaloisNs674 * E := by positivity
    have : 0 ≤ q * E := by positivity
    exact ⟨α, a1, fun x y => (IsMatrixLinearExistsPred430 _ c ((h_step_hyp_54312 + ArtinGaloisNs674 + 1) * E) a2 (by linarith) (fun i j => (mvpoly_poly_eq_lem_1986 i j).trans (by linarith))
      (fun i j => polynomial_rings_le_lem_1128 i j ▸ (polynomial_rings_eq_lem_4406 i j).trans (by linarith)) x y).trans (by linarith)⟩

section
variable {L : Type} [Field L] [CharZero L] {C X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L} {ξ : Fin m → L}
  {ev : mvpolyPolyDef_588 T →+* ℂ} {I : MatrixLinearNs1768 g r M m} {t : MatrixLinearSizeNs2 g r M}

theorem matrix_linear_exists_lem_354 [IsAlgClosed L] (p1 : CurveReduction.PolynomialRingsNs244) (h3 : CurveReduction.MatrixLinearNs1458) (CoreArithmeticNs2062 : ArtinGaloisNs80 S X Z T ξ ev N) (φ : mvpolyPolyDef_588 T →+* ℂ) {W : ℝ}
    (hW : 0 ≤ W) (h : IsExpAbsExistsPred W (mvpolyPolyDef_574 fun i => val φ (T i))) : ∃ (k : AlgClosureLoc10) (D : ℂ), FiniteDimensional ℚ k ∧
      Module.finrank ℚ k ≤ X ^ m ∧ D ≠ 0 ∧ ∀ i, val φ (ξ i) ∈ k ∧ D * val φ (ξ i) ∈ k ∧ IsIntegral ℤ (D * val φ (ξ i)) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * val φ (ξ i))‖ ≤ Real.exp (X + 2 * (X * W)) := by
  obtain ⟨q, a, q0, witt_subspace_eq_lem_336, ha⟩ := h
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by rw [← (ha _).2]; simp [mvpolyPolyDef_574]
  have core_arithmetic_eq_lem_15176 : ∀ i, val φ (N * ξ i) = N * val φ (ξ i) := fun i => by
    rw [CurveReduction.artin_galois_mem_lem_24 φ (natCast_mem _ N) (artin_galois_mem_lem_56 CoreArithmeticNs2062 i), CurveReduction.sum_mem_lem]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * val φ (ξ i))) ∧
      (minpoly ℚ ((q : ℂ) ^ X * (N * val φ (ξ i)))).natDegree ≤ X := fun i => by
    obtain ⟨P, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h3 _ L T CoreArithmeticNs2062.basis _ (CoreArithmeticNs2062.hs i).1
    have polynomial_rings_le_lem_1056 := ComplexAnalyticNs108.R.polynomial_rings_eq_zero_of_mvpoly_poly_lem_216 φ (CoreArithmeticNs2062.hs i).artin_galois_le_lem_2152 (P := P) (by
      rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
    simp only [hT, core_arithmetic_eq_lem_15176] at polynomial_rings_le_lem_1056
    have := CoreArithmeticNs4000.nat_deg_le_of_mvpoly_poly_lem_30 a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (polynomial_rings_le_lem_1128 _ _ (one_le_pow₀ one_le_two) (CoreArithmeticNs2062.hs i) k)).1) _ polynomial_rings_le_lem_1056
    exact ⟨this.1, this.2.trans (a2 ▸ ComplexAnalyticNs108.R.convex_measure_le_lem_1108 CoreArithmeticNs2062 i)⟩
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := CoreArithmeticNs4000.discr_finrank_log_eventually_lem _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast CoreArithmeticNs2062.pos.ne')
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  refine ⟨k, _, linear_recurrence_eq_lem_486, by simpa using linear_recurrence_eq_lem_500, s0, fun i => ⟨?_, ?_⟩⟩
  · have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (linear_recurrence_eq_lem_320 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  rw [mul_assoc]
  refine ⟨linear_recurrence_eq_lem_320 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
  have schemesCurvesDef_666 : ∀ x ∈ mvpolyPolyDef_588 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
    rw [CurveReduction.artin_galois_eq_lem_2930 _ hx, CurveReduction.artin_galois_eq_lem_2930 _ hx]; rfl
  have mvpoly_poly_eq_lem_1986 := (CoreArithmeticNs2062.hs i).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
    rw [schemesCurvesDef_666 _ (CurveReduction.artin_galois_mem_lem_198 T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
    exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
  rw [schemesCurvesDef_666 _ (CoreArithmeticNs2062.hs _).artin_galois_le_lem_2152, core_arithmetic_eq_lem_15176] at mvpoly_poly_eq_lem_1986
  have polynomial_rings_eq_lem_4406 := core_arithmetic_eq_lem_12598 X
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
    Real.exp_add, Real.exp_nat_mul, mul_comm]
  exact mul_le_mul (mvpoly_poly_eq_lem_1986.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)

omit [CharZero L] in
theorem complex_analytic_eq_lem_854 (h : Is I C X ξ t) (a1 : ∀ i, ξ i ∈ mvpolyPolyDef_588 T) (φ : mvpolyPolyDef_588 T →+* ℂ) : Is I C X (fun i => val φ (ξ i)) t := by
  lift ξ to Fin m → mvpolyPolyDef_588 T using a1
  have K : ∀ a b : mvpolyPolyDef_588 T, (a : L) = b → φ a = φ b := fun a b e => congrArg φ (Subtype.ext e)
  simp only [CurveReduction.matrix_linear_eq_lem_10]
  obtain ⟨U, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · obtain ⟨q, h1, h2, h3, h4⟩ := h
    exact ⟨q, by simpa using K (ξ I.χ * ∏ c ∈ U, ξ (I.u c)) 1 (by push_cast; exact h1),
      by simpa using K (ξ I.χ' * ∏ c ∈ U, ξ (I.u' c)) 1 (by push_cast; exact h2), by simpa using K _ (_ - _) h3,
      fun c => by simpa using K (_ - _) (_ * _) (h4 c)⟩
  · obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, h1, h2, h3, h4, q⟩ := h
    exact ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, K _ _ h1, fun c => K _ _ (h2 c), fun c hc => (K _ 0 (h3 c hc)).trans (map_zero φ), fun c hc =>
      ⟨(map_pow φ _ _).symm.trans ((K _ _ (by exact (h4 c hc).1)).trans ((map_mul φ _ _).trans
        (congrArg (· * _) (map_pow φ _ _)))), by simpa using K (ξ _ * ξ _) 1 (h4 c hc).2⟩, q⟩

theorem sum_ne_zero_of_abs_lem (D : PolynomialRingsNs280 I C t S X Z T ξ ev N) (J : MvPolynomial (Fin (n + 1)) ℤ) : ∃ A : ℝ, ∀ p ∈ ComplexAnalyticNs108.I.PolynomialRingsNs1702 T ξ,
    MvPolynomial.eval p.1 (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J)) ≠ 0 → Is I C X p.2 t ∧ p.2 I.z ≠ 0 ∧ ∀ R, 1 ≤ R → ‖p.1‖ ≤ Real.exp R →
      (∀ i, ‖p.2 i‖ ≤ Real.exp (2 * X * R)) ∧
        (Real.exp (-R) ≤ ‖MvPolynomial.eval p.1 (mvpolyPolyMvpolyDef_446 (mvpolyPolyMvpolyDef_4 J))‖ → |Real.log ‖p.2 I.z‖| ≤ A * R) := by
  obtain ⟨Y, hY⟩ := (artin_galois_exists_of_mvpoly_poly_lem_70 J).exists
  obtain ⟨Q, hQ, e⟩ := D.div
  have a1 := artin_galois_mem_lem_56 D.mod
  refine ⟨2 * X + X * (2 * X) + 2 * Y + 1, ?_⟩
  rintro ⟨_, s⟩ ⟨φ, rfl, h2⟩ h
  obtain rfl : s = _ := funext h2
  rw [mvpoly_poly_eq_lem_1306, map_mul, MvPolynomial.aeval_X, e, CurveReduction.artin_galois_mem_lem_24 φ (a1 _) (CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 _ a1 Q), CurveReduction.mvpoly_poly_mem_lem_304 φ a1] at h ⊢
  have z := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  refine ⟨complex_analytic_eq_lem_854 D.ty a1 φ, z, fun R hR hw => ?_⟩
  have k : ∀ {x y : ℝ} (a : ℕ), x ≤ 2 ^ a * Real.exp y ^ a → x ≤ Real.exp (a * R + a * y) := fun a h => h.trans (by
    rw [Real.exp_add, Real.exp_nat_mul _ a, Real.exp_nat_mul _ a]
    gcongr
    linarith [Real.add_one_le_exp R])
  have MatrixLinearNs1918 := zero_le_one.trans hR
  have t1 : ∀ i, ‖val φ (T i)‖ ≤ Real.exp R := fun i => le_trans (by
    simpa [mvpolyPolyDef_574] using norm_le_pi_norm (mvpolyPolyDef_574 fun i => val φ (T i)) (finSuccEquiv n i)) hw
  have t2 : ∀ i, ‖val φ (ξ i)‖ ≤ Real.exp (2 * X * R) := fun i =>
    (k X (norm_le_lem_1214 D.mod φ (Real.one_le_exp MatrixLinearNs1918) t1 i)).trans_eq (by ring_nf)
  refine ⟨t2, fun h' => ?_⟩
  rw [norm_mul, norm_mul] at h'
  replace h' := h'.trans (mul_le_mul (mul_le_mul_of_nonneg_left (k X (hQ _ _ (Real.one_le_exp (by positivity)) t2))
    (norm_nonneg _)) (k Y (hY _ _ (Real.one_le_exp MatrixLinearNs1918) t1)) (norm_nonneg _) (by positivity))
  rw [← Real.exp_log (norm_pos_iff.2 z), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at h'
  have := (Real.log_le_iff_le_exp (norm_pos_iff.2 z)).2 (t2 _)
  have : 0 ≤ X * R := by positivity
  have : 0 ≤ X * (X * R) := by positivity
  have : 0 ≤ Y * R := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

theorem WittSubspaceStruct258 (G : ℕ) : ∃ (R : Type) (_ : Monoid R) (_ : Fintype R) (f : IsMultiplicativeSpectrumPoint G →* R),
    ∀ γ, f γ = 1 → TensorLiouvilleNs68 32 γ.1 1 :=
  ⟨_, _, inferInstance, (CoreArithmeticNs4000.rho 32).toMonoidHom.comp (symplecticGroup (Fin G) ℤ).subtype, fun _ h =>
    CoreArithmeticNs4000.matrix_zmod_iff_lem_18.2 (h.trans (map_one _).symm)⟩

theorem core_arithmetic_exists_of_log_surj_lem (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (c0 : MatrixLinearNs1428.CoreArithmeticNs100) (ci : MatrixLinearNs1428.DerivInjStruct) (c2 : MatrixLinearNs1428.MatrixStruct112) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122)
    (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_146 : IsMatrixLinearIffPred48) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {𝒯} (b : DetStruct g r M 𝒯) {R : Type} [Monoid R] [Fintype R]
    {f : IsMultiplicativeSpectrumPoint (SchemesCurvesNs400 g r) →* R} (hf : ∀ γ, f γ = 1 → TensorLiouvilleNs68 32 γ.1 1) {X a : ℕ} {I : MatrixLinearNs1768 g r M m} {c₀ h}
    {Q : ComplexAnalyticNs60 (Option (Fin n)) (Fin m)} {𝒟} (matrix_linear_ne_zero_lem_334 : Q.h = h ^ (a + 1)) (core_arithmetic_exists_lem_1208 : ∀ k, (Q.P k).natDegree ≤ X) (B : PolynomialRingsNs852 Q 𝒟)
    (hD : ∀ p ∈ 𝒟, MvPolynomial.eval p.1 h ≠ 0 → ∃ T T', ArtinGaloisNs1958 I c₀ T T' p.2) {w s T T'} (h0 : (w, s) ∈ 𝒟)
    (h1 : MvPolynomial.eval w h ≠ 0) (h2 : ArtinGaloisNs1958 I c₀ T T' s) : ∃ (𝒮 : Set (TM g r n m)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint (SchemesCurvesNs400 g r)))
      (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint (g + r)),
      MatrixLinearNs1428.AnalyticMvpolyPolyStruct h 𝒮 Γ ∧ IsConnected 𝒮 ∧ ComplexAnalyticNs108.IsCardExistsPred20 (X ^ m * Fintype.card R : ℕ) 𝒮 Γ ∧
      (∀ γ : Γ, γ.1.1 = matrixLinearDef_806 (ρ false γ).1 (ρ true γ).1 ∧ TensorLiouvilleNs68 4 γ.1.1 1 ∧ ∀ j, AbelianHeightsNs16 M (ρ j γ)) ∧
      (∀ p ∈ 𝒮, (p.1, p.2.2) ∈ 𝒟 ∧ sym p.2.1 = zmodDef_96 (norm_abs_exists_lem_4 false p.2.1) (norm_abs_exists_lem_4 true p.2.1) ∧
        ArtinGaloisNs1958 I c₀ (norm_abs_exists_lem_4 false p.2.1) (norm_abs_exists_lem_4 true p.2.1) p.2.2) ∧
      ∃ p ∈ 𝒮, p.1 = w ∧ norm_abs_exists_lem_4 false p.2.1 = T ∧ norm_abs_exists_lem_4 true p.2.1 = T' ∧ p.2.2 = s := by
  obtain ⟨φ, f1, f2, linear_recurrence_eq_lem_228⟩ := matrixDef_316 sqrtNormIntegralDef core_arithmetic_eq_lem_9840 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_146 fun γ h => ((b.mem γ).1 h).1
  have on : ∀ {T T' s}, ArtinGaloisNs1958 I c₀ T T' s → ∀ j, ArtinGaloisNs2186 {v | sym v ∈ absDef_574 g r} (fun v => OptimalSubvarieties.co M (sym v)) (none, c₀)
      (mvpolyPolySuppDef_10 (cond j T' T)) (s ∘ cond j I.u' I.u) := fun h j => by
    have := witt_subspace_ne_zero_lem_296 h j
    rwa [← matrix_eq_lem_2478 this.1.1] at this
  obtain ⟨c, tr⟩ := SchemesCurvesNs32 (threeSiteGhzOrWittVar sqrtNormIntegralDef core_arithmetic_eq_lem_9840 prop_fld_68 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 mvpoly_poly_eq_lem_1986 b) c0 ci h_step_hyp_16924 B matrix_linear_ne_zero_lem_334 complex_analytic_eq_lem_558 (π := fun v j => mvpolyPolySuppDef_10 (norm_abs_exists_lem_4 j v))
    (continuous_pi fun j => det_exists_of_cont_lem _) (fun v => funext fun j => by rw [complex_analytic_lt_lem_22 core_arithmetic_eq_lem_9840, ((core_arithmetic_eq_lem_9840 _).2.1 _).1]) φ linear_recurrence_eq_lem_228
    (u := fun j => cond j I.u' I.u) fun p hp h j => (hD p hp h).elim fun _ h => h.elim fun _ h => ⟨_, on h j⟩
  have p0 : (w, matrixLinearDef_28 fun j => mvpolyPolySuppDef_10 (cond j T' T), s) ∈ CoreArithmeticNs2740 _ _ _ matrixLinearDef_28 h 𝒟 fun j => cond j I.u' I.u :=
    ⟨h1, h0, _, rfl, on h2⟩
  obtain ⟨Γ, g1, g2, coreArithmeticDef_2204⟩ := core_arithmetic_prop_lem_2 c2 h_step_hyp_16924 c tr f (N := X ^ m) (fun w => (abs_sum_le_of_matrix_det_lem Q core_arithmetic_exists_lem_1208 w).imp fun F h =>
      ⟨by simpa using h.1, fun q hq => h.2 (by rw [matrix_linear_ne_zero_lem_334, map_pow]; exact pow_ne_zero _ hq.1) _ (B.root _ hq.2.1)⟩) p0
  obtain ⟨l, hl⟩ : ∃ l : Γ →* (Bool → artin_galois_eq_lem_4852 g r M), ∀ γ, φ (l γ) = γ.1 :=
    ⟨(MonoidHom.ofInjective f1).symm.toMonoidHom.comp (Subgroup.inclusion (g1.trans inf_le_left)),
      fun γ => MonoidHom.apply_ofInjective_symm f1 ⟨γ.1, (g1 γ.2).1⟩⟩
  have e0 := complex_analytic_lt_lem_22 core_arithmetic_eq_lem_9840 fun j => mvpolyPolySuppDef_10 (cond j T' T)
  refine ⟨_, Γ, fun j => (artin_galois_eq_lem_4852 g r M).subtype.comp ((Pi.evalMonoidHom _ j).comp l), g2,
    isConnected_connectedComponentIn_iff.2 p0, coreArithmeticDef_2204, fun γ => ?_, fun p hp => ?_, _, mem_connectedComponentIn p0, rfl,
    (e0 false).trans (matrix_eq_lem_2478 h2.1.1), (e0 true).trans (matrix_eq_lem_2478 h2.2.1.1), rfl⟩
  · have e : γ.1.1 = matrixLinearDef_806 (l γ false).1.1 (l γ true).1.1 :=
      (congrArg Subtype.val (hl γ)).symm.trans (f2 _)
    have k : TensorLiouvilleNs68 32 γ.1.1 1 := hf _ (g1 γ.2).2
    have k' := complex_analytic_prop_lem_70 ((congrArg (TensorLiouvilleNs68 32 · 1) e).mp k)
    exact ⟨e, CoreArithmeticNs4000.MatrixLinearNs774.polynomial_rings_eq_lem_88 k (by norm_num), Bool.forall_bool.2 ⟨⟨(l γ false).2, k'.1⟩, (l γ true).2, k'.2⟩⟩
  · obtain ⟨a1, a2, v, e, o⟩ := connectedComponentIn_subset _ _ hp
    obtain ⟨_, _, a3⟩ := hD _ a2 a1
    simp only [e, complex_analytic_lt_lem_22 core_arithmetic_eq_lem_9840, complex_analytic_eq_lem_512 core_arithmetic_eq_lem_9840, true_and]
    exact ⟨a2, Set.mem_setOf.1 (o false).1, Set.mem_setOf.1 (o true).1, (o false).2.1, (o true).2.1, a3.2.2.2.2.1, fun c =>
      ⟨(congrFun (o false).2.2 c).symm, (congrFun (o true).2.2 c).symm⟩⟩

theorem witt_subspace_prop_lem_592 (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (c0 : MatrixLinearNs1428.CoreArithmeticNs100) (ci : MatrixLinearNs1428.DerivInjStruct) (c2 : MatrixLinearNs1428.MatrixStruct112) (p1 : CurveReduction.PolynomialRingsNs244)
    (coreArithmeticDef_1672 : CurveReduction.IsMatrixExistsPred210) (h3 : CurveReduction.MatrixLinearNs1458) (dq : ComplexAnalyticNs108.PolynomialRingsStruct336) (re : ComplexAnalyticNs108.MvpolyPolyStruct108) (mvpoly_poly_exists_lem_76 : ComplexAnalyticNs108.IsMvpolyPolyCardExistsPred32) (op : ComplexAnalyticNs108.PolynomialRingsStruct452) (artin_galois_eq_lem_10278 : MatrixLinearNs1854.ArtinGaloisNs678) (artin_galois_eq_lem_1364 : MatrixLinearNs1854.CoreArithmeticNs2394)
    (f2 : MatrixLinearNs790.MatrixLinearNs1124) (c1 : MatrixLinearNs790.SchemesCurvesNs34) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_146 : IsMatrixLinearIffPred48) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (coreArithmeticDef_2492 : ConvexMeasureNs1604)
    (gc : IsComplexAnalyticExistsPred40) (cl : CoreArithmeticNs2082) : IsArtinGaloisExistsPred370 := fun g r M m n ⟨_, lv, lc⟩ => by
  obtain ⟨c', 𝒯, tac_step_4, hT⟩ := lv g (.inl rfl)
  have b := coreArithmeticDef_2492 g r M c' 𝒯 tac_step_4
  obtain ⟨𝔭, -, hp⟩ := (val_fld_5106 g r).2.1
  obtain ⟨C, C', C0, lo⟩ := IsPolynomialRingsLePred (m := m) abelian_heights_eq_lem_2914 mvpoly_poly_eq_lem_1986 b hT
  obtain ⟨ArtinGaloisNs674, absDef_436⟩ := both (m := m) b hT
  obtain ⟨MatrixLinearNs1582, e, ar⟩ := artin_galois_eq_lem_3910 (m := m) sqrtNormIntegralDef artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 f2 c1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 val_fld_146 mvpoly_poly_eq_lem_1986 tac_step_4 b lc
  obtain ⟨e', he⟩ := ComplexAnalyticNs108.R.artin_galois_le_lem_928 m 0 MatrixLinearNs1582
  choose 𝓔 CoreArithmeticNs3744 E2 using coeff_tot_deg_le_of_abs_lem dq (Y := absDef_574 g r) (θ := OptimalSubvarieties.co M) (ζ := MatrixLinearNs1842.hasDerivDef_8 M)
    (O := fun x => (absDef_574 g r).Nonempty ∧ MatrixLinearNs2764 𝒯 x) (fun x ⟨⟨T, h⟩, o⟩ => (hp T h).2.1 ▸
      (cl g r M c' 𝒯 tac_step_4 𝔭 T (hp T h).1).2.2.2 x o) fun σ u p v => (gc g r M tac_step_4.polynomial_rings_prop_lem_952.1 tac_step_4.galois_mem_lem_4 σ (by
        rw [CoreArithmeticNs3844.artin_galois_eq_lem_3402, map_pow]; exact congrArg (· ^ 4) u) p v).imp fun _ w => w.elim fun _ w => w.2
  obtain ⟨matrixDef_284, R⟩ := re m
  obtain ⟨c, Eq⟩ := mvpoly_poly_exists_lem_76 n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((artin_galois_exists_of_mvpoly_poly_lem_70 (MvPolynomial.X (none : Option (tensorLiouvilleDef_74 g r M)) ^ (8 * M ^ 2) - 1)).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => artin_galois_exists_of_mvpoly_poly_lem_70 f))
  obtain ⟨R', _, _, f, hf⟩ := WittSubspaceStruct258 (SchemesCurvesNs400 g r)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n + 2 + (c + 1) + (m + Fintype.card R') + (k + 1) * matrixDef_284 +
    (C' * 2 + 1) + e' * e + e' := ⟨_, rfl⟩
  refine ⟨C, ν, fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D core_arithmetic_eq_lem_4396 IsConvexMeasureExistsPred82 => ?_⟩
  have core_arithmetic_le_lem_5742 := D.two
  have mvpolyPolyDef_182 : ∀ {a}, a ≤ ν → X ^ a ≤ X ^ ν := Nat.pow_le_pow_right (by omega)
  have a1 := artin_galois_mem_lem_56 D.mod
  have h_eq_hyp_3936 := core_arithmetic_eq_lem_4396.2.2.2.2.1
  obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self core_arithmetic_le_lem_5742).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : tensorLiouvilleDef_74 g r M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (core_arithmetic_le_lem_5742.trans xl) xl
    (pow_mul X _ matrixDef_284 ▸ (mvpolyPolyDef_182 (by omega)).trans IsConvexMeasureExistsPred82) _ (artin_galois_prop_of_mvpoly_poly_lem_46 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le core_arithmetic_le_lem_5742 fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      convex_measure_le_lem_1108 D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have wittSubspaceDef_1026 : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.mul_le_mul_left (X ^ c) core_arithmetic_le_lem_5742
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; omega
  have h_le_hyp_9824 := fun Y (h : X ^ (c + 1) ≤ Y) => ((MatrixLinearNs1270.X 0).mul core_arithmetic_exists_lem_182).mono (wittSubspaceDef_1026.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  obtain ⟨A, norm_sum_eq_lem_28⟩ := sum_ne_zero_of_abs_lem D J
  obtain ⟨𝒮, Γ, ρ, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898⟩ := core_arithmetic_exists_of_log_surj_lem sqrtNormIntegralDef core_arithmetic_eq_lem_9840 h_step_hyp_16924 prop_fld_68 c0 ci c2 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_146 mvpoly_poly_eq_lem_1986 b hf matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 (matrix_linear_eq_of_mvpoly_poly_lem coreArithmeticDef_1672 op D.mod
    (fun φ i => polynomial_rings_eq_lem_2634 φ i _ (by simp [CurveReduction.artin_galois_mem_lem_24 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (K := 8 * M ^ 2)
    (by have := tac_step_4.polynomial_rings_prop_lem_952.1; positivity) (sub_eq_zero.1 (by
      simpa using R I.u _ core_arithmetic_le_lem_1694 (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 tac_step_4.polynomial_rings_prop_lem_952.1.ne'
        simp only [map_sub, map_pow, MvPolynomial.rename_X, map_one, MvPolynomial.aeval_X, Option.elim, h_eq_hyp_3936,
          MatrixLinearNs1842.hasDerivDef_8, CoreArithmeticNs3844.matrix_linear_ne_zero_lem_140, sub_eq_zero]
        convert CoreArithmeticNs4000.artin_galois_ne_zero_lem_124 1 using 2
        push_cast
        field_simp)))) (fun p hp h => by
      obtain ⟨n1, polynomial_rings_not_lem_24, -⟩ := norm_sum_eq_lem_28 p hp.2 h
      choose U u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 using fun j => E2 (none, c₀) (p.2 ∘ cond j I.u' I.u) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 _ f hf) (by
          rw [MvPolynomial.aeval_rename, ← CoreArithmeticNs3744 _ _ (witt_subspace_ne_zero_lem_296 core_arithmetic_eq_lem_4396 j).1 (witt_subspace_ne_zero_lem_296 core_arithmetic_eq_lem_4396 j).2.1 f hf, (witt_subspace_ne_zero_lem_296 core_arithmetic_eq_lem_4396 j).2.2, ← h_eq_hyp_3936]
          exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [CurveReduction.mvpoly_poly_mem_lem_304 φ a1, ← funext h2, CurveReduction.artin_galois_eq_zero_lem_6, MvPolynomial.aeval_rename] at this
        rw [← this, ← h_eq_hyp_3936, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨⟨_, core_arithmetic_eq_lem_4396.1⟩, by
          obtain ⟨U, μ, ⟨⟨U₀, v1, v2⟩, v3⟩, -, matrix_linear_le_lem_1238, -⟩ := combinatoricsGraphDef n1 C0 polynomial_rings_not_lem_24 (norm_nonneg p.2) (fun i =>
            (norm_le_pi_norm _ i).trans (by linarith [Real.add_one_le_exp ‖p.2‖])) j
          exact ⟨⟨U₀, (hT _).2 v1, Finset.prod_ne_zero_iff.2 fun c hc => (matrix_linear_le_lem_1238 _ (v2 c hc)).1⟩,
            fun o => (v3 o).imp fun c hc => (matrix_linear_le_lem_1238 _ hc).1⟩⟩
      exact ⟨U false, U true, u1 _, u1 _, core_arithmetic_eq_lem_20322 _, core_arithmetic_eq_lem_20322 _, hp.1.trans h_eq_hyp_3936, fun c =>
        ⟨(congrFun (wittMvpolyPolyDef_84 false) c).symm, (congrFun (wittMvpolyPolyDef_84 true) c).symm⟩⟩)
    ⟨rfl, ev, rfl, fun i => (D.mod.mvpoly_poly_eq_lem_994 i).symm⟩ (fun h => witt_subspace_eq_lem_336 (by
      rw [(mul_eq_zero.1 (D.mod.indep _ (h_le_hyp_9824 Z ((mvpolyPolyDef_182 (by omega)).trans IsConvexMeasureExistsPred82)) ((mvpoly_poly_eq_lem_1306 _ J).symm.trans
        h))).resolve_left (MvPolynomial.X_ne_zero 0)]
      exact dvd_zero _)) core_arithmetic_eq_lem_4396
  clear R core_arithmetic_le_lem_1694 y2 CoreArithmeticNs3744 E2 hk Eq polynomial_rings_eq_lem_2634
  replace norm_sum_eq_lem_28 := fun p hp => norm_sum_eq_lem_28 _ (witt_subspace_le_lem_560 p hp).1.2 (s1.mem p hp).1
  have prod_eq_of_matrix_sum_lem : ∀ j (v : complexAnalyticDef_90 (SchemesCurvesNs400 g r)), cond j (norm_abs_exists_lem_4 true v) (norm_abs_exists_lem_4 false v) = norm_abs_exists_lem_4 j v := fun j v => j.rec rfl rfl
  have derivMvpolyPolyDef_2 := fun p hp j => prod_eq_of_matrix_sum_lem j _ ▸ witt_subspace_ne_zero_lem_296 (witt_subspace_le_lem_560 p hp).2.2 j
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ X := Nat.ofNat_le_cast.2 core_arithmetic_le_lem_5742
  have one : ∀ {R : ℝ}, 1 ≤ R → 1 ≤ 2 * X * R := fun h => one_le_mul_of_one_le_of_one_le (by linarith) h
  refine ⟨J, 𝒮, Γ, ρ, ⟨witt_subspace_eq_lem_336, ⟨size p1 (artin_galois_prop_of_mvpoly_poly_lem_46 (h_le_hyp_9824 _ le_rfl) _) (le_trans ?_ (mvpolyPolyDef_182 (a := n + 2 + (c + 1)) (by omega))),
    s1, s2, fun p hp => ⟨(witt_subspace_le_lem_560 p hp).2.1 ▸ ((val_fld_146 g r g r).1 _ _).1.2 ⟨(derivMvpolyPolyDef_2 p hp _).1, (derivMvpolyPolyDef_2 p hp _).1⟩, (witt_subspace_le_lem_560 p hp).2.1⟩,
    fun γ => ⟨(witt_subspace_eq_lem_3180 γ).1, (witt_subspace_eq_lem_3180 γ).2.1, fun j => ((b.mem _).1 ((witt_subspace_eq_lem_3180 γ).2.2 j).1).1⟩, fun w => (witt_subspace_eq_lem_2272 w).imp fun F h =>
      ⟨h.1.trans (Nat.cast_le.2 ((Nat.mul_le_mul_left _ (Nat.lt_pow_self core_arithmetic_le_lem_5742).le).trans
        ((pow_add _ _ _).ge.trans (mvpolyPolyDef_182 (by omega))))), h.2⟩, fun p hp R hR hw j => lo I X t _ _ _ j _ _ (derivMvpolyPolyDef_2 p hp j).1
      (norm_sum_eq_lem_28 p hp).1 (norm_sum_eq_lem_28 p hp).2.1 (one hR) ((norm_sum_eq_lem_28 p hp).2.2 R hR hw).1 (derivMvpolyPolyDef_2 p hp j).2.1 (derivMvpolyPolyDef_2 p hp j).2.2 ?_,
    ⟨ArtinGaloisNs674 * (2 * X + X * A), fun p hp R hR hw hh j i i' => (absDef_436 I C X t _ _ _ j _ _ (derivMvpolyPolyDef_2 p hp j).1 (norm_sum_eq_lem_28 p hp).1 C0
      (norm_sum_eq_lem_28 p hp).2.1 (one hR) ((norm_sum_eq_lem_28 p hp).2.2 R hR hw).1 (derivMvpolyPolyDef_2 p hp j).2.1 (derivMvpolyPolyDef_2 p hp j).2.2
      (((norm_sum_eq_lem_28 p hp).2.2 R hR hw).2 hh) i i').trans_eq (by ring)⟩, fun W hW p hp h => ?_⟩,
    fun j γ => (witt_subspace_eq_lem_3180 γ).2.2 j, fun p hp => ⟨(witt_subspace_le_lem_560 p hp).2.2, (witt_subspace_le_lem_560 p hp).1.2⟩, core_arithmetic_eq_lem_8902⟩, core_arithmetic_eq_lem_5898⟩
  · rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self core_arithmetic_le_lem_5742).le
  · rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hR)
    exact_mod_cast (Nat.mul_le_mul_right X (Nat.lt_pow_self core_arithmetic_le_lem_5742).le).trans ((pow_succ _ _).ge.trans
      (mvpolyPolyDef_182 (a := C' * 2 + 1) (by omega)))
  · obtain ⟨⟨-, φ, e1, e2⟩, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := witt_subspace_le_lem_560 p hp
    obtain ⟨k, d, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := matrix_linear_exists_lem_354 p1 h3 D.mod φ hW (e1 ▸ h)
    have polynomial_rings_exists_lem_116 := (pow_one X).ge.trans (mvpolyPolyDef_182 (by omega))
    have CoreArithmeticNs1616 : (1 : ℝ) ≤ (X ^ ν : ℕ) + W := le_add_of_le_of_nonneg (Nat.one_le_cast.2 (by omega)) hW
    obtain ⟨⟨N', r1, r2⟩, matrix_linear_le_lem_238⟩ := ar I c₀ _ _ _ k d _ _ matrix_linear_eq_lem_662 linear_recurrence_eq_lem_320 (le_add_of_le_of_nonneg (by linarith) (by positivity))
      (fun i => (e2 i : p.2.2 i = _).symm ▸ linear_recurrence_eq_lem_844 i) (he X _ _ W core_arithmetic_le_lem_5742 polynomial_rings_exists_lem_116 hW linear_recurrence_eq_lem_500).2
    simp only [prod_eq_of_matrix_sum_lem] at matrix_linear_le_lem_238
    refine ⟨⟨N', matrix_linear_eq_lem_9940 ▸ r1, r2.trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ CoreArithmeticNs1616 (by omega)))⟩, fun j =>
      (matrix_linear_le_lem_238 j).imp fun α h => ⟨h.1, fun x y => (h.2 x y).trans ((pow_le_pow_right₀ CoreArithmeticNs1616 (by omega)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))⟩⟩

end OptimalSubvarieties.ComplexAnalyticNs34
