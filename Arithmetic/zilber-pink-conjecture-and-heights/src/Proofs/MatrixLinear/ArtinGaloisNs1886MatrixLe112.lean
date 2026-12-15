import Proofs.MatrixLinear.ArtinGaloisNs1886SubmoduleIff208
import Proofs.MatrixLinear.ArtinGaloisNs2422CoreArithmeticLe
import Proofs.CoreArithmetic.LArtinGalois720
import Proofs.MatrixLinear.LMatrixLinearMemPart3

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
open Matrix Module PureShimura.L PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372 (ConvexMeasureNs1122)

variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem matrix_le_lem_112 {α : CoreArithmeticNs1920 D.n ℚ} (h : D.MatrixLinearNs62 D α) (m : ℕ) : D.MatrixLinearNs62 D (α ^ m) := by
  have u : IsUnit α := mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h.1.trans (finrank_fin_fun ℚ).symm)))
  refine ⟨(rank_of_isUnit _ (u.pow m)).trans (Fintype.card_fin _), rfl, ?_⟩
  induction m with
  | zero => exact ⟨fun x => by simp, fun x hx => by
      rw [pow_zero, show (1 : CoreArithmeticNs1920 D.n ℚ).map _ = 1 from matrix_eq_lem_870, one_mulVec]; exact hx⟩
  | succ m ih =>
    rw [pow_succ']
    refine ⟨MatrixLinearNs2814.mul h.2.2.1 ih.1, fun x hx => ?_⟩
    rw [show (α * α ^ m).map _ = _ from matrix_eq_lem_2850 α _, ← mulVec_mulVec]
    exact h.2.2.2 _ (ih.2 x hx)

theorem ideal_abs_le_lem_4 {α : CoreArithmeticNs1920 D.n ℚ} (h : submoduleMatrixMatrixDef_2 α *ᵥ y = y) (m : ℕ) : submoduleMatrixMatrixDef_2 (α ^ m) *ᵥ y = y := by
  induction m with
  | zero => rw [pow_zero, matrix_eq_lem_870, one_mulVec]
  | succ m ih => rw [pow_succ', matrix_eq_lem_2850, ← mulVec_mulVec, ih, h]

theorem abs_eq_lem_600 {T : MatrixLinearNs1490 D} {σ u} {α β : CoreArithmeticNs1920 D.n ℚ} (h : MatrixLinearNs1134 T T σ u u α β) (m : ℕ) : MatrixLinearNs1134 T T σ u u (α ^ m) (β ^ m) := by
  induction m with
  | zero => exact fun M a => ⟨M, a, fun x x' b => by rwa [pow_zero, pow_zero, matrix_eq_lem_870, one_mulVec, one_mulVec]⟩
  | succ m ih =>
    intro M a
    obtain ⟨M', b, c⟩ := h M a
    obtain ⟨M'', d, e⟩ := ih M' b
    refine ⟨M'', d, fun x x' f => ?_⟩
    rw [pow_succ', pow_succ', matrix_eq_lem_2850, matrix_eq_lem_2850, ← mulVec_mulVec, ← mulVec_mulVec]
    exact c _ _ (e x x' f)

open Complex in
theorem matrix_linear_eq_lem_10372 (y : IsPolynomialRingsEqPred490 D.n ℝ) (a : IsPolynomialRingsEqPred490 D.n ℚ) :
    ((ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) * D.pm y).trace = 2⁻¹ * (I * (matrixLinearDef_2 D y (matrix_linear_prop_of_prime_lem_26 a) : ℝ)) := by
  have e1 : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a)) := Matrix.ext fun i j => by
    simp [ad, mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, Matrix.sum_apply]
  have e2 : ((matrixLinearDef_2 D y (matrix_linear_prop_of_prime_lem_26 a) : ℝ) : ℂ) = (ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a)) * D.artinGaloisDef_152 y).trace := by
    rw [artinGaloisDef_152, trace_mul_comm, ← matrix_linear_eq_lem_12614]
    simp [matrixLinearDef_2, mvpoly_poly_eq_lem_10, matrix_linear_mem_lem_2370, mulVec, dotProduct]
  have matrix_linear_eq_lem_9940 : (ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a)) * D.artinGaloisDef_152 y ^ 2).trace = 0 := by
    obtain ⟨K', k⟩ : ∃ K', matrix_linear_mem_lem_2370 D.L ℂ * K' = 1 := ⟨_, mul_nonsing_inv _ (det_ne_zero_lem_14 (R := ℂ) D.mem).isUnit⟩
    have a1 := matrix_linear_eq_lem_290 (L := D.L) (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a))
    have a2 := matrix_linear_eq_lem_290 (L := D.L) (mvpoly_poly_eq_lem_10 y)
    rw [artinGaloisDef_152, sq]
    generalize ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a)) = A, ad D.L ℂ (mvpoly_poly_eq_lem_10 y) = Y, matrix_linear_mem_lem_2370 D.L ℂ = K at *
    have : (A * (Y * Y))ᵀ = -(K * (Y * Y * A) * K') := by
      rw [← mul_one _ᵀ, ← k, transpose_mul, transpose_mul, mul_assoc, ← mul_assoc Aᵀ, a1, mul_assoc, neg_mul, mul_neg,
        mul_assoc K, ← mul_assoc Yᵀ K, a2, neg_mul, neg_neg, mul_assoc K, ← mul_assoc Yᵀ K, a2]
      simp only [neg_mul, mul_assoc]
    refine self_eq_neg.1 ((trace_transpose _).symm.trans ?_)
    rw [this, trace_neg, trace_mul_comm, ← mul_assoc, mul_eq_one_comm.1 k, one_mul, trace_mul_comm]
  rw [e1, e2, pm, mul_smul_comm, mul_sub, mul_smul_comm, trace_smul, trace_sub, trace_smul, matrix_linear_eq_lem_9940, sub_zero]
  rfl

theorem combinatorics_graph_prop_of_card_norm_lem (m0 : MatrixLinearNs14) (abs_exists_lem_148 : PolynomialRingsNs1684) (pc : TensorLiouvilleNs122) (hk : IsMatrixLinearExistsPred430) (el : IsFinrankExistsPred98) (ta : IsHasDerivEventuallyPred4) : MeasurableAbsStruct := by
  intro D C σ y y' u a a' m h l
  obtain ⟨u', w, -⟩ := (m0 D (matrixLinearDef_1564 C) σ y y' u m).1
  obtain ⟨α, Q, a1, a2, -, polynomial_rings_le_lem_1128⟩ := el D y (C.wf _ _ _ _ m).1 a h
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := hk D D _ _ σ α y y' y' u u (pc D D C C) a1 m (a2.symm ▸ m)
  obtain ⟨a'', c1, c2⟩ := (abs_exists_lem_148 D u u' w).2.2.1 a _ (polynomial_rings_le_lem_1128 ▸ (abs_exists_lem_148 D u u' w).2.2.2 α β Q polynomial_rings_eq_lem_4406)
  obtain rfl := (((abs_exists_lem_148 D u u' w).1 _ _ l).2.2.1 _ _ c1).2.2.2 rfl
  have key : ∀ Q : Polynomial ℚ, σ ((Polynomial.aeval α Q).map (Rat.cast : ℚ → ℂ) * D.pm y).trace =
      ((Polynomial.aeval β Q).map (Rat.cast : ℚ → ℂ) * D.pm y').trace := fun Q => by
    have ad : ∀ A B : CoreArithmeticNs1920 D.n ℚ, (A + B).map (Rat.cast : ℚ → ℂ) = A.map Rat.cast + B.map Rat.cast := fun A B =>
      Matrix.ext fun i j => Rat.cast_add _ _
    have matrix_linear_le_lem_2338 : ∀ (c : ℚ) (A : CoreArithmeticNs1920 D.n ℚ), (c • A).map (Rat.cast : ℚ → ℂ) = (c : ℂ) • A.map Rat.cast := fun c A =>
      Matrix.ext fun i j => Rat.cast_mul _ _
    induction Q using Polynomial.induction_on' with
    | add P Q p q => simp only [map_add, ad, add_mul, trace_add, p, q]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, matrix_linear_le_lem_2338, smul_mul_assoc, trace_smul, smul_eq_mul, map_mul,
        map_ratCast]
      rw [ta D C σ _ _ y y' u (matrix_le_lem_112 a1 k) (matrix_le_lem_112 mvpoly_poly_eq_lem_1986 k) (ideal_abs_le_lem_4 a2 k) (ideal_abs_le_lem_4 polynomial_rings_eq_lem_3516.symm k) m (abs_eq_lem_600 polynomial_rings_exists_lem_690 k)]
  have := key Q
  rwa [← polynomial_rings_le_lem_1128, c2, matrix_linear_eq_lem_10372, matrix_linear_eq_lem_10372, map_mul, map_inv₀, map_ofNat, mul_right_inj' (inv_ne_zero two_ne_zero)] at this

theorem witt_subspace_eq_of_prime_lem_142 {u v : ℕ → CoreArithmeticNs1920 D.n ℤ} {U U' : MatrixLinearNs1520 D.n} (c : CombinatoricsGraphNs26 u U U') (h : ∀ N, 0 < N → ∃ γ : matrixLinearDef_768 D.n,
    U'.map (submoduleDef_162 γ).mulVecLin ≤ U' ∧ MatrixLinearNs774 N (v N) (γ.1 * u N)) : CombinatoricsGraphNs26 v U U' := fun N hN a ha => by
  obtain ⟨γ, e1, e2⟩ := h N hN
  obtain ⟨b, hb, matrix_linear_eq_lem_9940⟩ := c N hN a ha
  refine ⟨γ.1 *ᵥ b, e1 ⟨_, hb, (WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974 _ _).symm⟩, fun i => ?_⟩
  rw [show v N *ᵥ a - γ.1 *ᵥ b = (v N - γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) by
    rw [sub_mulVec, mulVec_sub, mulVec_mulVec, sub_add_sub_cancel]]
  refine dvd_add ?_ ?_ <;> rw [mulVec, dotProduct]
  · exact Finset.dvd_sum fun j _ => (e2 i j).mul_right _
  · exact Finset.dvd_sum fun j _ => (matrix_linear_eq_lem_9940 j).mul_left _

theorem finrank_le_lem_172 : IsMatrixLinearEqPred1794 := by
  intro core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 val_fld_5530 abs_subset_lem c2 m0 k c1 matrix_linear_le_lem_368 matrix_linear_eq_lem_12148 S D
  generalize S.C D = C
  have key : ∀ σ y y' u, C.SchemesCurvesNs244 σ y y' u → finrank ℚ (D.submoduleDef_14 y') ≤ finrank ℚ (D.submoduleDef_14 y) ∧ D.sd y' ≤ D.sd y ∧
      (finrank ℚ (D.submoduleDef_14 y) ≤ finrank ℚ (D.submoduleDef_14 y') → CombinatoricsGraphNs26 u (D.submoduleDef_14 y) (D.submoduleDef_14 y')) := fun σ y y' u m => by
    have A := matrix_linear_eq_lem_13516 (C.wf _ _ _ _ m).1
    obtain ⟨U, le, convexMeasureDef_126, e⟩ := (val_fld_3346 D _ y).1 (abelian_heights_eq_lem_404 A)
    obtain ⟨x, hx, cm⟩ := closure_nonempty_iff.1 ⟨y, (abs_subset_lem D).2.2 _ y A⟩
    have x1 : D.submoduleDef_14 x ≤ D.submoduleDef_14 y := sInf_le (((val_fld_5530 D _ y).1 A).1 x hx).2
    rw [← e] at hx
    obtain ⟨U', h_step_hyp_53974, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := matrix_linear_le_lem_368 D (matrixLinearDef_1564 C) σ y y' u U (c1 D C) m convexMeasureDef_126
    obtain ⟨x', hx', v, mv, polynomial_rings_le_lem_1056⟩ := polynomial_rings_le_lem_1128 x hx
    obtain ⟨v', w, h_step_hyp_63414, -⟩ := (m0 D (matrixLinearDef_1564 C) σ x x' v mv).1
    obtain ⟨val_le_lem_230, mvpoly_poly_eq_lem_1986⟩ := matrix_linear_eq_lem_12148 D C σ x x' v mv cm
    have polynomial_rings_eq_lem_4406 := (matrix_linear_eq_lem_12148 D C _ x' x v' h_step_hyp_63414 val_le_lem_230).2
    have polynomial_rings_eq_lem_3516 : CombinatoricsGraphNs26 v U U' := witt_subspace_eq_of_prime_lem_142 a1 fun N hN => (polynomial_rings_le_lem_1056 N hN).imp fun γ h => ⟨(c2 D U' y' γ h.1 h_step_hyp_53974 h.2.1).1.le, h.2.2⟩
    have up : ∀ {U y x}, D.ArtinGaloisNs1668 U y → x ∈ D.submoduleAbsDef U y → y ∈ D.submoduleAbsDef (U ⊔ D.submoduleDef_14 x) x := fun n h =>
      ⟨n.1, matrix_linear_iff_lem_238.2 le_sup_left (sub_mem_comm_iff.1 h.2)⟩
    have e1 : D.submoduleDef_14 y = U ⊔ D.submoduleDef_14 x := le_antisymm (sInf_le (((val_fld_5530 D _ x).1 ((val_fld_5530 D U x).2 ((val_fld_3436 D U y convexMeasureDef_126.1).1 x hx).1).1).1 y
      (up convexMeasureDef_126.1 hx)).2) (sup_le le x1)
    obtain ⟨n', d1⟩ := (val_fld_3436 D U' y' h_step_hyp_53974.1).1 x' hx'
    obtain ⟨V, d2⟩ := (val_fld_5530 D U' x').2 n'
    have V' := ((val_fld_5530 D _ x').1 V).1 y' (up h_step_hyp_53974.1 hx')
    have l' : D.submoduleDef_14 y' ≤ U' ⊔ D.submoduleDef_14 x' := sInf_le V'.2
    have r := (k D v' v (submodule_iff_lem_208 w) _ _ ((k D v' v (submodule_iff_lem_208 w) _ _ ((k D v v' w _ _ polynomial_rings_eq_lem_3516).2.2.2.2 a2.le).1).2.1 _ _ polynomial_rings_eq_lem_4406).2).1
    have polynomial_rings_exists_lem_690 := ((k D v v' w _ _ polynomial_rings_eq_lem_3516).2.1 _ _ mvpoly_poly_eq_lem_1986).2
    rw [← e1] at r polynomial_rings_exists_lem_690
    refine ⟨(Submodule.finrank_mono l').trans r, ?_, fun h => ?_⟩
    · have d3 := ((val_fld_5530 D _ y').1 V').2.1
      have core_arithmetic_le_lem_3474 := ((val_fld_3436 D _ x' (abelian_heights_eq_lem_404 V)).1 y' (up h_step_hyp_53974.1 hx')).2
      have combinatorics_graph_eq_lem_3330 := ((abs_subset_lem D).2.1 x' hx'.1).1 val_le_lem_230
      have matrix_eq_zero_lem_198 : D.finrankDef_12 U y ≤ D.sd y := ((val_fld_3436 D U y convexMeasureDef_126.1).2.1 _ (abelian_heights_eq_lem_404 A) e.le).1
      omega
    · have e2 := Submodule.eq_of_le_of_finrank_le l' (r.trans h)
      rw [← e2] at polynomial_rings_exists_lem_690
      refine witt_subspace_eq_of_prime_lem_142 polynomial_rings_exists_lem_690 fun N hN => ?_
      obtain ⟨γ, g1, g2, coreArithmeticDef_2204⟩ := polynomial_rings_le_lem_1056 N hN
      obtain ⟨z, hz, artin_galois_eq_lem_10278⟩ := g2.ge (WittSubspaceNs26.matrix_linear_mem_lem_1500 V'.1)
      have artin_galois_eq_lem_1364 := (matrix_linear_eq_lem_10740 D D _ _ y' ((card_abs_eq_lem_4 D 3).2 _ (((card_abs_eq_lem_4 D 3).1 _).1 (inv_mem g1)).1) h_step_hyp_53974.1).2.2.2.1
      rw [WittSubspaceNs26.matrix_linear_eq_lem_8040, show arithmeticAction γ⁻¹ y' = z by rw [← artin_galois_eq_lem_10278, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]] at artin_galois_eq_lem_1364
      refine ⟨γ⁻¹, artin_galois_eq_lem_1364.ge.trans (sInf_le ⟨(matrix_linear_eq_lem_13516 V'.1).2.1, ?_⟩), fun i j => ?_⟩
      · exact sub_add_cancel z y' ▸ add_mem (matrix_linear_iff_lem_238.2 (le_sup_left.trans e2.ge) hz.2) (matrix_linear_eq_lem_13516 V'.1).2.2
      · have := artin_galois_prop_lem_720 γ⁻¹.1 coreArithmeticDef_2204 i j
        rw [← mul_assoc, Units.inv_mul, one_mul] at this
        exact dvd_sub_comm.1 this
  intro σ y y' u m
  obtain ⟨u', -, m', -⟩ := (m0 D (matrixLinearDef_1564 C) σ y y' u m).1
  obtain ⟨-, a2, a3⟩ := key σ y y' u m
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := key _ y' y u' m'
  exact ⟨a2.antisymm polynomial_rings_eq_lem_4406, a3 mvpoly_poly_eq_lem_1986, fun U t => matrix_linear_le_lem_368 D (matrixLinearDef_1564 C) σ y y' u U (c1 D C) m t⟩

theorem artin_galois_iff_lem_484 {x : ℂ} : x ∈ MatrixLinearNs2372.F.AlgebraicNumbers ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
theorem matrix_linear_prop_lem_1530 {F E : Type} [Field F] [Field E] [Algebra F E] {x : E} (h : IsAlgebraic (algebraicClosure F E) x) :
    IsAlgebraic F x := h.restrictScalars F
theorem ideal_mem_lem_20 {x : ℂ} (h : IsAlgebraic MatrixLinearNs2372.F.AlgebraicNumbers x) : x ∈ MatrixLinearNs2372.F.AlgebraicNumbers := artin_galois_iff_lem_484.2 (matrix_linear_prop_lem_1530 h)
theorem artin_galois_eq_lem_7014 : Countable MatrixLinearNs2372.F.AlgebraicNumbers := ((Algebraic.countable ℚ ℂ).mono fun _ => artin_galois_iff_lem_484.1).to_subtype

theorem core_arithmetic_eq_lem_15400 : IsMatrixLinearEqPred2018 := by
  intro artinGaloisDef_260 linear_recurrence_eq_lem_320 lv val_fld_5530 complex_analytic_eq_lem_634 abs_subset_lem fd t0 ho re al val_lt_lem_128 S D
  replace val_lt_lem_128 := val_lt_lem_128 S D
  generalize S.C D = C at val_lt_lem_128 ⊢
  obtain ⟨B, hζ⟩ := C.base 3 three_pos dvd_rfl
  replace t0 := t0 D 3 _ _ _ three_pos dvd_rfl B rfl
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have h_card_subset_hyp_2 : ∀ U y, abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y) ⊆ D.X := by
    rintro U y _ ⟨γ, a, x, b, rfl⟩
    exact WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 (((lv D 3).1 γ).1 a).1 b.1
  have galois_mem_lem_4 : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → ∀ p ∈ D.X, ∃ p', MatrixLinearNs2372.F.ArtinGaloisNs4 D.X (C.θ 3) σ p p' ∧ D.sd p' = D.sd p :=
    fun σ h p hp => by
      obtain ⟨p', u, m, c⟩ := (C.ex 3 σ three_pos dvd_rfl h).1 p hp
      exact ⟨p', (C.ex 3 σ three_pos dvd_rfl h).2 p p' u m c, (val_lt_lem_128 σ p p' u m).1⟩
  refine ⟨(t0.1 _).2 ⟨⊤, D.y₀, ⟨x0, fun _ _ _ _ => trivial, matrix_linear_mem_lem_2534⟩, Set.Subset.antisymm
    (fun x h => WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _ ⟨h, matrix_linear_mem_lem_2534⟩) (h_card_subset_hyp_2 _ _)⟩, fun W h => ?_, fun p h => (t0.2 p h).1,
    fun σ h p hp => (galois_mem_lem_4 σ h p hp).imp fun p' e => ⟨e.1, by rw [(t0.2 p' e.1.2.1).2.1, (t0.2 p hp).2.1, e.2]⟩, fun N => ?_⟩
  · obtain ⟨U, y, a, rfl⟩ := (t0.1 W).1 h
    refine ⟨(al D 3 _ _ _ three_pos dvd_rfl B U y (abelian_heights_eq_lem_404 a)).1, (linear_recurrence_eq_lem_320 _ _ D.X (C.θ 3)).2 MatrixLinearNs2372.F.AlgebraicNumbers _ {x ∈ D.submoduleAbsDef U y | D.CombinatoricsGraphNs366 x}
      (fun x h => WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _ h.1) (fun x h => ⟨B.model.ne x h.1.1, fun i j => ideal_mem_lem_20 ((artinGaloisDef_260 _ artin_galois_eq_lem_7014).2.1 _
        (((abs_subset_lem D).1.image fun z => C.θ 3 z j / C.θ 3 z i).mono ?_))⟩) fun f hf z => ?_⟩
    · rintro _ ⟨σ, s, rfl⟩
      obtain ⟨x', c, e⟩ := galois_mem_lem_4 σ (s _ (artin_galois_iff_lem_484.2 hζ)) x h.1.1
      exact ⟨x', ((abs_subset_lem D).2.1 x' c.2.1).2 (e.trans (((abs_subset_lem D).2.1 x h.1.1).1 h.2)),
        (core_arithmetic_eq_lem_20128 c.2.2 j i).trans (map_div₀ σ _ _).symm⟩
    · have c : ContinuousOn f (D.submoduleAbsDef U y) := by
        obtain ⟨_, P, -, -, rfl⟩ := hf
        exact (MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
          ((ho D).2.1 _ (B.artin_galois_prop_lem_1672 i).1).1.mono fun x h => h.1)
      have z' : Set.EqOn f (fun _ => 0) (D.submoduleAbsDef U y) := Set.EqOn.of_subset_closure z c continuousOn_const (fun x h => h.1)
        fun x h => WittSubspaceNs26.closed_eq_lem_28 h.2 ▸ (abs_subset_lem D).2.2 U x (((val_fld_5530 D U y).1 a).1 x h)
      intro p hp
      have hX := h_card_subset_hyp_2 U y hp
      obtain ⟨γ, g, x, b, e⟩ := hp
      exact (ArtinGaloisNs2422.witt_subspace_mem_lem_272 (D := D) ⟨{f}, Set.singleton_subset_iff.2 hf, rfl⟩ ⟨b.1, fun _ e => e ▸ z' b⟩ hX
        ((B.sep x b.1 p hX).2 ⟨γ, g, e⟩)).2 f rfl
  · obtain ⟨c, PP, c0, re⟩ := re D
    refine ((PP.finite_toSet.biUnion fun P _ => fd D P c N c0).image fun U => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U 0)).subset ?_
    rintro _ ⟨-, U, y, a, d, rfl⟩
    obtain ⟨γ, g, P, hP, r⟩ := re y a.1
    have u := (((lv D 3).1 γ).1 g).1
    obtain ⟨n, e, -⟩ := WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 u (abelian_heights_eq_lem_404 a)
    refine ⟨_, Set.mem_biUnion hP ⟨WittSubspaceNs26.matrix_linear_eq_lem_7278 u d, _, r, n⟩, ?_⟩
    rw [WittSubspaceNs26.closed_eq_lem_28 (x := arithmeticAction γ y) (y := 0) (by rw [sub_zero]; exact WittSubspaceNs26.matrix_linear_mem_lem_124 a.2.2)] at e
    simp only [← e]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
      exact ⟨δ * γ, mul_mem h g, x, b, (WittSubspaceNs26.core_arithmetic_eq_lem_24950 _ _ _).symm⟩
    · rintro _ ⟨δ, h, x, b, rfl⟩
      exact ⟨δ * γ⁻¹, mul_mem h (inv_mem g), _, ⟨x, b, rfl⟩, by rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel_right]⟩

end PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
