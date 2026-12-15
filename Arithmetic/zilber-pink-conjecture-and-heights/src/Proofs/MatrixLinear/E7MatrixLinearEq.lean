import Proofs.MatrixLinear.E7MatrixLinearExists
import Proofs.ArtinGalois.RPolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex PureShimura.L PureShimura.LT PureShimura.PolynomialRingsNs606 PureShimura.E PureShimura.E.MatrixLinearNs1048 PureShimura.Top.U Module PureShimura.MatrixLinearNs806 PureShimura.PolynomialRingsNs606.R
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open NormedSpace (exp)
variable {S : WittSubspaceNs1120} {D : PolynomialRingsNs280} {k : AlgClosureLoc10} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U V W : MatrixLinearNs1520 D.n} {e : CoreArithmeticNs1920 D.n ℂ}
theorem matrix_linear_eq_lem_6310 (c2 : F.ArtinGaloisNs674) (m0 : MatrixLinearNs14) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) : IsArtinGaloisExistsPred306 := fun D C k y M h p => by
  obtain ⟨k₂, f, q⟩ := R.val_lt_lem_294 card_abs_eq_lem_4 c2 m0 matrix_linear_lt_lem_352 h (Nat.mul_pos three_pos p) (dvd_mul_right 3 M)
  have := h.2.1
  exact ⟨k ⊔ k₂, le_sup_left, E7.val_le_lem_136 h le_sup_left inferInstance, fun u ⟨σ, a, b⟩ => core_arithmetic_dvd_lem_168 ((C.wf _ _ _ _ b).2.2.2.1 _ _
    (Nat.mul_pos three_pos p) (dvd_mul_left M 3)) (core_arithmetic_eq_lem_21510 (dvd_mul_left M 3) (q σ (linear_recurrence_iff_lem_16.2 fun z w => a z (le_sup_right (a := k) w)) u b))⟩
theorem pull {K : Type} [Field K] (f : ℂ →+* K) (N : CoreArithmeticNs2466 D.n K) : ∃ M : CoreArithmeticNs2466 D.n ℂ, ∀ v, v ∈ M ↔ f ∘ v ∈ N :=
  ⟨N.comap (⟨⟨(f ∘ ·), fun _ _ => funext fun _ => map_add f _ _⟩, fun _ _ => funext fun _ => map_mul f _ _⟩ : IsPolynomialRingsEqPred490 D.n ℂ →ₛₗ[f] IsPolynomialRingsEqPred490 D.n K),
    fun _ => .rfl⟩
theorem matrix_linear_eq_lem_2094 (h : ∀ a ∈ V, ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ W) : ∀ a ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D V), ∀ b ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U), matrix_linear_le_of_matrix_lem_2 D.L a b ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D W) :=
  matrix_linear_mem_lem_540 fun a u b v => by
    rw [matrix_eq_lem_1910]
    exact neg_mem (matrix_linear_mem_lem_2688 (fun a u => by rw [matrix_eq_lem_1910]; exact neg_mem (matrix_linear_mem_lem_2688 (fun b v => matrix_linear_le_lem_1296 (h a u b v)) b v)) a u)
theorem matrix_linear_exists_lem_1098 {X : CoreArithmeticNs1920 D.n ℂ} (c : X ∈ coeff_eq_lem_6 D.L ℂ) : ∀ a ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U), X *ᵥ a ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U) := submodule_eq_zero_lem_16 (fun _ w => matrix_linear_exists_lem_486 w) c
theorem exp_le_of_measurable_lem (ty : IsLinearRecurrenceLePred2) (artin_galois_eq_lem_5126 : IsAbsMemPred40) (ex : MatrixLinearNs2246 D U y) (s : WittSubspaceNs628 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U))) (h : MatrixLinearNs1762 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U)) e) {M : CoreArithmeticNs2466 D.n ℂ}
    (n : ∀ a ∈ M, ∀ b ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U), matrix_linear_le_of_matrix_lem_2 D.L a b ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U)) (o : ∀ b, e *ᵥ b ∈ M.map e.mulVecLin)
    (c : ∀ X ∈ coeff_eq_lem_6 D.L ℂ, ∀ a ∈ M, X *ᵥ a ∈ M) (t : ∀ σ : ℂ ≃+* ℂ, ∃ g ∈ Algebra.adjoin ℂ (ad D.L ℂ '' (core_arithmetic_le_lem (D.submoduleDef_14 y) : Set _)),
      Lie.MatrixLinearNs34 D.L g ∧ ∀ a ∈ M, matrix_linear_le_of_matrix_lem_2 D.L (σ ∘ (g *ᵥ (-I • mvpoly_poly_eq_lem_10 y))) a ∈ M) : ∃ x ∈ M, e *ᵥ x = x ∧ x ≠ 0 := by
  obtain ⟨artin_galois_iff_lem_86, ty⟩ := ty D U y ex
  obtain ⟨V, x, 𝔱, v1, v2, v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4, v6⟩ := artin_galois_eq_lem_5126 D _ y (matrix_linear_eq_lem_5026 ex.1.1) artin_galois_iff_lem_86
  obtain ⟨-, ε, σ, _, ν, i, -, h_le_hyp_14670, -, rfl, -, -, -, -, d, -⟩ := ty e V x 𝔱 (submodule_iff_lem_190.2 h) v1 v2 v3 matrix_linear_le_lem_1238 primeSpectrumIdealPrimeDef_4 v6
  replace h_le_hyp_14670 : ε ∈ coeff_eq_lem_6 D.L ℂ := (Submodule.span_le (p := Subalgebra.toSubmodule (coeff_eq_lem_6 D.L ℂ))).2
    (Set.image_subset_iff.2 fun _ w => matrix_linear_mem_lem_1180 (mvpoly_poly_eq_lem_914.2 w)) h_le_hyp_14670
  obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := t σ
  obtain ⟨Y, MatrixLinearNs1718, WittSubspaceNs1126⟩ := (MatrixLinearNs2232.matrix_mem_lem_164 D V y (abelian_heights_eq_lem_404 v1) x).1 v3
  obtain ⟨G, complex_analytic_eq_lem_432, cg, convexMeasureDef_464⟩ : ∃ G, Lie.MatrixLinearNs34 D.L G ∧ (∀ X ∈ ({e, ε} : Set _), ∀ v, G *ᵥ X *ᵥ v = X *ᵥ G *ᵥ v) ∧
      G *ᵥ (σ ∘ (-I • mvpoly_poly_eq_lem_10 x)) = σ ∘ (g *ᵥ (-I • mvpoly_poly_eq_lem_10 y)) := by
    have matrix_linear_eq_lem_2184 := mul_eq_one_comm.1 (core_arithmetic_eq_lem_19690 (ad D.L ℝ Y))
    rw [← matrix_linear_eq_lem_11984] at matrix_linear_eq_lem_2184
    refine ⟨(g * (exp (ad D.L ℝ (-Y))).map ofReal).map σ, matrix_prime_eq_lem_6 σ.toRingHom ((IsSubmoduleAbsExistsPred30 D.L).mul_mem g2 (matrix_prime_eq_lem_6 ofRealHom
      ⟨.of_mul_eq_one _ matrix_linear_eq_lem_2184, core_arithmetic_mem_lem_320 _⟩)), fun X u => matrix_linear_eq_lem_8118 σ fun v => ?_, by
        rw [← matrix_linear_eq_lem_10968, ← mulVec_mulVec, mulVec_smul _ _ (mvpoly_poly_eq_lem_10 x), ← matrix_linear_eq_of_matrix_lem_1158, WittSubspaceNs1126, mulVec_mulVec y, matrix_linear_eq_lem_2184, one_mulVec]⟩
    have q : ∀ a ∈ core_arithmetic_le_lem V, Commute (X.map σ.symm) (ad D.L ℂ a) := fun a w => by
      rcases u with rfl | rfl
      · exact ext_iff_mulVec.2 fun z => (mulVec_mulVec _ _ _).symm.trans (((h.map σ.symm fun τ _ => matrix_linear_mem_lem_1146 τ).matrix_linear_mem_lem_14 s
          (matrix_linear_mem_lem_540 v2 a w) z).trans (mulVec_mulVec _ _ _))
      · exact mvpoly_poly_eq_lem_914.1 (coeff_mem_lem_224 σ.symm.toRingHom h_le_hyp_14670) a
    have r := (Algebra.commute_of_mem_adjoin_of_forall_mem_commute g1 fun _ ⟨a, w, z⟩ => z ▸ q a (linear_recurrence_iff_lem_90 (matrix_linear_le_lem_1848 v1) w)).mul_right
      (norm_exists_lem_106 (matrix_eq_lem_400 (L := D.L) (-Y) ▸ (q _ (matrix_linear_iff_lem_426 (neg_mem MatrixLinearNs1718))).eq))
    rw [show X = (X.map σ.symm).map σ from Matrix.ext fun _ _ => (σ.apply_symm_apply _).symm, ← matrix_linear_eq_lem_10968, ← matrix_linear_eq_lem_10968, ← matrix_linear_eq_lem_10968, ← matrix_linear_eq_lem_10968,
      mulVec_mulVec, ← r.eq, mulVec_mulVec]
  have polynomial_rings_eq_lem_4404 := mulVec_injective_iff_isUnit.2 complex_analytic_eq_lem_432.1
  have ce := cg e (.inl rfl)
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := matrix_linear_eq_lem_5466 matrix_linear_le_lem_1238.1 matrix_linear_le_lem_1238.2.2 σ
  generalize σ ∘ (-I • mvpoly_poly_eq_lem_10 x) = μ at d convexMeasureDef_464 m1 log_sum_prod_exists_lem
  have ii : ∀ v, ε *ᵥ ε *ᵥ v = ε *ᵥ v := fun v => by rw [mulVec_mulVec, i]
  refine (matrix_linear_exists_of_finrank_lem_2 (W := M.comap G.mulVecLin) (fun v => ?_) (h.matrix_linear_mem_lem_14 s fun b u => ?_) (fun v u => ?_) (fun v u => ?_) (fun b => ?_) d).elim
    fun x ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ => ⟨G *ᵥ x, x1, (ce x).symm.trans (congrArg _ core_arithmetic_le_lem_5742), fun z => core_arithmetic_le_lem_5916 (polynomial_rings_eq_lem_4404 (z.trans (mulVec_zero G).symm))⟩
  · simp only [submodule_matrix_mem_lem_6 h_le_hyp_14670, ← mulVec_mulVec, ← matrix_eq_lem_2606 h_le_hyp_14670, ii]
    exact congrArg _ (log_sum_prod_exists_lem v)
  · rw [matrix_linear_le_of_matrix_lem_2, submodule_matrix_mem_lem_6 h_le_hyp_14670, ← mulVec_mulVec]
    exact matrix_linear_exists_lem_1098 h_le_hyp_14670 _ (matrix_linear_mem_lem_540 v2 μ (linear_recurrence_iff_lem_90 v6 m1) b u)
  · rw [Submodule.mem_comap, mulVecLin_apply, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 complex_analytic_eq_lem_432.2, cg ε (.inr rfl), convexMeasureDef_464, submodule_matrix_mem_lem_6 h_le_hyp_14670, ← mulVec_mulVec]
    exact c ε h_le_hyp_14670 _ (coreArithmeticDef_2204 _ u)
  · refine (Submodule.mem_iInf _).2 fun a => (Submodule.mem_iInf _).2 fun w => polynomial_rings_eq_lem_4404 (show G *ᵥ ad D.L ℂ a *ᵥ _ = G *ᵥ 0 from ?_)
    rw [MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 complex_analytic_eq_lem_432.2, matrix_eq_lem_1910, mulVec_sub, ce, matrix_linear_eq_lem_7996, sub_mulVec, mulVec_zero, neg_eq_zero, sub_eq_zero]
    exact h.arithmeticAction s (n _ u) ((ce a).symm.trans (congrArg _ ((linear_recurrence_iff_lem_22 h.id).1 w)))
  · obtain ⟨a, u, r⟩ := o (G *ᵥ b)
    have q : G *ᵥ G⁻¹ *ᵥ a = a := by rw [mulVec_mulVec, (matrix_linear_eq_lem_110 complex_analytic_eq_lem_432).1, one_mulVec]
    exact ⟨G⁻¹ *ᵥ a, Submodule.mem_comap.2 (Set.mem_of_eq_of_mem q u), polynomial_rings_eq_lem_4404 ((ce _).trans (((congrArg _ q).trans r).trans (ce b).symm))⟩
set_option maxHeartbeats 800000 in
theorem matrix_linear_mem_of_prime_lem_34 (val_fld_3346 : F.PolynomialRingsNs1912) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) (matrixLinearDef_580 : IsZetaLseriesExistsPred2) (t1 : IsMatrixLinearEqPred1402) (MatrixLinearSizeNs : IsMatrixLinearLtPred) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (artin_galois_eq_lem_5126 : IsAbsMemPred40) (X : PolynomialRingsNs606.Ext S) (ty : IsLinearRecurrenceLePred2) (matrixLinearDef_900 : IsPolynomialRingsEqPred1598)
    (primeDef_224 : IsPrimeExistsPred16) (IsMvpolyPolyCoeffEventuallyPred : IsPrimeNePred6 S) (integrable_deriv_eq_of_cont_lem : (S.C D).ArtinGaloisNs846 k y) (ex : MatrixLinearNs2246 D U y) (mvpolyPolySumDef_62 : MatrixLinearNs2886 D y U) (l : ℕ) [Fact l.Prime] :
    ∀ x ∈ U, polynomialRingsDef_1212 ℚ_[l] x ∈ sum_eq_lem_6 l (S.C D) k y := by
  obtain ⟨D₁, φ, logHeightFinrankDef_2, polynomial_rings_eq_lem_3886, H⟩ := finrankSubmoduleDef_2 (l := l) on matrixLinearDef_580 matrix_linear_lt_lem_352 primeDef_224 IsMvpolyPolyCoeffEventuallyPred X matrixLinearDef_900 ex mvpolyPolySumDef_62 integrable_deriv_eq_of_cont_lem
  obtain ⟨σ₀⟩ := ArtinGaloisNs2094.schemes_curves_eq_lem_1428 l
  obtain ⟨𝔏, h_step_hyp_52636⟩ := pull σ₀.toRingHom (abs_exists_lem_148 l k y (S.C D))
  obtain ⟨κ, hκ⟩ : ∃ κ : ℚ_[l] →+* ℂ, ∀ a : IsPolynomialRingsEqPred490 D.n ℚ_[l], σ₀.toRingHom ∘ κ ∘ a = abelian_heights_le_lem_112 l ∘ a :=
    ⟨σ₀.symm.toRingHom.comp (abelian_heights_le_lem_112 l), fun a => funext fun _ => σ₀.apply_symm_apply _⟩
  have s := matrix_linear_mem_lem_1614 val_fld_3346 ex.1
  have am := matrix_linear_eq_lem_13516 integrable_deriv_eq_of_cont_lem.1
  have lb : ∀ a ∈ 𝔏, ∀ b ∈ 𝔏, matrix_linear_le_of_matrix_lem_2 D.L a b ∈ 𝔏 := fun a u b v => (h_step_hyp_52636 _).2 (by
    rw [sum_eq_lem_322, matrix_sum_eq_lem_132]; exact E7.matrix_linear_iff_lem_1104.1 (submodule_le_lem_230 MatrixLinearSizeNs ((h_step_hyp_52636 a).1 u)) _ ((h_step_hyp_52636 b).1 v))
  have dl : D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) ≤ D.submoduleDef_14 y := Submodule.span_le.2 fun _ ⟨a, u, b, v, r⟩ => r ▸ am.2.1 a u b v
  have n := matrix_linear_eq_lem_2094 fun a u => submodule_iff_lem_46.1 (matrix_linear_le_lem_1848 (matrix_linear_le_lem_222 ex.1.1) (dl u : a ∈ _))
  obtain ⟨T, -, T1, MatrixLinearNs352⟩ := s.matrix_linear_exists_lem_22
  refine fun x u => linear_recurrence_mem_of_submodule_lem_6 (B := IsAbsIffPred30 l) (Set.mem_of_eq_of_mem ((linear_recurrence_mem_lem_10 (abelian_heights_le_lem_112 l) x).trans (linear_recurrence_mem_lem_10 σ₀.toRingHom x).symm) ((h_step_hyp_52636 _).1 ?_))
  rw [← submodule_prime_mem_lem_2, ← MatrixLinearNs352 _ (R.submodule_le_lem_132 (matrix_linear_le_lem_1296 u))]
  refine sum_mem fun e m => ?_
  have h := (T1 e).1 m
  have h_eq_hyp_7248 : ∀ b, e *ᵥ b ∈ (𝔏 ⊓ core_arithmetic_le_lem (matrixLinearDef_916 D (D.submoduleDef_14 y) (D.submoduleDef_14 y) ⊓ D.cen (D.cen (D.submoduleDef_14 y))) ⊓ matrix_linear_prop_lem_2132 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U))).map e.mulVecLin :=
    combinatorics_graph_eq_lem_462 s h logHeightFinrankDef_2 polynomial_rings_eq_lem_3886 κ (P := fun a₁ => ∃ g ∈ IsAbsExistsPred234 l (S.C D) k y, ∃ a, MatrixLinearNs1324 D.L g a ∧ ad D.L ℚ_[l] a * mvpolyPolyMvpolyDef_106 ℚ_[l] φ = mvpolyPolyMvpolyDef_106 ℚ_[l] φ * ad D₁.L ℚ_[l] a₁)
      (fun V p => H V fun ω w g m a a₁ q r => p ω w a₁ ⟨g, m, a, q, r⟩) fun a₁ ⟨g, m, a, q, r⟩ => by
        have r' := congrArg (·.map κ) r
        simp only [Matrix.map_mul, matrix_sum_eq_lem_132, matrix_eq_lem_874] at r'
        have z : ∀ b ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U), matrix_linear_le_of_matrix_lem_2 D.L (κ ∘ a - mvpolyPolyMvpolyDef_106 ℂ φ *ᵥ (κ ∘ a₁)) b = 0 := artin_galois_iff_lem_156 (V := ⊥) fun b v => submodule_mem_lem_290
          (V := LinearMap.ker (ad D.L ℂ (κ ∘ a - mvpolyPolyMvpolyDef_106 ℂ φ *ᵥ (κ ∘ a₁))).mulVecLin) (by
            rintro _ ⟨ω, w, c, v, rfl⟩
            obtain ⟨c, rfl⟩ := polynomial_rings_eq_lem_3886.ge v
            rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, ← matrix_linear_eq_of_matrix_lem_294, ← matrix_eq_lem_2606 (matrix_linear_mem_lem_1180 (mvpoly_poly_eq_lem_914.2 w)), ← matrix_linear_eq_of_matrix_lem_294,
              mulVec_mulVec (polynomialRingsDef_1212 ℂ c), matrix_linear_eq_lem_7996, Matrix.sub_mul, r', logHeightFinrankDef_2.matrix_det_eq_lem_2 ℂ, sub_self, zero_mulVec, mulVec_zero]) b v
        have f : mvpolyPolyMvpolyDef_106 ℂ φ *ᵥ (κ ∘ a₁) ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U) := linear_recurrence_mem_lem_136 (V := (core_arithmetic_le_lem (coreArithmeticDef_62 D U)).comap (mvpolyPolyMvpolyDef_106 ℂ φ).mulVecLin) (fun v => by
          rw [Submodule.mem_comap, mulVecLin_apply, matrix_linear_eq_of_matrix_lem_294, ← submodule_prime_mem_lem_2]; exact R.submodule_le_lem_132 (matrix_linear_le_lem_1296 (polynomial_rings_eq_lem_3886.le ⟨v, rfl⟩))) _
        refine ⟨κ ∘ a, ⟨⟨(h_step_hyp_52636 _).2 (hκ a ▸ submodule_mem_lem_214 (lie_mem' m q)), matrix_linear_mem_lem_1448 t1 X.abs_exists_lem_148.2.2.2.2.1 integrable_deriv_eq_of_cont_lem.1 m q κ⟩, E7.matrix_linear_iff_lem_1104.2 fun b v => ?_⟩,
          sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (s.polynomial_rings_dvd_of_mvpoly_poly_lem fun b => (h.polynomialRingsDef_692 _ b).trans (s.convex_measure_exists_lem_240 _ (fun c v => by
            rw [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910, show _ *ᵥ c = 0 from z c v, neg_zero]) _ (h.le b))))⟩
        have := z b v
        rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_7996, sub_mulVec, sub_eq_zero] at this
        exact this ▸ s.sub _ f b v
  have o₁ : ∀ b b', e *ᵥ b' = b' → matrix_linear_le_of_matrix_lem_2 D.L (e *ᵥ b) b' ∈ (𝔏 ⊓ core_arithmetic_le_lem (coreArithmeticDef_62 D (D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)))).map e.mulVecLin := fun b b' v => by
    obtain ⟨a, p, q⟩ := h_eq_hyp_7248 b
    obtain ⟨a', p', q'⟩ := h_eq_hyp_7248 b'
    exact ⟨_, ⟨lb a p.1.1 a' p'.1.1, matrix_linear_mem_lem_540 (matrix_linear_mem_lem_1798 (abelian_heights_eq_lem_404 am)) a p.1.2 a' p'.1.2⟩, (h.hom s (E7.matrix_linear_iff_lem_1104.1 p.2) a').trans
      (congrArg₂ _ q (q'.trans v))⟩
  have o : ∀ b, e *ᵥ b ∈ (𝔏 ⊓ core_arithmetic_le_lem (coreArithmeticDef_62 D (D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)))).map e.mulVecLin := by
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := h.ex
    obtain ⟨b, p⟩ := not_forall.1 fun z => core_arithmetic_le_lem_5742 (h.matrix_linear_exists_lem_604 s x1 z)
    obtain ⟨p, q⟩ := Classical.not_imp.1 p
    exact h.min _ (fun a u b _ v => h.arithmeticAction s (s.sub a u) v ▸ o₁ a b v) _ (p ▸ o₁ b x x1) (h.polyIdealPrimeDef b (p ▸ h.le b) x x1) q
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ : ∃ x ∈ 𝔏 ⊓ core_arithmetic_le_lem (coreArithmeticDef_62 D (D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y))), e *ᵥ x = x ∧ x ≠ 0 := exp_le_of_measurable_lem ty artin_galois_eq_lem_5126 ex s h (fun a u => n a u.2) o
    (fun Y c a u => ⟨(h_step_hyp_52636 _).2 (by rw [sum_eq_lem_322]; exact matrix_linear_le_lem_1210 (coeff_mem_lem_224 _ c) _ ((h_step_hyp_52636 a).1 u.1)), matrix_linear_exists_lem_1098 c a u.2⟩) fun σ => by
      obtain ⟨r, Z, b, IsConvexMeasureExistsPred82, q, -, H⟩ := abs_exists_of_submodule_lem_2 X.abs_exists_lem_148.2.2.2.1 integrable_deriv_eq_of_cont_lem (σ.trans σ₀)
      have m := linear_recurrence_mem_lem_72 (P := (Algebra.adjoin ℂ (ad D.L ℂ '' (core_arithmetic_le_lem (D.submoduleDef_14 y) : Set _))).toSubsemiring.toSubmonoid) (fun i => (IsConvexMeasureExistsPred82 i).2)
        fun i _ => by
          have : ad D.L ℂ (Z i) ∈ Algebra.adjoin ℂ (ad D.L ℂ '' (core_arithmetic_le_lem (D.submoduleDef_14 y) : Set _)) := Algebra.subset_adjoin
            ⟨_, Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => matrix_linear_iff_lem_426) (IsConvexMeasureExistsPred82 i).1, rfl⟩
          exact Subalgebra.add_mem _ (add_mem (one_mem _) this) (Subalgebra.smul_mem _ (pow_mem this 2) _)
      refine ⟨_, m, linear_recurrence_mem_lem_72 (P := IsSubmoduleAbsExistsPred30 D.L) (fun i => (IsConvexMeasureExistsPred82 i).2) fun _ a => a, fun a u => ⟨(h_step_hyp_52636 _).2 ?_, matrix_linear_eq_lem_2094 (V := D.submoduleDef_14 y) (W := D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y))
        (fun a u b v => Submodule.subset_span (by exact ⟨a, u, b, dl v, rfl⟩)) _ (linear_recurrence_iff_lem_90 matrix_linear_le_lem_1296 (matrix_linear_mem_lem_1146 σ (polynomial_rings_prop_lem_2038 (Set.forall_mem_image.2 (matrix_linear_mem_lem_540 am.2.1)) m _
          (Submodule.smul_mem _ _ (matrix_linear_iff_lem_426 am.2.2))))) a u.2⟩⟩
      have := matrix_linear_mem_of_submodule_abs_lem_2 MatrixLinearSizeNs H ((h_step_hyp_52636 a).1 u.1) (submodule_mem_lem_22 σ₀.toRingHom (matrix_linear_mem_of_submodule_lem_112.2 (convex_measure_iff_lem_52.1 u.2)))
      rw [q] at this
      rw [sum_eq_lem_322, matrix_sum_eq_lem_132]
      exact this
  refine h.min 𝔏 (fun a u b v w => ?_) z matrix_linear_mem_lem_1776.1 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 _
  obtain ⟨a', p, q⟩ := o a
  rw [h.arithmeticAction s (s.sub a u) w, ← q, mulVecLin_apply, ← h.arithmeticAction s (n a' p.2) w]
  exact lb a' p.1 b v
theorem finrank_le_of_mvpoly_poly_lem_2 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) (matrixLinearDef_580 : IsZetaLseriesExistsPred2) (t1 : IsMatrixLinearEqPred1402) (MatrixLinearSizeNs : IsMatrixLinearLtPred) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (artin_galois_eq_lem_5126 : IsAbsMemPred40) (S : WittSubspaceNs1120) :
    IsCoreArithmeticEqPred2714 S := fun X ty matrixLinearDef_900 primeDef_224 IsMvpolyPolyCoeffEventuallyPred D y k U integrable_deriv_eq_of_cont_lem ex l _ => by
  induction U using WellFoundedLT.induction with | _ U ih =>
  intro x u
  by_cases z : U = ⊥
  · rw [(Submodule.mem_bot ℚ).1 (z.le u)]
    exact Set.mem_of_eq_of_mem (funext fun _ => Rat.cast_zero) (sum_eq_lem_6 l (S.C D) k y).zero_mem
  obtain ⟨V, V', mvpolyPolySumDef_62, t, -, e, lt⟩ := split core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 ex.1 ex.2.1 z
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (e.le u)
  exact Set.mem_of_eq_of_mem (funext fun _ => Rat.cast_add _ _) ((sum_eq_lem_6 l (S.C D) k y).add_mem (matrix_linear_mem_of_prime_lem_34 val_fld_3346 on matrixLinearDef_580 t1 MatrixLinearSizeNs matrix_linear_lt_lem_352 artin_galois_eq_lem_5126 X ty matrixLinearDef_900 primeDef_224 IsMvpolyPolyCoeffEventuallyPred integrable_deriv_eq_of_cont_lem
    (sum_le_of_prime_lem_10 ex mvpolyPolySumDef_62.1.1 (le_sup_left.trans e.ge)) mvpolyPolySumDef_62 l a p) (ih V' lt (sum_le_of_prime_lem_10 ex t lt.le) b q))
end PureShimura.E7
