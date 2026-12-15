import Proofs.MatrixLinear.E7MatrixLinear1552

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.PolynomialRingsNs606 PureShimura.E.MatrixLinearNs1048 PureShimura.Top.U Module Filter Topology PureShimura.MatrixLinearNs806
open PureShimura.E.MatrixLinearNs1720 hiding matrix_sum_eq_lem_132 sum_eq_lem_322
open scoped PureShimura.E.MatrixLinearNs1720
open E (AlgClosureLoc10 CoreArithmeticNs92 ArtinGaloisNs2082 core_arithmetic_eq_lem_218 CoreArithmeticNs1252)
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred)
variable {l : ℕ} [Fact l.Prime] {n m r : ℕ} {L : MatrixMatrixSumStruct n} {S : WittSubspaceNs1120}
abbrev abelian_heights_le_lem_112 (l : ℕ) [Fact l.Prime] : ℚ_[l] →+* IsAbsIffPred30 l := algebraMap ℚ_[l] (IsAbsIffPred30 l)
omit [Fact l.Prime] in
theorem matrix_linear_eq_of_matrix_lem_776 (α : CombinatoricsGraphNs978 m n ℚ) (β : CombinatoricsGraphNs978 n r ℚ) (y : IsPolynomialRingsEqPred490 r ℝ) : coreArithmeticDef_224 (α * β) y = coreArithmeticDef_224 α (coreArithmeticDef_224 β y) :=
  (congrArg (· *ᵥ y) (matrix_eq_lem_2850 α β)).trans (mulVec_mulVec _ _ _).symm
omit [Fact l.Prime] in
theorem prime_eq_lem_10 (γ : matrixLinearDef_768 n) (y : IsPolynomialRingsEqPred490 n ℝ) : coreArithmeticDef_224 (PolynomialRingsNs1684.matrixMatrixDef_106 γ.1) y = arithmeticAction γ y := congrArg (· *ᵥ y) (E.MatrixLinearNs1604.matrix_eventually_lem_2 γ)
omit [Fact l.Prime] in
theorem matrix_prime_eq_lem_6 {K K' : Type} [Field K] [Field K'] (f : K →+* K') {g : CoreArithmeticNs1920 n K} (h : Lie.MatrixLinearNs34 L g) : Lie.MatrixLinearNs34 L (g.map f) :=
  ⟨h.1.map f.mapMatrix, matrix_eq_lem_1494 f h.2⟩
omit [Fact l.Prime] in
theorem matrix_linear_eq_lem_110 {K : Type} [Field K] {g : CoreArithmeticNs1920 n K} (h : Lie.MatrixLinearNs34 L g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ Lie.MatrixLinearNs34 L g⁻¹ :=
  have d := (isUnit_iff_isUnit_det g).1 h.1
  ⟨mul_nonsing_inv g d, nonsing_inv_mul g d, .of_mul_eq_one _ (nonsing_inv_mul g d), MatrixLinearNs2814.core_arithmetic_eq_lem_90 h.2 (mul_nonsing_inv g d)⟩
omit [Fact l.Prime] in
theorem core_arithmetic_le_lem_1148 {D₀ D : PolynomialRingsNs280} {ι N N' X X'} (h : IsMatrixPrimeNormExistsPred4 D₀ D ι N X) (a : N ≤ N') (b : X ≤ X') : IsMatrixPrimeNormExistsPred4 D₀ D ι N' X' :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans a, q.2.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Int.ofNat_le.2 b), h.2.2.2.2.2⟩
variable {D : PolynomialRingsNs280} {U₀ 𝔱 : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {k : AlgClosureLoc10} {p E : ℕ} {v : PolynomialRingsNs1684.ArtinGaloisNs2550 p} {w : ℕ → matrixLinearDef_768 D.n} {W : CoreArithmeticNs1920 D.n ℚ_[l]}
  {ε : CoreArithmeticNs1920 D.n (IsAbsIffPred30 l)}
omit [Fact l.Prime] in
theorem matrix_linear_prop_lem_1046 (MatrixLinearSizeNs : IsMatrixLinearLtPred) (C : D.LinearRecurrenceNs6) {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (z : CoreArithmeticNs1920 D.n ℤ) (q : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z)
    (N : ℕ) (p : 0 < N) : MatrixLinearNs774 N (γ.1 * z) (z * γ.1) :=
  MatrixLinearSizeNs D C _ _ _ (fun _ => γ.1) ((C.one _ (mem_connectedComponentIn D.mem) _ _).2 ⟨γ, h, rfl, fun _ _ => artin_galois_eq_lem_6518⟩) z q N p
theorem matrix_linear_eq_lem_6390 (h : ∀ j, w j ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ MatrixLinearNs774 (l ^ j) (w j).1 (w (j + 1)).1) (t : MatrixLinearSizeNs2 (fun j => (w j).1) W) : matrixDef_514 D.L W := by
  obtain ⟨W', t'⟩ := matrix_linear_eq_lem_10210 (l := l) (x := fun j => (w j)⁻¹.1) fun j => by
    have := matrix_dvd_lem_12 (matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := (w j)⁻¹.1)) (h j).2) (artin_galois_eq_lem_6518 (A := (w (j + 1))⁻¹.1))
    rw [Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one] at this
    exact matrix_eq_lem_450 this
  exact norm_le_lem_928 (t.artinGaloisDef_8 fun j a => (((card_abs_eq_lem_4 D 3).1 _).1 (h j).1).1.1 a ▸ artin_galois_eq_lem_6518)
    (((t'.mul t).eq (.const 1) fun j => (w j).inv_mul ▸ artin_galois_eq_lem_6518).trans matrix_eq_lem_1458) t.IsMvpolyPolyCardExistsPred10 t'.IsMvpolyPolyCardExistsPred10
theorem matrix_linear_eq_lem_10998 (h : ConvexMeasureNs860 S U₀ y k v E x w 𝔱 W) : MatrixLinearSizeNs2 (fun j => (w j).1) W := h.lim.congr fun _ => matrix_norm_le_lem_2 _
theorem matrix_linear_eq_lem_3276 (h : ConvexMeasureNs860 S U₀ y k v E x w 𝔱 W) : matrixDef_514 D.L W := matrix_linear_eq_lem_6390 (fun j => ⟨(h.abs_exists_lem_148 j).1, (h.abs_exists_lem_148 j).2.1⟩) (matrix_linear_eq_lem_10998 h)
theorem prime_eq_lem_76 (MatrixLinearSizeNs : IsMatrixLinearLtPred) (h : ConvexMeasureNs860 S U₀ y k v E x w 𝔱 W) : PolynomialRingsChainNs4 D W :=
  diff_deriv_eq_lem_8 (matrix_linear_eq_lem_10998 h) fun z q j => matrix_linear_prop_lem_1046 MatrixLinearSizeNs (S.C D) (h.abs_exists_lem_148 j).1 z q _ (artinGaloisDef j)
omit [Fact l.Prime] in
theorem matrix_linear_le_lem_2214 (h : CoreArithmeticNs3740.ArtinGaloisNs72 D) : IsPolynomialRingsNeZeroPred D := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.cut.matrix_linear_eq_lem_14106.1
theorem submodule_le_lem_178 {V : Set (IsPolynomialRingsEqPred490 D.n ℚ_[l])} {N : CoreArithmeticNs2466 D.n (IsAbsIffPred30 l)} (h : ∀ a ∈ V, ε *ᵥ (abelian_heights_le_lem_112 l ∘ a) ∈ N) : coreArithmeticDef_26 ε V ≤ N :=
  Submodule.span_le.2 fun _ ⟨a, u, e⟩ => e ▸ h a u
theorem submodule_mem_lem_372 {V : Set (IsPolynomialRingsEqPred490 D.n ℚ_[l])} {a} (h : a ∈ V) : ε *ᵥ (abelian_heights_le_lem_112 l ∘ a) ∈ coreArithmeticDef_26 ε V := Submodule.subset_span ⟨a, h, rfl⟩
theorem submodule_mem_lem_306 (c : ε ∈ coeff_eq_lem_6 D.L (IsAbsIffPred30 l)) (e : D.cen 𝔱 = 𝔱) (h : Lie.MatrixLinearNs34 D.L W) {a} (m : a ∈ coreArithmeticDef_26 ε (W.mulVec '' (matrix_linear_eq_lem_11738 '' (𝔱 : Set _)))) :
    (W.map (abelian_heights_le_lem_112 l))⁻¹ *ᵥ a ∈ Submodule.span (IsAbsIffPred30 l) (polynomialRingsDef_1212 (IsAbsIffPred30 l) '' (𝔱 : Set _)) := by
  rw [← mulVecLin_apply, ← Submodule.mem_comap]
  refine submodule_le_lem_178 ?_ m
  rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩
  rw [Submodule.mem_comap]
  obtain ⟨-, i, a'⟩ := matrix_linear_eq_lem_110 (matrix_prime_eq_lem_6 (abelian_heights_le_lem_112 l) h)
  rw [← e]
  refine submodule_mem_lem_208 fun t' u' => ?_
  rw [← one_mulVec (polynomialRingsDef_1212 _ t'), ← i, ← mulVec_mulVec, mulVecLin_apply, ← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 a'.2, ← matrix_eq_lem_2606 c, sum_eq_lem_322, ← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_prime_eq_lem_6 (abelian_heights_le_lem_112 l) h).2,
    show abelian_heights_le_lem_112 l ∘ matrix_linear_eq_lem_11738 t = _ from linear_recurrence_mem_lem_10 _ t, matrix_eq_lem_2538, matrix_linear_eq_of_matrix_lem_294, matrix_linear_iff_lem_1120.1 (e.ge u) t' u', show polynomialRingsDef_1212 (IsAbsIffPred30 l) 0 = 0 from funext fun _ => Rat.cast_zero,
    mulVec_zero, mulVec_zero, mulVec_zero]

theorem matrix_linear_eq_lem_12122 (S : WittSubspaceNs1120) : IsLinearRecurrenceEqPred160 S := by
  intro complexAnalyticDef_38 polynomial_rings_eq_lem_5622 matrix_linear_eq_lem_13684 loc matrix_linear_eq_lem_11062 polynomial_rings_iff_lem_290 matrix_linear_eq_zero_lem_392 matrixDef_896 D₀ U₀ y k l _ ε IsCoreArithmeticExistsPred526 cr mt mvpolyPolySumDef_62 integrable_deriv_eq_of_cont_lem pr h_eq_hyp_2018 I
  obtain ⟨k', p, v, E, x, w, 𝔱, W, h_step_hyp_13098, a, ⟨a0, a1⟩, st, le, nz, convexMeasureDef_642, l1, artin_galois_le_lem_2234, ht, IsMatrixLinearLePred76⟩ := polynomial_rings_eq_lem_5622 D₀ U₀ y k l ε IsCoreArithmeticExistsPred526 cr mt mvpolyPolySumDef_62 integrable_deriv_eq_of_cont_lem pr
  refine or_iff_not_imp_left.2 fun ne => ?_
  have c := mvpoly_poly_eq_lem_914.2 pr.2.1
  have kw := (matrix_linear_eq_lem_3276 st).1
  obtain ⟨h, h_step_hyp_41076, hl⟩ := matrix_linear_eq_lem_13684 _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2 h_step_hyp_13098 (lt_of_le_of_ne (l1.trans inf_le_left) fun e => ne (artin_galois_eq_of_mvpoly_poly_lem_322 c pr.1 pr.2.2 nz
    (convexMeasureDef_642.trans_eq e) fun x => (l1 (e.ge ⟨x, rfl⟩)).2)) a (convexMeasureDef_642 a0) artin_galois_le_lem_2234 (fun e => nz (le_bot_iff.1 (convexMeasureDef_642.trans_eq e)))
    (separable_prop_of_submodule_lem st.pt.2.2.1 st.pt.2.2.2 (matrix_prime_eq_lem_6 (abelian_heights_le_lem_112 l) kw) (submodule_mem_lem_306 c st.pt.2.2.2 kw a1)) IsMatrixLinearLePred76
  refine ⟨h_step_hyp_13098, a, h, h_step_hyp_41076, convexMeasureDef_642, l1.trans inf_le_right, a0, ht, hl, fun pa => ?_⟩
  obtain ⟨D, ι, ε', t, W', 𝔥, 𝔰, h', Z, core_arithmetic_le_lem_1406, prod_mem_of_submodule_lem_12, gen⟩ := loc D₀ U₀ y k' l p v E x w 𝔱 W st ε h_step_hyp_13098 a h h_step_hyp_41076 pr (le ▸ ⟨a0, a1⟩) (le ▸ nz)
    (le ▸ ne) (le ▸ convexMeasureDef_642) (le ▸ convexMeasureDef_642.trans (l1.trans inf_le_right)) hl pa
  obtain ⟨M, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ : ∃ M, M ∣ 15 ∧ 3 ≤ M ∧ M.Coprime l ∧ 3 ∣ M * l := by
    by_cases e : l = 3
    · exact ⟨5, by decide, by decide, by rw [e]; decide, by rw [e]; decide⟩
    · exact ⟨3, by decide, le_rfl, (Nat.coprime_primes Nat.prime_three Fact.out).2 (Ne.symm e), dvd_mul_right _ _⟩
  obtain ⟨matrix_linear_le_lem_2338, ⟨X₀, complexAnalyticDef_134⟩, pl, -⟩ := core_arithmetic_le_lem_1406.complexAnalyticDef_134
  have sl : Top.IsMvpolyPolyMvpolyExistsPred18 D₀ := let ⟨_, E, p, a, _⟩ := IsCoreArithmeticExistsPred526; ⟨E, p, a⟩
  obtain ⟨c₀, r, z, hw⟩ := complexAnalyticDef_38 D₀ cr D.n
  obtain ⟨⟨w₀, em, -⟩, -⟩ := hw D ι (X₀ + 3) 3 matrix_linear_le_lem_2338 le_rfl (core_arithmetic_le_lem_1148 complexAnalyticDef_134 (by omega) (by omega)) three_pos dvd_rfl (by omega)
  obtain ⟨-, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, -⟩ := core_arithmetic_le_lem_1406.core_arithmetic_eq_lem_6820
  obtain ⟨c₁, hz⟩ := matrixDef_896 D l M ε' matrix_linear_le_lem_2338 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 pl Z w₀ _ _ _ em (matrix_linear_eq_lem_11062 D l M ε' matrix_linear_le_lem_2338 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 pl (.inr ⟨D₀, ι, X₀, sl, complexAnalyticDef_134⟩) prod_mem_of_submodule_lem_12)
    (t1 Z (.inr t2)).1 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352
  obtain ⟨c₂, he⟩ := matrix_linear_eq_zero_lem_392 D₀ D ι sl cr
  obtain ⟨k₂, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, hc⟩ := polynomial_rings_iff_lem_290 D₀ U₀ y k' l p v E x w 𝔱 W st D ι ε' t W' 𝔥 𝔰 h' Z M core_arithmetic_le_lem_1406 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812
  have h_step_hyp_48574 := val_le_lem_136 st.pt.1 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500.2.1
  have primeDef_258 := val_le_lem_136 st.pt.2.1 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500.2.1
  obtain ⟨η, hy⟩ := matrix_linear_exists_lem_484 h_step_hyp_48574
  obtain ⟨η', hx⟩ := matrix_linear_exists_lem_484 primeDef_258
  obtain ⟨X, xl, Γ, N, j, A, B, d, α₀, u₀, s0, lv, val_iff_lem_160, norm_sum_eq_lem_28, matrixLinearDef_184, matrix_linear_eq_lem_8366, matrix_det_ne_zero_of_lin_indep_lem_4, IsNormLePred22⟩ := hc ((c₂ + 1) * c₁ + c₂)
    (max (max η η') (finrank ℚ k₂ + E + p))
  rw [ge_iff_le, max_le_iff, max_le_iff] at xl
  have core_arithmetic_le_lem_5742 : 2 ≤ X := s0.2.2.2.1
  obtain ⟨w', f, wl, polynomial_rings_iff_lem_218, abelianHeightsDef_16, fa⟩ := he X Γ N _ A k₂ _ y p v E d s0 lv val_iff_lem_160 (by
      rintro b (rfl | rfl)
      exacts [matrix_linear_prop_lem_798 (st.abs_exists_lem_148 _).1 primeDef_258 (inf_place_exp_le_lem_6 hx xl.1.2), ⟨h_step_hyp_48574, inf_place_exp_le_lem_6 hy xl.1.1⟩]) linear_recurrence_eq_lem_500 xl.2
    (Nat.Coprime.mul_left (st.matrix_linear_eq_lem_14106.2.2.2.2.coprime_mul_right_right).symm (st.matrix_linear_eq_lem_14106.2.2.2.2.coprime_mul_left_right.symm.pow_left j))
    (st.abs_exists_lem_148 j).2.2 norm_sum_eq_lem_28 matrixLinearDef_184 (lt_of_le_of_lt (by gcongr <;> [linarith; omega]) matrix_linear_eq_lem_8366)
  have := hz _ w' f B (gen M log_sum_prod_exists_lem abelian_heights_eq_lem_2914 α₀ u₀) polynomial_rings_iff_lem_218 abelianHeightsDef_16 fun s α u b norm_sum_eq_lem_28 => by
    obtain ⟨γ, g, β, m, e⟩ := IsNormLePred22 s α u b norm_sum_eq_lem_28
    obtain ⟨_, _, -, -, q⟩ := s0.2.2.2.2.2.2
    rw [← matrix_linear_eq_of_matrix_lem_776, ← Matrix.mul_assoc, e, matrix_linear_eq_of_matrix_lem_776, prime_eq_lem_10, polynomial_rings_iff_lem_218.2 γ g _ ((q β (Finset.mem_insert_of_mem m)).1.2.2.2.1 y h_step_hyp_48574.1), fa β m,
      mul_zero]
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have core_arithmetic_le_lem_1694 : (1 : ℝ) ≤ (N + X + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have y2 : (w' : ℝ) ≤ (N + X + 2) ^ c₂ := wl.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  refine matrix_det_ne_zero_of_lin_indep_lem_4.not_ge ((show (l : ℝ) ^ B ≤ (w' + 2) ^ c₁ by exact_mod_cast this).trans ?_)
  rw [pow_add, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (le_mul_of_one_le_right (by positivity) core_arithmetic_le_lem_1694)
  rw [pow_succ]
  nlinarith
end PureShimura.E7
