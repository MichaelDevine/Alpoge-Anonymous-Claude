import Proofs.AbelianHeights.ArtinGaloisNs678AbelianHeights730
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 ArtinGaloisClosureNs tensor_liouville_le_lem_2 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 mvpoly_poly_le_lem_312 witt_subspace_mem_lem_138)
variable {g r M m n : ℕ}
open NumberField
open MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548 (PolynomialRingsNs1260)

theorem sum_exists_lem_256 (wt : CoreArithmeticNs3752) {k : AlgClosureLoc10} [NumberField k] {ι : Type} [Fintype ι] (P : ι → ValuationSubring ℂ → Prop) (t : ι → ℝ)
    (h : ∀ i, ConvexMeasureNs1494 k (P i) (t i)) : ConvexMeasureNs1494 k (fun O => ∃ i, P i O) (∑ i, t i) :=
  (wt k).1 ι _ P t _ (fun i _ => h i) fun _ _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩
theorem artin_galois_prop_of_prime_val_lem_2 (wt : CoreArithmeticNs3752) {k : AlgClosureLoc10} [NumberField k] {P Q R : ValuationSubring ℂ → Prop} {t t' : ℝ} (h : ConvexMeasureNs1494 k P t)
    (h' : ConvexMeasureNs1494 k Q t') (e : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → R O → P O ∨ Q O) : ConvexMeasureNs1494 k R (t + t') := by
  have := (wt k).1 Bool Finset.univ (fun b => cond b P Q) (fun b => cond b t t') R (by rintro (_ | _) -; exacts [h', h])
    fun O a b => (e O a b).elim (fun x => ⟨true, Finset.mem_univ _, x⟩) fun x => ⟨false, Finset.mem_univ _, x⟩
  rwa [Fintype.sum_bool] at this
def ArtinGaloisNs2232 {k : AlgClosureLoc10} (u : tensorLiouvilleDef_74 g r M → k) (matrixDef_726 : complexAnalyticDef_96 r → ℕ) (C N₀ : ℕ) (c₁ : MatrixLinearNs1568 g M) (a : tensorLiouvilleDef_74 g r M → ℕ) (O : ValuationSubring ℂ) :
    Prop := O.valuation (M : ℂ) = 1 ∧ u (none, c₁) ≠ 0 ∧ 0 < a (none, c₁) ∧
  (∃ b : ArtinGaloisFramesNs g, ∀ c, MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs950 b c → u (none, c) = 0 ∨ 0 < a (none, c)) ∧
  (∀ c, u c ≠ 0 → C * |(a c : ℚ) - N₀ * a (none, c₁) * matrixDef_726 c.1| ≤ N₀) ∧ ∃ π : k, π ≠ 0 ∧ O.valuation (π : ℂ) < 1 ∧
    (∀ x : k, O.valuation (x : ℂ) < 1 → O.valuation (x : ℂ) ≤ O.valuation (π : ℂ)) ∧
    ∀ c, u c ≠ 0 → O.valuation ((u c * u (none, c₁) ^ (N₀ * matrixDef_726 c.1) : k) : ℂ) = O.valuation (π : ℂ) ^ a c
theorem artin_galois_prop_of_prime_val_lem (M0 : 0 < M) {T : ArtinGaloisNs1088 (g + r)} {k : AlgClosureLoc10} [NumberField k] {y : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M → k} (hy : PolynomialRingsNs1702 M T k y)
    {U : Finset (MatrixLinearNs1568 g M)} (hU : IsCardExistsPred94 U) (off : ∀ c ∈ U, OptimalSubvarieties.co M T (none, c) ≠ 0) {matrixDef_726 : complexAnalyticDef_96 r → ℕ} (n0 : matrixDef_726 none = 0)
    (n1 : ∀ o, matrixDef_726 o ≤ r ∧ (o ≠ none → 0 < matrixDef_726 o)) (C : ℕ) {A : ℕ} (PolynomialRingsNs498 : 0 < A) {O : ValuationSubring ℂ} {p : ℕ}
    (pp : p.Prime) (vp : O.valuation (p : ℂ) < 1) (h_eq_hyp_8952 : O.valuation (M : ℂ) = 1) (schemes_curves_prop_lem_1272 : ¬ IsValExistsPred86 M T O)
    (matrix_linear_le_lem_2338 : ∀ i, y i ≠ 0 → ∀ π : k, O.valuation (π : ℂ) < 1 → O.valuation (π : ℂ) ^ A < O.valuation (y i : ℂ)) :
    ∃ (c₀ c₁ : MatrixLinearNs1568 g M) (a : tensorLiouvilleDef_74 g r M → Fin (A + (C + 1) * A * A * r)),
      ArtinGaloisNs2232 (fun c => y (c, none, c₀)) matrixDef_726 C ((C + 1) * A) c₁ (fun c => a c) O := by
  haveI : Nonempty (MatrixLinearNs1568 g M) := ⟨fun _ => ⟨0, M0⟩⟩
  obtain ⟨c₀, IsMatrixLinearLePred76⟩ := Finite.exists_max fun c => O.valuation (OptimalSubvarieties.co M T (none, c))
  obtain ⟨b₀, hb₀⟩ := not_forall.1 schemes_curves_prop_lem_1272
  obtain ⟨c₁, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := hU.2 b₀
  have d0 : 0 < O.valuation (OptimalSubvarieties.co M T (none, c₀)) := (zero_lt_iff.2 ((map_ne_zero _).2 (off c₁ witt_subspace_eq_lem_336))).trans_le (IsMatrixLinearLePred76 c₁)
  have v : ∀ x, O.valuation (y (x, none, c₀) : ℂ) = O.valuation (OptimalSubvarieties.co M T x) / O.valuation (OptimalSubvarieties.co M T (none, c₀)) :=
    fun x => by rw [hy.2.2, IsMvpolyPolyCoeffNeZeroPred, map_div₀]
  have core_arithmetic_iff_lem_206 : ∀ x, y ((none, c₀), x) = (y (x, none, c₀))⁻¹ := fun x => Subtype.ext (by
    rw [IntermediateField.coe_inv, hy.2.2, hy.2.2, IsMvpolyPolyCoeffNeZeroPred, IsMvpolyPolyCoeffNeZeroPred, inv_div])
  have z0 : y ((none, c₁), none, c₀) ≠ 0 := fun e => by
    have := v (none, c₁)
    rw [e, ZeroMemClass.coe_zero, map_zero] at this
    exact div_ne_zero ((map_ne_zero _).2 (off c₁ witt_subspace_eq_lem_336)) d0.ne' this.symm
  obtain ⟨π, h_eq_hyp_8246, h_step_hyp_35446, h_step_hyp_23696, ord⟩ := val_eq_of_prime_lem_32 (k := k) pp vp
  have matrixLinearDef_936 : 0 < O.valuation (π : ℂ) := zero_lt_iff.2 ((map_ne_zero _).2 fun e => h_eq_hyp_8246 (Subtype.ext e))
  have : ∀ x : tensorLiouvilleDef_74 g r M, ∃ b : ℤ, -(A : ℤ) < b ∧ b < A ∧ (x.1 = none → 0 ≤ b) ∧ (y (x, none, c₀) ≠ 0 →
      O.valuation (y (x, none, c₀) : ℂ) = O.valuation (π : ℂ) ^ b ∧ (x.1 = none → MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs950 b₀ x.2 → 0 < b)) := fun x => by
    by_cases x0 : y (x, none, c₀) = 0
    · exact ⟨0, by omega, by omega, fun _ => le_rfl, fun h => (h x0).elim⟩
    obtain ⟨b, e⟩ := ord _ x0
    have a1 := matrix_linear_le_lem_2338 _ x0 π h_step_hyp_35446
    have a2 := matrix_linear_le_lem_2338 ((none, c₀), x) (by rw [core_arithmetic_iff_lem_206]; exact inv_ne_zero x0) π h_step_hyp_35446
    rw [core_arithmetic_iff_lem_206, IntermediateField.coe_inv, map_inv₀, e, ← _root_.zpow_neg, ← _root_.zpow_natCast,
      zpow_lt_zpow_iff_right_of_lt_one₀ matrixLinearDef_936 h_step_hyp_35446] at a2
    rw [e, ← _root_.zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ matrixLinearDef_936 h_step_hyp_35446] at a1
    obtain ⟨o, c⟩ := x
    refine ⟨b, by omega, a1, ?_, fun _ => ⟨e, ?_⟩⟩
    · rintro rfl
      rw [← zpow_le_one_iff_right_of_lt_one₀ matrixLinearDef_936 h_step_hyp_35446, ← e, v]
      exact div_le_one_of_le₀ (IsMatrixLinearLePred76 c) zero_le
    · rintro rfl cl
      rw [← zpow_lt_one_iff_right_of_lt_one₀ matrixLinearDef_936 h_step_hyp_35446, ← e, v, div_lt_one₀ d0]
      exact not_le.1 fun h => hb₀ ⟨c, cl, fun c' => (IsMatrixLinearLePred76 c').trans h⟩
  choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 using this
  obtain ⟨β, hβ⟩ := Int.eq_ofNat_of_zero_le (polynomial_rings_eq_lem_3516 (none, c₁) rfl)
  have h_ne_zero_hyp_1158 : 0 < β := by have := (polynomial_rings_exists_lem_690 _ z0).2 rfl core_arithmetic_exists_lem_182; omega
  have h_ne_hyp_348 : β ≤ A := by have := polynomial_rings_eq_lem_4406 (none, c₁); omega
  have : ∀ x : tensorLiouvilleDef_74 g r M, ∃ a : Fin (A + (C + 1) * A * A * r), ((a : ℕ) : ℤ) = b x + ((C + 1) * A * β * matrixDef_726 x.1 : ℕ) := fun x => by
    have linear_recurrence_eq_lem_486 : (C + 1) * A * β * matrixDef_726 x.1 ≤ (C + 1) * A * A * r := Nat.mul_le_mul (Nat.mul_le_mul_left _ h_ne_hyp_348) (n1 _).1
    have linear_recurrence_eq_lem_500 : 0 ≤ b x ∨ A ≤ (C + 1) * A * β * matrixDef_726 x.1 := by
      by_cases h : x.1 = none
      · exact .inl (polynomial_rings_eq_lem_3516 x h)
      · exact .inr (((Nat.le_mul_of_pos_left A C.succ_pos).trans (Nat.le_mul_of_pos_right _ h_ne_zero_hyp_1158)).trans
          (Nat.le_mul_of_pos_right _ ((n1 _).2 h)))
    have := mvpoly_poly_eq_lem_1986 x
    have := polynomial_rings_eq_lem_4406 x
    generalize (C + 1) * A * β * matrixDef_726 x.1 = s at *
    exact ⟨⟨(b x + s).toNat, by omega⟩, by simp only; omega⟩
  choose a ha using this
  have matrix_linear_eq_lem_6810 : ∀ c, ((a (none, c) : ℕ) : ℤ) = b (none, c) := fun c => by rw [ha, n0]; simp
  have a1 : (a (none, c₁) : ℕ) = β := by have := matrix_linear_eq_lem_6810 c₁; omega
  refine ⟨c₀, c₁, a, h_eq_hyp_8952, z0, h_ne_zero_hyp_1158.trans_eq a1.symm, ⟨b₀, fun c cl => or_iff_not_imp_left.2 fun h => ?_⟩, fun x _ => ?_, π, h_eq_hyp_8246, h_step_hyp_35446, h_step_hyp_23696,
    fun x h => ?_⟩
  · have := (polynomial_rings_exists_lem_690 _ h).2 rfl cl
    have := matrix_linear_eq_lem_6810 c
    simp only; omega
  · have e : ((a x : ℕ) : ℚ) = b x + ((C + 1) * A : ℕ) * β * matrixDef_726 x.1 := by exact_mod_cast ha x
    have f : |(b x : ℚ)| ≤ A := by exact_mod_cast (abs_lt.2 ⟨mvpoly_poly_eq_lem_1986 x, polynomial_rings_eq_lem_4406 x⟩).le
    simp only [a1, e, add_sub_cancel_right]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℚ) C), Nat.cast_nonneg (α := ℚ) A]
  · simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow]
    rw [(polynomial_rings_exists_lem_690 _ h).1, (polynomial_rings_exists_lem_690 _ z0).1, hβ, ← _root_.zpow_natCast _ (a x : ℕ), ha, zpow_add₀ matrixLinearDef_936.ne', _root_.zpow_natCast,
      _root_.zpow_natCast, ← pow_mul]
    congr 2; ring

set_option maxHeartbeats 600000 in
theorem artin_galois_eq_lem_10182 (ArtinGaloisNs516 : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (hM : ConvexMeasureNs1604) : IsArtinGaloisEqPred960 := by
  intro hC h2 wt mvpoly_poly_eq_lem_1986 _ g M lw r
  classical
  have M0 := polynomial_rings_lt_lem_180 lw
  obtain ⟨m, I, hI⟩ := abelian_heights_prop_lem_730 g r M
  obtain ⟨C, c, hC⟩ := hC g r M m lw
  obtain ⟨matrixDef_726, n0, n1⟩ := card_abs_eq_zero_lem_14 r
  obtain ⟨c', 𝒯, tac_step_4, hT⟩ := lw.2.1 g (.inl rfl)
  have coreArithmeticDef_2492 := hM g r M c' 𝒯 tac_step_4
  obtain ⟨q₀, hq₀⟩ : ∃ q, Fintype.card (MatrixLinearNs1568 g M) = q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (tensorLiouvilleDef_74 g r M) = q := ⟨_, rfl⟩
  have polynomial_rings_eq_lem_1446 := (PolynomialRingsNs1260.const 2).mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  have matrix_linear_eq_lem_1198 := (PolynomialRingsNs1260.const (C + 1)).mul polynomial_rings_eq_lem_1446
  have pE := polynomial_rings_eq_lem_1446.add ((matrix_linear_eq_lem_1198.mul polynomial_rings_eq_lem_1446).mul (PolynomialRingsNs1260.const r))
  have suppCoeffSumDef_2 := (PolynomialRingsNs1260.const q₀).mul ((PolynomialRingsNs1260.const q₀).mul (pE.pow q))
  have matrix_linear_eq_lem_7568 := (((PolynomialRingsNs1260.const 2).mul pE).add (PolynomialRingsNs1260.const 1)).mul ((PolynomialRingsNs1260.const 1).add (matrix_linear_eq_lem_1198.mul (PolynomialRingsNs1260.const r)))
  have polynomial_rings_eq_lem_3520 := ((polynomial_rings_eq_lem_1446.mul (suppCoeffSumDef_2.mul ((PolynomialRingsNs1260.const m).mul matrix_linear_eq_lem_7568))).add pE).add (PolynomialRingsNs1260.const 2)
  obtain ⟨e, he⟩ := (PolynomialRingsNs1260.const (M + 1)).add ((suppCoeffSumDef_2.add (PolynomialRingsNs1260.const 1)).mul (polynomial_rings_eq_lem_3520.pow c))
  refine ⟨2 * e, fun A A2 T k _ y hy => or_iff_not_imp_right.2 fun nd => ?_⟩
  obtain ⟨a, a2, a1, top⟩ := abelian_heights_le_lem_914 A2
  replace top := top e _ (he a a2)
  obtain ⟨⟨U₀, u1, core_arithmetic_eq_lem_20322⟩, wittMvpolyPolyDef_84⟩ := coreArithmeticDef_2492.off T hy.1
  have polynomial_rings_iff_lem_290 := fun O p => artin_galois_prop_of_prime_val_lem (A := 2 * a) (O := O) (p := p) M0 hy ((hT _).1 u1) (Finset.prod_ne_zero_iff.1 core_arithmetic_eq_lem_20322) n0
    (fun o => (n1 o).2) C (by omega)
  beta_reduce at top
  generalize 2 * a + (C + 1) * (2 * a) * (2 * a) * r = E at top polynomial_rings_iff_lem_290
  generalize (C + 1) * (2 * a) = N₀ at top polynomial_rings_iff_lem_290
  obtain ⟨n, hn⟩ : ∃ n, q₀ * (q₀ * E ^ q) = n := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, (2 * E + 1) * (1 + N₀ * r) = W := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * W)) + E + 2 = P := ⟨_, rfl⟩
  rw [hn, hW, hP] at top
  push_cast at top
  have polynomial_rings_lt_lem_158 : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have abelianHeightsDef_260 : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have complexAnalyticDef_38 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  obtain ⟨B, hC⟩ := hC P (by omega)
  have h_step_hyp_49946 := log_height_le_lem_88 y
  obtain ⟨H, hb, hH⟩ := abelian_heights_exists_lem_28 y
  have matrix_linear_mem_lem_1776 : MatrixLinearNs1842.hasDerivDef_8 M ^ (8 * M ^ 2) = 1 := MatrixLinearNs2372.ComplexAnalyticNs108.R.polynomial_rings_ne_zero_lem_82 M0
  have h_ne_zero_hyp_1104 : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ (c₀ c₁ : MatrixLinearNs1568 g M) (o : tensorLiouvilleDef_74 g r M → ℕ), (∀ x, o x ≤ E) →
      ConvexMeasureNs1494 k (ArtinGaloisNs2232 (fun x => y (x, none, c₀)) matrixDef_726 C N₀ c₁ o) ((m * W : ℕ) * (ht y + 1) / P + P ^ c) := by
    intro c₀ c₁ o h_step_hyp_49314
    by_cases ex : ∃ O, ArtinGaloisNs2232 (fun x => y (x, none, c₀)) matrixDef_726 C N₀ c₁ o O
    swap
    · exact abelian_heights_eq_lem_2878 (by positivity) (not_exists.1 ex)
    obtain ⟨-, -, z0, artin_galois_eq_lem_252, ⟨b, hb₀⟩, cl, -⟩ := ex
    obtain ⟨z, hz⟩ : ∃ z, y ((none, c₁), none, c₀) = z := ⟨_, rfl⟩
    simp only [hz] at z0
    have coreArithmeticDef_2886 : (z : ℂ) ≠ 0 := fun e => z0 (Subtype.ext e)
    have d : OptimalSubvarieties.co M T (none, c₀) ≠ 0 := fun e => coreArithmeticDef_2886 (by rw [← hz, hy.2.2, IsMvpolyPolyCoeffNeZeroPred, e, div_zero])
    have hS : (log z * N₀ / (Real.pi * Complex.I)) • (1 : ArtinGaloisNs1088 r) ∈ submoduleMatrixSubmoduleDef ℂ (submoduleAbsDef_24 r) := Submodule.smul_mem _ _
      (Submodule.subset_span ⟨1, Submodule.subset_span isSymm_one, Matrix.map_one _ Rat.cast_zero Rat.cast_one⟩)
    have sh := matrix_linear_eq_lem_11548 l mvpoly_poly_eq_lem_1986 M submodule_abs_mem_lem_10 hy.1 hS
    have w₁ := (((l.val_fld_3830 g r).2.2 T hy.1).2.2.2.2.2 _ submodule_abs_mem_lem_10).2.2.2.ge ⟨_, hS, rfl⟩
    generalize T + IsMatrixCoeffMatrixEqZeroPred g _ = T₁ at sh w₁
    replace sh : ∀ x, OptimalSubvarieties.co M T₁ x = OptimalSubvarieties.co M T x * z ^ (N₀ * matrixDef_726 x.1) := fun x => by
      have e : mvpoly_poly_tot_deg_eq_lem_16 1 x.1 = matrixDef_726 x.1 := by
        have := congrArg (Rat.cast : ℚ → ℂ) (n1 x.1).1
        rw [mvpoly_poly_tot_deg_eq_lem_16, one_mulVec]
        simpa [dotProduct] using this.symm
      have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [sh, matrix_linear_eq_zero_lem_1112, e, MatrixLinearNs2372.ex]
      nth_rewrite 2 [← exp_log coreArithmeticDef_2886]
      rw [← exp_nat_mul]
      congr 2; push_cast; field_simp
    have d₁ : OptimalSubvarieties.co M T₁ (none, c₀) = OptimalSubvarieties.co M T (none, c₀) := by rw [sh, n0]; simp
    have p₁ : PolynomialRingsNs1702 M T₁ k fun i => y i * z ^ (N₀ * matrixDef_726 i.1.1) / z ^ (N₀ * matrixDef_726 i.2.1) := ⟨w₁.1, hy.2.1, fun i => by
      rw [IsMvpolyPolyCoeffNeZeroPred, sh, sh, ← div_mul_div_comm, ← mul_div_assoc]
      simp [hy.2.2, IsMvpolyPolyCoeffNeZeroPred]⟩
    obtain ⟨u, hu⟩ : ∃ u : tensorLiouvilleDef_74 g r M → k, ∀ x, y (x, none, c₀) * z ^ (N₀ * matrixDef_726 x.1) = u x := ⟨_, fun _ => rfl⟩
    have val_eq_lem_462 : u (none, c₁) = z := by rw [← hu, hz, n0]; simp
    have u0 : ∀ x, u x = 0 ↔ y (x, none, c₀) = 0 := fun x => by rw [← hu, mul_eq_zero, or_iff_left (pow_ne_zero _ z0)]
    have IsSubmoduleAbsExistsPred82 : ∀ x, OptimalSubvarieties.co M T x ≠ 0 → u x ≠ 0 := fun x h e => div_ne_zero h d
      ((hy.2.2 (x, none, c₀)).symm.trans (by rw [(u0 x).1 e]; rfl))
    have norm_sum_le_lem_4 : ∀ x, (u x : ℂ) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T₁ x := fun x => by
      rw [F.linear_recurrence_le_lem, d₁, sh, mul_div_right_comm, ← hu]
      simp [hy.2.2, IsMvpolyPolyCoeffNeZeroPred]
    have bu : ∀ x, CoreArithmeticNs2000 H (u x) (1 + N₀ * r) := fun x => hu x ▸ ((hb _).mul ((hz ▸ hb _ : CoreArithmeticNs2000 H z 1).pow _)).mono
      (by rw [mul_one]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (n1 _).2.1) 1)
    have combinatoricsGraphDef_180 : ∀ x, CoreArithmeticNs2000 H (u x) W := fun x => (bu x).mono (hW ▸ Nat.le_mul_of_pos_left _ (by omega))
    have h_step_hyp_51214 : ∀ x, CoreArithmeticNs2000 H (u x ^ o (none, c₁) / z ^ o x) W := fun x =>
      (((bu x).pow _).core_arithmetic_eq_lem_300 ((val_eq_lem_462 ▸ bu _ : CoreArithmeticNs2000 H z _).pow _)).mono (by
        rw [← add_mul, ← hW]; exact Nat.mul_le_mul_right _ (by have := h_step_hyp_49314 x; have := h_step_hyp_49314 (none, c₁); omega))
    obtain ⟨ξ, yz, h_step_hyp_56290, -, -, log_eventually_fld, h_step_hyp_5724, h_step_hyp_42266, h_step_hyp_10850, core_arithmetic_eq_lem_7230⟩ := hI k z ⟨_, hy.2.1⟩ 0 0 u u
      (fun x => u x ^ o (none, c₁) / z ^ o x) fun x => (u x ^ o (none, c₁) / z ^ o x)⁻¹
    have hat : ArtinGaloisNs1958 I c₀ T₁ T₁ fun i => ξ i := ⟨w₁.1, w₁.1, d₁ ▸ d, d₁ ▸ d, by simp only [h_step_hyp_56290],
      fun x => ⟨by simp only [log_eventually_fld, norm_sum_le_lem_4], by simp only [h_step_hyp_5724, norm_sum_le_lem_4]⟩⟩
    have his : Is I C P ξ (.inr (Finset.univ.filter fun x => u x = 0, o, c₁)) := by
      refine ⟨by simpa [val_eq_lem_462] using z0, artin_galois_eq_lem_252, fun x => (h_step_hyp_49314 x).trans (by omega), by rw [yz, log_eventually_fld, val_eq_lem_462], fun x => by rw [log_eventually_fld, h_step_hyp_5724],
        fun x h => by simpa [log_eventually_fld] using h, fun x h => ⟨by rw [log_eventually_fld, yz, h_step_hyp_42266, mul_div_cancel₀ _ (pow_ne_zero _ z0)], ?_⟩,
        ⟨Finset.univ.filter fun x => ¬ u x = 0, ⟨⟨U₀, (hT _).1 u1, fun x h => Finset.mem_filter.2
          ⟨Finset.mem_univ _, IsSubmoduleAbsExistsPred82 _ (Finset.prod_ne_zero_iff.1 core_arithmetic_eq_lem_20322 x h)⟩⟩, fun o => (wittMvpolyPolyDef_84 o).imp fun x h =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, IsSubmoduleAbsExistsPred82 _ h⟩⟩, (Finset.disjoint_filter_filter_not _ _ _).symm⟩,
        ⟨b, fun x h => (hb₀ x h).imp_left fun e => Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩⟩, N₀,
        fun x h => (n1 x.1).1 ▸ cl x fun e => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩)⟩
      rw [h_step_hyp_42266, h_step_hyp_10850]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using h)) (pow_ne_zero _ z0))
    have matrix_linear_eq_lem_4104 := (combinatoricsGraphDef_180 (none, c₁)).core_arithmetic_ne_lem (y := 0) Height.logHeight₁_zero W
    refine combinatorics_graph_le_lem_994 ((hC I c₀ _ T₁ T₁ (submoduleAbsDef_24 r) k ξ hat his (by rwa [yz]) submodule_abs_mem_lem_10 rfl).resolve_left
      fun o => nd (abelian_heights_prop_lem_302 ArtinGaloisNs516 l hy.1 w₁ o (by linarith))) ?_ (add_le_add_left (div_le_div_of_nonneg_right
        (hH m W ξ (core_arithmetic_eq_lem_7230 (CoreArithmeticNs2000 H · W) (val_eq_lem_462 ▸ combinatoricsGraphDef_180 _) (matrix_linear_eq_lem_4104.core_arithmetic_ne_lem (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.log_height_eq_zero_lem_30 h_ne_zero_hyp_1104 (Subtype.ext matrix_linear_mem_lem_1776)) _) matrix_linear_eq_lem_4104 matrix_linear_eq_lem_4104 combinatoricsGraphDef_180 combinatoricsGraphDef_180 h_step_hyp_51214
          fun x => (h_step_hyp_51214 x).core_arithmetic_eq_lem_90)) (Nat.cast_nonneg _)) _)
    rintro O ⟨h_eq_hyp_8952, -, -, -, -, π, h_eq_hyp_8246, h_step_hyp_35446, IsMatrixLinearLePred76, ord⟩
    simp only [hz, hu, ne_eq, ← u0] at ord
    have matrixLinearDef_936 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun e => h_eq_hyp_8246 (Subtype.ext e)
    have coreArithmeticDef_1360 : O.valuation (z : ℂ) = O.valuation (π : ℂ) ^ o (none, c₁) := val_eq_lem_462 ▸ ord _ (val_eq_lem_462 ▸ z0)
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => by
      by_cases e : u x = 0
      · rw [e]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, ord x e]; exact pow_le_one' h_step_hyp_35446.le _
    have un : ∀ x, u x ^ o (none, c₁) / z ^ o x = 0 ∨ O.valuation ((u x ^ o (none, c₁) / z ^ o x : k) : ℂ) = 1 := fun x => by
      by_cases e : u x = 0
      · left; rw [e, zero_pow artin_galois_eq_lem_252.ne', zero_div]
      · right
        simp only [IntermediateField.coe_div, SubmonoidClass.coe_pow, map_div₀, map_pow]
        rw [ord x e, coreArithmeticDef_1360, ← pow_mul, ← pow_mul, mul_comm]
        exact div_self (pow_ne_zero _ matrixLinearDef_936)
    refine ⟨core_arithmetic_eq_lem_7230 (fun x => (x : ℂ) ∈ O) (val_eq_lem_462 ▸ mem _) ((O.valuation_le_one_iff _).1 (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.val_eq_lem_260 O h_ne_zero_hyp_1104 matrix_linear_mem_lem_1776).le)
      (zero_mem O) (zero_mem O) mem mem (fun x => ?_) fun x => ?_, by rw [yz, coreArithmeticDef_1360]; exact pow_lt_one' h_step_hyp_35446 artin_galois_eq_lem_252.ne',
      fun O' e p j pp MatrixLinearNs2128 _ vp => ?_⟩
    · rcases un x with e | e
      · rw [e]; exact zero_mem O
      · exact (O.valuation_le_one_iff _).1 e.le
    · rcases un x with e | e
      · rw [e, _root_.inv_zero]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, e, _root_.inv_one]
    have s := statement_type_bridge e
    obtain ⟨N, s', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := h2 g r M lw c₀ T₁ k _ (submoduleAbsDef_24 r) p j (o (none, c₁)) O' z π p₁ (d₁ ▸ d) submodule_abs_mem_lem_10 pp (by omega)
      (by rw [map_mul, val_eq_lem_190 e h_eq_hyp_8952, vp, one_mul]) π.2 (fun e => h_eq_hyp_8246 (Subtype.ext e)) ((s.lt_one_iff_lt_one (x := π)).1 h_step_hyp_35446)
      (fun x hx h => (s ⟨x, hx⟩ π).1 (IsMatrixLinearLePred76 ⟨x, hx⟩ ((s.lt_one_iff_lt_one (x := ⟨x, hx⟩)).2 h)))
      (by simpa using (s.eq_iff (r := z) (s := π ^ o (none, c₁))).1 (by simpa using coreArithmeticDef_1360))
      fun h => by have := Nat.le_of_dvd artin_galois_eq_lem_252 h; have := h_step_hyp_49314 (none, c₁); omega
    rw [yz]
    exact ⟨N, s', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, fun a η D i _ => linear_recurrence_eq_lem_844 a η D i⟩
  have f1 := sum_exists_lem_256 wt (fun i O => y i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y i : ℂ) ≤ O.valuation (π : ℂ) ^ (2 * a))
    (fun i => Height.logHeight₁ (y i) / Module.finrank ℚ k / (2 * a : ℕ)) (k := k) fun i => by
      by_cases sumDef_200 : y i = 0
      · exact abelian_heights_eq_lem_2878 (div_nonneg (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          fun O h => h.1 sumDef_200
      · exact combinatorics_graph_le_lem_994 ((wt k).2.2.1 (y i) (2 * a) sumDef_200 (by omega)) (fun O h => h.2) le_rfl
  have f2 := sum_exists_lem_256 wt _ _ fun c₀ => sum_exists_lem_256 wt _ _ fun c₁ => sum_exists_lem_256 wt _ _ fun o : tensorLiouvilleDef_74 g r M → Fin E =>
    cls c₀ c₁ (fun x => o x) fun x => (o x).2.le
  rw [← Finset.sum_div, ← Finset.sum_div, ← ht] at f1
  rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, hq₀, Fintype.card_fun,
    Fintype.card_fin, hq, smul_smul, smul_smul, mul_assoc q₀, hn, nsmul_eq_mul] at f2
  refine combinatorics_graph_le_lem_994 (artin_galois_prop_of_prime_val_lem_2 wt ((wt k).2.1 M M0) (artin_galois_prop_of_prime_val_lem_2 wt f1 f2 fun _ _ h => h) fun O ⟨p, pp, vp⟩ h => ?_) (fun _ h => h) ?_
  · refine ((O.valuation_le_one_iff _).2 (natCast_mem O M)).lt_or_eq.imp_right fun v => or_iff_not_imp_left.2 fun hn => ?_
    exact polynomial_rings_iff_lem_290 O p pp vp v h fun i sumDef_200 π h_step_hyp_35446 => not_le.1 fun le => hn ⟨i, sumDef_200, π, h_step_hyp_35446, le⟩
  · have := abelian_heights_le_lem_802 (n := n) (w := m * W) (P := P) h_step_hyp_49946 A2 a1 (by omega)
    have := Real.log_le_self complexAnalyticDef_38
    have : ht y / (2 * a : ℕ) ≤ ht y / A / 2 := by
      rw [div_div]; exact div_le_div_of_nonneg_left h_step_hyp_49946 (by positivity) (by push_cast; linarith)
    linarith
end OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
