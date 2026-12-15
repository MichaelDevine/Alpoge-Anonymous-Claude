import Proofs.ArtinGalois.ArtinGaloisNs678ArtinGaloisEq
import Proofs.TensorLiouville.OptimalSubvarietiesPolynomialRingsMem
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 ArtinGaloisClosureNs tensor_liouville_le_lem_2 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 mvpoly_poly_le_lem_312 witt_subspace_mem_lem_138)
variable {g r M m n : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108.R (polynomial_rings_eq_of_lin_indep_lem tendsto_exists_lem_18 tendsto_eq_lem_426 convexMeasureDef_898 core_arithmetic_eventually_lem_48)

theorem cont_exists_of_compact_lem (l : coreArithmeticDef_1042) {K : Set (ArtinGaloisNs1088 (g + r))} (h : K ⊆ absDef_574 g r) (hK : IsCompact K) : ∃ B, ∀ T ∈ K, AbelianHeightsNs314 B (matrixLinearDef_1292 T) := by
  have c1 : ∀ a j, Continuous fun T : ArtinGaloisNs1088 (g + r) => matrixDef_106 T a j := by
    rintro (a | a) j
    exacts [continuous_apply_apply a j, continuous_const]
  have c2 : Continuous (matrixLinearDef_1116 (g := g) (r := r)) := continuous_matrix (by
    rintro a (j | j)
    · exact c1 a j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [matrixLinearDef_1116, fromCols_apply_inr, of_apply, Fin.addCases_left]; exact (c1 _ _).star
      · simp only [matrixLinearDef_1116, fromCols_apply_inr, of_apply, Fin.addCases_right]; exact continuous_const)
  have matrix_linear_eq_lem_12938 : ContinuousOn (matrixLinearDef_1292 (g := g) (r := r)) K := fun T hT => ((c2.continuousAt.mul continuousAt_const).mul
    (ContinuousAt.comp (f := matrixLinearDef_1116) (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (l.val_fld_5166 g r T (h hT)).1)) c2.continuousAt)).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (E := artinGaloisDef_1040 (g + r) → artinGaloisDef_1040 (g + r) → ℂ) (f := fun T => matrixLinearDef_1292 T) matrix_linear_eq_lem_12938
  exact ⟨B, fun T hT i j => ((norm_le_pi_norm (matrixLinearDef_1292 T i) j).trans
    (norm_le_pi_norm (G := fun _ => artinGaloisDef_1040 (g + r) → ℂ) (matrixLinearDef_1292 T) i)).trans (hB T hT)⟩
theorem polynomial_rings_prop_of_norm_prod_lem (ArtinGaloisNs516 : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (coreArithmeticDef_2492 : DetStruct g r M 𝒯) (hq : ∀ U, U ∈ 𝒯 ↔ IsCardExistsPred94 U)
    {U : Finset (tensorLiouvilleDef_74 g r M)} (hU : IsAbsProdExistsPred U) {c₀ : MatrixLinearNs1568 g M} {β : ℂ → ArtinGaloisNs1088 (g + r)} {B : ℝ}
    (h : ∀ᶠ t : ℝ in atTop, β (t * I) ∈ absDef_574 g r ∧ (∀ c, ‖F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) (β (t * I)) c‖ ≤ B) ∧
      ∃ x : ℂ, ‖x‖ ≤ B ∧ x * ∏ c ∈ U, F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) (β (t * I)) c = 1) : IsMvpolyPolyFrequentlyPred2 β := by
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := coreArithmeticDef_2492.proper (closedBall 0 B ∩ {x | 1 ≤ B * ‖∏ c ∈ U, x c‖})
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))) fun x hx => by
      have : ∀ c ∈ U, x c ≠ 0 := Finset.prod_ne_zero_iff.1 fun e => by
        have := hx.2
        rw [Set.mem_setOf_eq, e, norm_zero, mul_zero] at this
        linarith
      obtain ⟨⟨U₀, u1, core_arithmetic_eq_lem_20322⟩, wittMvpolyPolyDef_84⟩ := hU
      exact ⟨⟨U₀, (hq _).2 u1, Finset.prod_ne_zero_iff.2 fun c hc => this _ (core_arithmetic_eq_lem_20322 c hc)⟩,
        fun o => (wittMvpolyPolyDef_84 o).imp fun c hc => this _ hc⟩
  obtain ⟨B', hB⟩ := cont_exists_of_compact_lem l linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  refine ⟨B', (h.mono fun t ⟨h1, h2, x, h3, h4⟩ => ?_).frequently⟩
  have e : (OptimalSubvarieties.co M (β (t * I)) (none, c₀))⁻¹ • OptimalSubvarieties.co M (β (t * I)) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) (β (t * I)) :=
    funext fun c => (div_eq_inv_mul _ _).symm
  obtain ⟨γ, g1, T', g2, coreArithmeticDef_2204⟩ := linear_recurrence_eq_lem_320 _ h1 (OptimalSubvarieties.co M (β (t * I)) (none, c₀))⁻¹ (by
    rw [e]
    exact ⟨mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h3)).2 h2), by
      rw [Set.mem_setOf_eq, ← norm_one (α := ℂ), ← h4, norm_mul]
      exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)⟩)
  refine ⟨γ⁻¹, matrix_linear_eq_lem_3084 l (tensor_liouville_eq_lem_816 l g1), ?_⟩
  rw [coreArithmeticDef_2204, matrix_linear_eq_lem_4446 ArtinGaloisNs516 l (tensor_liouville_eq_lem_816 l g1) (linear_recurrence_eq_lem_486 g2)]
  exact hB _ g2
theorem tendsto_eq_lem_580 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {β : ℂ → ArtinGaloisNs1088 (g + r)} {b : ArtinGaloisNs1088 (g + r)} (h : IsTendstoMemPred β b) (y : artinGaloisDef_1040 (g + r) → ℚ) :
    Tendsto (fun t : ℝ => matrix_linear_ne_zero_lem_22 (β (t * I)) y) atTop (𝓝 (matrix_linear_ne_zero_lem_22 b y)) :=
  (((mvpoly_poly_eq_lem_1986 g r).1 _ h.1).2.2.1 y).continuousAt.tendsto.comp h.2
theorem polynomial_rings_ne_zero_of_tendsto_lem (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (coreArithmeticDef_2492 : DetStruct g r M 𝒯) {c₀ : MatrixLinearNs1568 g M} {β : ℂ → ArtinGaloisNs1088 (g + r)}
    {b : ArtinGaloisNs1088 (g + r)} (hb : IsTendstoMemPred β b) {x : ℝ → tensorLiouvilleDef_74 g r M → ℂ} {a : tensorLiouvilleDef_74 g r M → ℂ}
    (hx : ∀ c, Tendsto (fun t => x t c) atTop (𝓝 (a c))) (h : ∀ᶠ t : ℝ in atTop, OptimalSubvarieties.co M (β (t * I)) (none, c₀) ≠ 0 ∧
      ∀ c, x t c = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) (β (t * I)) c) :
    OptimalSubvarieties.co M b (none, c₀) ≠ 0 ∧ ∀ c, OptimalSubvarieties.co M b c = OptimalSubvarieties.co M b (none, c₀) * a c := by
  have h1 : ∀ c, OptimalSubvarieties.co M b c = OptimalSubvarieties.co M b (none, c₀) * a c := fun c =>
    tendsto_nhds_unique_of_eventuallyEq (tendsto_eq_lem_580 mvpoly_poly_eq_lem_1986 hb _) ((tendsto_eq_lem_580 mvpoly_poly_eq_lem_1986 hb _).mul (hx c)) (h.mono fun t ht => by
      change OptimalSubvarieties.co M _ c = OptimalSubvarieties.co M _ (none, c₀) * x t c
      rw [ht.2, F.linear_recurrence_le_lem, mul_div_cancel₀ _ ht.1])
  refine ⟨fun h0 => ?_, h1⟩
  obtain ⟨c, hc⟩ := (coreArithmeticDef_2492.off _ hb.1).2 none
  exact hc (by rw [h1, h0, zero_mul])
theorem polynomial_rings_exists_lem_678 (ArtinGaloisNs516 : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (h_le_hyp_118 : 64 ∣ M) {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (coreArithmeticDef_2492 : DetStruct g r M 𝒯) {T T' : ArtinGaloisNs1088 (g + r)}
    (h : T ∈ absDef_574 g r) (h' : T' ∈ absDef_574 g r) (e : ConvexMeasureNs1122 (OptimalSubvarieties.co M T) (OptimalSubvarieties.co M T')) : ∃ κ, AbelianHeightsNs16 M κ ∧ T' = arithmeticAction κ.1 T := by
  obtain ⟨γ, hγ, e⟩ := coreArithmeticDef_2492.sep _ h _ h' e
  have d : 32 ∣ 2 * M := Dvd.dvd.mul_left (Dvd.dvd.trans (by norm_num) h_le_hyp_118) 2
  rcases (coreArithmeticDef_2492.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ).1 with c | ⟨rfl, c⟩
  · exact ⟨γ, ⟨hγ, CoreArithmeticNs4000.MatrixLinearNs774.polynomial_rings_eq_lem_88 c d⟩, e⟩
  let ε : IsMultiplicativeSpectrumPoint (g + 0) := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  have q : combinatoricsGraphDef_32 ε.1 = -1 := by ext i j; simp [ε, combinatoricsGraphDef_32, one_apply]
  have a : ∀ x, arithmeticAction ε.1 x = x := fun x => by rw [(ArtinGaloisNs516.f.val_fld_4024 _).1, q]; exact ((ArtinGaloisNs516.f.val_fld_4024 _).2.2.1 x).2
  have i : MatrixLinearNs1276 ε := fun j => j.elim0
  refine ⟨γ * ε, ⟨mul_mem hγ ((coreArithmeticDef_2492.mem ε).2 ⟨i, fun x _ => ⟨1, one_ne_zero, by rw [a, one_smul]⟩⟩), ?_⟩,
    by rw [core_arithmetic_eq_lem_24950 ArtinGaloisNs516 l i (tensor_liouville_eq_lem_816 l hγ) h, a, e]⟩
  have : artin_galois_mem_lem_1100 (γ * ε).1 = -artin_galois_mem_lem_1100 γ.1 := by rw [Submonoid.coe_mul, show ε.1 = -1 from rfl, mul_neg, mul_one]; rfl
  rw [this]
  exact CoreArithmeticNs4000.matrix_zmod_iff_lem_18.2 (by rw [map_neg, CoreArithmeticNs4000.matrix_zmod_iff_lem_18.1 (CoreArithmeticNs4000.MatrixLinearNs774.polynomial_rings_eq_lem_88 c d), map_neg, neg_neg])

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : MatrixLinearNs1768 g r M m} {c₀ : MatrixLinearNs1568 g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {MatrixLinearNs904 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint (SchemesCurvesNs400 g r))}
  {ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint (g + r)} {C' X Z N : ℕ} {t : MatrixLinearSizeNs2 g r M} {S : Fin m → ℂ} {ev : mvpolyPolyDef_588 T →+* ℂ} {s : ℝ} {y : Fin n → ℂ}
  {β : ℂ → TensorLiouvilleUltraNs (SchemesCurvesNs400 g r) (Fin m)}
theorem polynomial_rings_eq_lem_4528 (D : PolynomialRingsNs280 I C' t S X Z T ξ ev N) (C : CoreArithmeticNs1612 I c₀ T ξ c Y MatrixLinearNs904 𝒮 Γ ρ) (B : MatrixLinearNs118 𝒮 s y β) (i : Fin m) :
    IsMvpolyPolyAnalyticExistsPred4 s y fun u => (β u).2 i :=
  polynomial_rings_eq_of_lin_indep_lem.2 ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => (mvpoly_poly_eq_lem_2044 D C (B.2 u hu)).2.1 i⟩
theorem matrix_linear_eq_zero_lem_1196 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (pu : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct390) {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (coreArithmeticDef_2492 : DetStruct g r M 𝒯) (D : PolynomialRingsNs280 I C' t S X Z T ξ ev N)
    (C : CoreArithmeticNs1612 I c₀ T ξ c Y MatrixLinearNs904 𝒮 Γ ρ) (B : MatrixLinearNs118 𝒮 s y β) : ∃ a : Fin m → ℂ,
    (∀ i, Tendsto (fun x : ℝ => (β (x * Complex.I)).2 i) atTop (𝓝 (a i))) ∧ ∀ j b, IsTendstoMemPred (fun u => norm_abs_exists_lem_4 j (β u).1) b →
      OptimalSubvarieties.co M b (none, c₀) ≠ 0 ∧ ∀ k, OptimalSubvarieties.co M b k = OptimalSubvarieties.co M b (none, c₀) * a (cond j (I.u' k) (I.u k)) := by
  choose a ha using fun j => tendsto_exists_lem_18 pu (polynomial_rings_eq_lem_4528 D C B j)
  exact ⟨a, ha, fun j b hb => polynomial_rings_ne_zero_of_tendsto_lem mvpoly_poly_eq_lem_1986 coreArithmeticDef_2492 hb (fun k => ha _)
    ((convexMeasureDef_898.eventually core_arithmetic_eventually_lem_48).mono fun x hx => (polynomial_rings_ne_zero_lem_224 C j (B.2 _ hx)).2)⟩
end

theorem polynomial_rings_eq_lem_5136 (ArtinGaloisNs516 : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (hM : ConvexMeasureNs1604) (pu : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct390) : IsArtinGaloisExistsPred322 := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X Z T ξ ev N c Y MatrixLinearNs904 𝒮 Γ ρ s y k β convex_measure_exists_lem_240 R D C P i
  refine ⟨polynomial_rings_eq_lem_4528 D C (P.matrix_linear_le_of_matrix_lem_2 i), fun ⟨q, hq, hz⟩ => ?_⟩
  obtain ⟨c', 𝒯, tac_step_4, hT⟩ := lw.2.1 g (.inl rfl)
  have coreArithmeticDef_2492 := hM g r M c' 𝒯 tac_step_4
  obtain ⟨a, ha, lc⟩ := matrix_linear_eq_zero_lem_1196 mvpoly_poly_eq_lem_1986 pu coreArithmeticDef_2492 D C (P.matrix_linear_le_of_matrix_lem_2 i)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (tendsto_eq_lem_426 hz hq)
  have pt : ∀ᶠ x : ℝ in atTop, (convex_measure_eq_lem_4730 s y (x * Complex.I), β i (x * Complex.I)) ∈ 𝒮 :=
    (convexMeasureDef_898.eventually core_arithmetic_eventually_lem_48).mono fun x hx => (P.matrix_linear_le_of_matrix_lem_2 i).2 _ hx
  have ty : ∀ᶠ x : ℝ in atTop, Is I C' X (β i (x * Complex.I)).2 t := pt.mono fun x hx => (mvpoly_poly_eq_lem_2044 D C hx).1
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, o, c₁⟩
  · have IsMvpolyPolyCardExistsPred10 : ∀ᶠ x : ℝ in atTop, ∀ j, ‖(β i (x * Complex.I)).2 j‖ ≤ ‖a‖ + 1 :=
      (((tendsto_pi_nhds.2 ha).norm).eventually_le_const (lt_add_one ‖a‖)).mono fun x hx j =>
        (norm_le_pi_norm _ j).trans hx
    have ex : ∀ j, ∃ b, IsTendstoMemPred (fun u => norm_abs_exists_lem_4 j (β i u).1) b := fun j => (P.lim i j).1 (polynomial_rings_prop_of_norm_prod_lem ArtinGaloisNs516 l coreArithmeticDef_2492 hT D.ty.1 (c₀ := c₀)
      (((pt.and ty).and IsMvpolyPolyCardExistsPred10).mono fun x ⟨⟨p, q⟩, w⟩ => by
        obtain ⟨p1, -, core_arithmetic_ne_zero_lem_70⟩ := polynomial_rings_ne_zero_lem_224 C j p
        refine ⟨p1, fun c => (congrArg norm (core_arithmetic_ne_zero_lem_70 c)).symm.trans_le (w _), _, w (cond j I.χ' I.χ),
          (congrArg _ (Finset.prod_congr rfl fun c _ => (core_arithmetic_ne_zero_lem_70 c).symm)).trans ?_⟩
        cases j
        exacts [q.2.1, q.2.2.1]))
    obtain ⟨b, hb⟩ := ex false
    obtain ⟨b', hb'⟩ := ex true
    obtain ⟨e1, e2⟩ := lc _ b hb
    obtain ⟨f1, f2⟩ := lc _ b' hb'
    have matrix_linear_eq_lem_9940 : ∀ c, a (I.u c) = a (I.u' c) := fun c => by
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).sub (ha (I.u' c))) ((ha I.z).mul (ha (I.ρ c)))
        (ty.mono fun x hx => hx.2.2.2.2 c)
      rwa [z0, zero_mul, sub_eq_zero] at this
    obtain ⟨κ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := polynomial_rings_exists_lem_678 ArtinGaloisNs516 l lw.1 coreArithmeticDef_2492 hb.1 hb'.1 ⟨_, div_ne_zero f1 e1, funext fun c => by
      rw [Pi.smul_apply, smul_eq_mul, e2 c, f2 c, cond_false, cond_true, matrix_linear_eq_lem_9940, ← mul_assoc, div_mul_cancel₀ _ e1]⟩
    exact ⟨κ, linear_recurrence_eq_lem_486, b, hb, linear_recurrence_eq_lem_500 ▸ hb'⟩
  · refine ⟨1, fun h1 => ?_⟩
    obtain ⟨b, hb, tb⟩ := (P.lim i true).2 h1
    obtain ⟨-, matrix_linear_le_lem_2040, -, -, -, -, -, -, ⟨b₀, hb₀⟩, -⟩ := D.ty
    obtain ⟨U, u1, core_arithmetic_eq_lem_20322⟩ := tac_step_4.base.polynomial_rings_prop_of_mvpoly_poly_lem_412 b hb
    obtain ⟨c, wittMvpolyPolyDef_84, u4⟩ := ((hT U).1 u1).2 b₀
    have e0 : a (I.u (none, c)) = 0 := by
      by_cases IsConvexMeasureExistsPred82 : (none, c) ∈ Z₀
      · exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds (ty.mono fun x hx => hx.2.2.2.2.2.1 _ IsConvexMeasureExistsPred82)
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u (none, c))).pow (o (none, c₁)))
        (((ha I.z).pow (o (none, c))).mul (ha (I.ρ (none, c)))) (ty.mono fun x hx => (hx.2.2.2.2.2.2.1 _ IsConvexMeasureExistsPred82).1)
      rwa [z0, zero_pow ((hb₀ c u4).resolve_left IsConvexMeasureExistsPred82).ne', zero_mul, pow_eq_zero_iff matrix_linear_le_lem_2040.ne'] at this
    have matrixLinearDef_216 : ∀ c, Tendsto (fun x : ℝ => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (norm_abs_exists_lem_4 true (β i (x * Complex.I)).1)) c) atTop (𝓝 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M b c)) := fun c =>
      ((tac_step_4.base.artin_galois_prop_lem_1672 c).continuousOn b hb).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tb, pt.mono fun x hx => (polynomial_rings_ne_zero_lem_224 C true hx).1.2⟩)
    have := tendsto_nhds_unique_of_eventuallyEq (matrixLinearDef_216 c) ((matrixLinearDef_216 c₀).mul (ha (I.u (none, c)))) ((pt.and ty).mono fun x hx => by
      obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := polynomial_rings_ne_zero_lem_224 C true hx.1
      have e := fun c => (((mvpoly_poly_eq_lem_1986 g r).1 _ p1).2.2.2 M (none, c)).2
      change matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M _ c = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M _ c₀ * _
      rw [← hx.2.2.2.2.2.1, show (β i (x * Complex.I)).2 (I.u' (none, c)) = _ from core_arithmetic_ne_zero_lem_70 _, ← e c, ← e c₀, F.linear_recurrence_le_lem,
        mul_div_cancel₀ _ p2])
    rw [e0, mul_zero] at this
    exact Finset.prod_ne_zero_iff.1 core_arithmetic_eq_lem_20322 c wittMvpolyPolyDef_84 this
end OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
