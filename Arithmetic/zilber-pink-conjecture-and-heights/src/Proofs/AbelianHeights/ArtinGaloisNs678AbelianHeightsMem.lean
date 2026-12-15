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

theorem abelian_heights_mem_lem_48 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : ArtinGaloisNs1728 O σ) {x : ℂ} (hx : IsAlgebraic ℚ x) (m : σ x ∈ O) :
    x ∈ O := by
  by_contra n
  have x0 : x ≠ 0 := fun e => n (e ▸ zero_mem O)
  have a := O.mem_nonunits_iff.1 (O.inv_mem_nonunits_iff.2 (.inr n))
  have b := O.valuation.map_add_lt (h _ hx.inv ((O.valuation_le_one_iff _).1 a.le)) a
  rw [sub_add_cancel, map_inv₀, ← O.mem_nonunits_iff, O.inv_mem_nonunits_iff] at b
  exact b.elim ((map_ne_zero σ).2 x0) (· m)
def ArtinGaloisNs1956 {k : AlgClosureLoc10} (y y' : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M → k) (i : MatrixLinearNs1568 g M × Finset (tensorLiouvilleDef_74 g r M) × tensorLiouvilleDef_74 g r M) (O : ValuationSubring ℂ) :
    Prop := O.valuation (M : ℂ) = 1 ∧ IsAbsProdExistsPred i.2.1 ∧ y (i.2.2, none, i.1) ≠ y' (i.2.2, none, i.1) ∧
  (∀ c, (y' (c, none, i.1) : ℂ) ∈ O) ∧ (∀ c ∈ i.2.1, O.valuation (y' (c, none, i.1) : ℂ) = 1) ∧
  (∀ c, O.valuation ((y (c, none, i.1) : ℂ) - y' (c, none, i.1)) ≤
    O.valuation ((y (i.2.2, none, i.1) : ℂ) - y' (i.2.2, none, i.1))) ∧ ∃ σ, ArtinGaloisNs1728 O σ ∧ ∀ j, σ (y j) = y' j
theorem abelian_heights_exists_of_val_lem (M0 : 0 < M) {T T' : ArtinGaloisNs1088 (g + r)} {k : AlgClosureLoc10} {y y' : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M → k} (hy : PolynomialRingsNs1702 M T k y)
    (hy' : PolynomialRingsNs1702 M T' k y') (off : ∃ c, OptimalSubvarieties.co M T' (none, c) ≠ 0) (ne : IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T') ≠ IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T))
    {O : ValuationSubring ℂ} (h_eq_hyp_8952 : O.valuation (M : ℂ) = 1) (mv : IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T')) O)
    (mvpolyPolySuppDef_90 : IsValExistsPred86 M T' O) (mvpoly_poly_eq_lem_1152 : ¬ WittSubspaceNs24 M ⊥ T' O) : ∃ i, ArtinGaloisNs1956 y y' i O := by
  classical
  haveI : Nonempty (MatrixLinearNs1568 g M) := ⟨fun _ => ⟨0, M0⟩⟩
  choose c hc using fun o => Finite.exists_max fun c => O.valuation (OptimalSubvarieties.co M T' (o, c))
  have d0 : O.valuation (OptimalSubvarieties.co M T' (none, c none)) ≠ 0 := fun e => by
    obtain ⟨c', h⟩ := off
    exact h ((map_eq_zero _).1 (le_zero_iff.1 (e ▸ hc none c')))
  have top : ∀ o, O.valuation (OptimalSubvarieties.co M T' (o, c o)) = O.valuation (OptimalSubvarieties.co M T' (none, c none)) := by
    rintro (_ | p)
    · rfl
    by_contra n
    refine mvpoly_poly_eq_lem_1152 ⟨Pi.single p 1, c, fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; simp [injDef_100], hc, ?_⟩
    rwa [Finset.prod_eq_single p (fun q _ hq => by rw [Pi.single_eq_of_ne hq, zpow_zero]) (by simp), Pi.single_eq_same,
      zpow_one, map_div₀, Ne, div_eq_one_iff_eq d0]
  have v : ∀ x, O.valuation (y' (x, none, c none) : ℂ) =
      O.valuation (OptimalSubvarieties.co M T' x) / O.valuation (OptimalSubvarieties.co M T' (none, c none)) := fun x => by rw [hy'.2.2, IsMvpolyPolyCoeffNeZeroPred, map_div₀]
  obtain ⟨σ, s1, s2⟩ := mv
  have witt_subspace_eq_lem_2272 : ∀ j, σ (y j) = y' j := fun j => by rw [hy.2.2, hy'.2.2, s2]
  obtain ⟨c₁, IsMatrixLinearLePred76⟩ := Finite.exists_max fun x => O.valuation ((y (x, none, c none) : ℂ) - y' (x, none, c none))
  obtain ⟨U₀, u1, core_arithmetic_eq_lem_20322⟩ := MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.abelian_heights_exists_lem_132 M0 (fun x => O.valuation (y' ((none, x), none, c none) : ℂ) = 1) fun b =>
    (mvpolyPolySuppDef_90 b).imp fun x h => ⟨h.1, by rw [v, le_antisymm (hc none x) (h.2 _), div_self d0]⟩
  refine ⟨(c none, Finset.univ.filter fun x => O.valuation (y' (x, none, c none) : ℂ) = 1, c₁), h_eq_hyp_8952,
    ⟨⟨U₀, u1, fun x h => Finset.mem_filter.2 ⟨Finset.mem_univ _, core_arithmetic_eq_lem_20322 x h⟩⟩,
      fun o => ⟨c o, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [v, top, div_self d0]⟩⟩⟩, fun e => ne ?_,
    fun x => (O.valuation_le_one_iff _).1 ?_, fun x h => (Finset.mem_filter.1 h).2, IsMatrixLinearLePred76, σ, s1, witt_subspace_eq_lem_2272⟩
  · have eq : ∀ x, OptimalSubvarieties.co M T x / OptimalSubvarieties.co M T (none, c none) = OptimalSubvarieties.co M T' x / OptimalSubvarieties.co M T' (none, c none) := fun x => by
      have := IsMatrixLinearLePred76 x
      rw [show y (c₁, none, c none) = _ from e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero, hy.2.2,
        hy'.2.2] at this
      exact this
    have d' := (map_ne_zero _).1 d0
    have d : OptimalSubvarieties.co M T (none, c none) ≠ 0 := fun z => by
      have := eq (none, c none)
      rw [z, div_zero, div_self d'] at this
      exact zero_ne_one this
    funext j
    rw [IsMvpolyPolyCoeffNeZeroPred, IsMvpolyPolyCoeffNeZeroPred, ← div_div_div_cancel_right₀ d', ← eq, ← eq, div_div_div_cancel_right₀ d]
  · rw [v]; exact div_le_one_of_le₀ ((hc x.1 x.2).trans_eq (top _)) zero_le

set_option maxHeartbeats 600000 in
theorem abelian_heights_eq_lem_2720 (ArtinGaloisNs516 : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (h0 : CardStruct) : IsArtinGaloisEqPred170 := by
  intro lw hC h1 artin_galois_eq_lem_6502 matrix_linear_le_lem_378 matrix_eq_zero_lem_168 wt hM _ g
  refine ConvexMeasureNs412.mono (lw g) fun M M0 lw r => ?_
  classical
  obtain ⟨m, I, hI⟩ := abelian_heights_prop_lem_730 g r M
  obtain ⟨C, c, hC⟩ := hC g r M m lw
  obtain ⟨N₀, diag⟩ := abelian_heights_le_lem_568 ArtinGaloisNs516 l g r
  obtain ⟨c', 𝒯, tac_step_4, -⟩ := lw.2.1 g (.inl rfl)
  have coreArithmeticDef_2492 := hM g r M c' 𝒯 tac_step_4
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (MatrixLinearNs1568 g M × Finset (tensorLiouvilleDef_74 g r M) × tensorLiouvilleDef_74 g r M) = n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (tensorLiouvilleDef_74 g r M) = q := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := (PolynomialRingsNs1260.const (M + 1 + N₀)).add ((PolynomialRingsNs1260.const (n + 1)).mul
    (((((PolynomialRingsNs1260.const 2).mul PolynomialRingsNs1260.polynomial_rings_eq_lem_6).mul (PolynomialRingsNs1260.const (n * (m * (q + 6))))).add (PolynomialRingsNs1260.const 2)).pow c))
  refine ⟨2 * e, fun A A2 => ?_⟩
  obtain ⟨a, a2, a1, top⟩ := abelian_heights_le_lem_914 A2
  replace top := top e _ (he a a2)
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * (q + 6))) + 2 = P := ⟨_, rfl⟩
  simp only [hP] at top
  push_cast at top
  have polynomial_rings_lt_lem_158 : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have abelianHeightsDef_260 : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have complexAnalyticDef_38 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have complexAnalyticDef_128 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  obtain ⟨B, hC⟩ := hC P (by omega)
  refine ⟨B, fun 𝔲 T T' k _ y y' hu hy hy' => ?_⟩
  have h_step_hyp_49946 := log_height_le_lem_88 y
  have t0 : 0 ≤ ht y / A := by positivity
  have emp : T' ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T) → ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T')) O ∧
      (IsValExistsPred86 M T' O ∧ ¬ WittSubspaceNs24 M ⊥ T' O) ∧ (T' ∉ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T) ∨ WittSubspaceNs24 M 𝔲 T' O)) (ht y / A + A ^ (2 * e)) :=
    fun h => abelian_heights_eq_lem_2878 (by positivity) fun O ⟨_, p, q⟩ => q.elim (· h) fun ⟨χ, x, _, t⟩ =>
      p.2 ⟨χ, x, fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; simp [injDef_100], t⟩
  by_cases eq : IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T') = IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)
  · obtain ⟨x, hx⟩ := (coreArithmeticDef_2492.off T hy.1).2 none
    obtain ⟨γ, g1, g2⟩ := coreArithmeticDef_2492.sep T hy.1 T' hy'.1 (artin_galois_iff_lem_850 (fun z => hx (congrFun z _)) eq)
    exact ⟨.inr (g2 ▸ diag 𝔲 γ _ (tensor_liouville_eq_lem_816 l g1) (by linarith) T hy.1), .inl (emp ⟨γ, g1, T, matrix_linear_mem_lem_1500 _ hy.1, g2⟩)⟩
  by_cases out : ∃ t, CoreArithmeticNs96 (M := M) 𝔲 (P ^ c) B T T' (.inl t)
  · obtain ⟨t, o⟩ := out
    obtain ⟨nb, 𝔫, n1, -, polynomial_rings_not_lem_24, convexMeasureDef_106, γ, g1, T₁, g2, coreArithmeticDef_2204⟩ := artin_galois_prop_lem_1366 o (by linarith : (P : ℝ) ^ c ≤ A ^ (2 * e))
    refine ⟨.inr nb, or_iff_not_imp_left.2 fun h => ⟨𝔫, n1, convexMeasureDef_106, fun s => h (emp ?_), polynomial_rings_not_lem_24⟩⟩
    have := artin_galois_eq_lem_7948 ArtinGaloisNs516 l (tensor_liouville_eq_lem_816 l g1) 𝔲 hy'.1 (s g2)
    rw [← coreArithmeticDef_2204] at this
    exact ⟨γ⁻¹, inv_mem g1, _, ⟨polynomial_rings_mem_lem_578 ArtinGaloisNs516 l (tensor_liouville_eq_lem_816 l g1) hy'.1, by simpa using neg_mem this.2⟩,
      (matrix_linear_eq_lem_4446 ArtinGaloisNs516 l (tensor_liouville_eq_lem_816 l g1) hy'.1).symm⟩
  obtain ⟨H, hb, hH⟩ := abelian_heights_exists_lem_28 y
  have alg : ∀ x : k, IsAlgebraic ℚ (x : ℂ) := fun x => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  have matrix_linear_mem_lem_1776 : MatrixLinearNs1842.hasDerivDef_8 M ^ (8 * M ^ 2) = 1 := MatrixLinearNs2372.ComplexAnalyticNs108.R.polynomial_rings_ne_zero_lem_82 M0
  have h_ne_zero_hyp_1104 : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ i, ConvexMeasureNs1494 k (ArtinGaloisNs1956 y y' i) ((m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) := by
    rintro ⟨c₀, U, c₁⟩
    by_cases ex : ∃ O, ArtinGaloisNs1956 y y' (c₀, U, c₁) O
    swap
    · exact abelian_heights_eq_lem_2878 (by positivity) (not_exists.1 ex)
    obtain ⟨O₁, v₁, tr, ne, -, un₁, -, σ₁, i₁, s₁⟩ := ex
    obtain ⟨u, hu₁⟩ : ∃ u : tensorLiouvilleDef_74 g r M → k, ∀ x, y (x, none, c₀) = u x := ⟨_, fun _ => rfl⟩
    obtain ⟨u', hu₂⟩ : ∃ u' : tensorLiouvilleDef_74 g r M → k, ∀ x, y' (x, none, c₀) = u' x := ⟨_, fun _ => rfl⟩
    have norm_sum_le_lem_4 : ∀ x, (u x : ℂ) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T x := fun x => hu₁ x ▸ hy.2.2 _
    have h_step_hyp_26254 : ∀ x, (u' x : ℂ) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T' x := fun x => hu₂ x ▸ hy'.2.2 _
    have bu : ∀ x, CoreArithmeticNs2000 H (u x) 1 := fun x => hu₁ x ▸ hb _
    replace s₁ : ∀ x, σ₁ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s₁ _
    have h_eq_hyp_2376 : ∀ x, CoreArithmeticNs2000 H (u' x) 1 := fun x => ⟨(bu x).1, (artin_galois_le_of_card_lem_20 h0 σ₁ (s₁ x)).trans_le (bu x).2⟩
    simp only [hu₁, hu₂] at ne un₁
    have h_eq_hyp_4660 : ∀ x ∈ U, u' x ≠ 0 := fun x h z => by simpa [z] using un₁ x h
    have u0 : ∀ x ∈ U, u x ≠ 0 := fun x h z => h_eq_hyp_4660 x h (by simpa [z] using (s₁ x).symm)
    obtain ⟨x₀, hx₀⟩ := tr.2 none
    have d : OptimalSubvarieties.co M T (none, c₀) ≠ 0 := fun z => u0 _ hx₀ (Subtype.ext ((norm_sum_le_lem_4 _).trans (by rw [F.linear_recurrence_le_lem, z, div_zero]; rfl)))
    have d' : OptimalSubvarieties.co M T' (none, c₀) ≠ 0 := fun z =>
      h_eq_hyp_4660 _ hx₀ (Subtype.ext ((h_step_hyp_26254 _).trans (by rw [F.linear_recurrence_le_lem, z, div_zero]; rfl)))
    have z0 : u c₁ - u' c₁ ≠ 0 := sub_ne_zero.2 ne
    obtain ⟨ξ, yz, h_step_hyp_56290, h_step_hyp_52004, h_step_hyp_28316, log_eventually_fld, h_step_hyp_5724, h_step_hyp_42266, -, core_arithmetic_eq_lem_7230⟩ := hI k (u c₁ - u' c₁) ⟨_, hy.2.1⟩ (∏ x ∈ U, u x)⁻¹
      (∏ x ∈ U, u' x)⁻¹ u u' (fun x => (u x - u' x) / (u c₁ - u' c₁)) fun _ => 0
    have hat : ArtinGaloisNs1958 I c₀ T T' fun i => ξ i :=
      ⟨hy.1, hy'.1, d, d', by simp only [h_step_hyp_56290], fun x => ⟨by simp only [log_eventually_fld, norm_sum_le_lem_4], by simp only [h_step_hyp_5724, h_step_hyp_26254]⟩⟩
    have his : Is I C P ξ (.inl (U, c₁)) := by
      refine ⟨tr, ?_, ?_, by rw [yz, log_eventually_fld, h_step_hyp_5724], fun x => by rw [yz, log_eventually_fld, h_step_hyp_5724, h_step_hyp_42266, mul_div_cancel₀ _ z0]⟩
      · simp only [h_step_hyp_52004, log_eventually_fld]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 u0)
      · simp only [h_step_hyp_28316, h_step_hyp_5724]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 h_eq_hyp_4660)
    have h_step_hyp_60980 : Is I C P (fun i => (ξ i : ℂ)) (.inl (U, c₁)) :=
      ⟨tr, by simpa using congrArg (algebraMap k ℂ) his.2.1, by simpa using congrArg (algebraMap k ℂ) his.2.2.1,
        congrArg (algebraMap k ℂ) his.2.2.2.1, fun x => congrArg (algebraMap k ℂ) (his.2.2.2.2 x)⟩
    have h_step_hyp_6034 : O₁.valuation ((8 * M ^ 2 : ℕ) : ℂ) = 1 := by
      obtain ⟨j, hj⟩ : 8 ∣ M := Dvd.dvd.trans (by norm_num) lw.1
      have le : ∀ x : ℕ, O₁.valuation (x : ℂ) ≤ 1 := fun x => (O₁.valuation_le_one_iff _).2 (natCast_mem O₁ x)
      refine le_antisymm (le _) ?_
      have : O₁.valuation ((M : ℂ) ^ 3) = O₁.valuation ((8 * M ^ 2 : ℕ) : ℂ) * O₁.valuation (j : ℂ) := by
        rw [← map_mul, pow_succ' _ 2]; congr 1; nth_rewrite 1 [hj]; push_cast; ring
      rw [map_pow, v₁, one_pow] at this
      exact this.trans_le (mul_le_of_le_one_right' (le j))
    obtain ⟨μ, mk, -⟩ := artin_galois_eq_lem_6502 g r M lw σ₁ c₀ T hy.1 T' hy'.1 d (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.abelian_heights_eq_of_val_lem_14 i₁ h_step_hyp_6034 matrix_linear_mem_lem_1776) fun x => by rw [← norm_sum_le_lem_4, ← h_step_hyp_26254, s₁]
    have val_fld_1148 : U.card ≤ q + 6 := (hq ▸ Finset.card_le_univ U).trans (Nat.le_add_right _ _)
    refine combinatorics_graph_le_lem_994 ((hC I c₀ _ T T' 𝔲 k ξ hat his (by rwa [yz]) hu (matrix_linear_le_lem_378 g r σ₁ T T' μ 𝔲 mk hu).1).resolve_left
      fun o => out ⟨_, o⟩) ?_ (add_le_add_left (div_le_div_of_nonneg_right (hH m (q + 6) ξ (core_arithmetic_eq_lem_7230 (CoreArithmeticNs2000 H · (q + 6))
        (((bu _).core_arithmetic_prop_lem_12 (h_eq_hyp_2376 _)).mono (by omega)) ((bu c₁).core_arithmetic_ne_lem (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.log_height_eq_zero_lem_30 h_ne_zero_hyp_1104 (Subtype.ext matrix_linear_mem_lem_1776)) _)
        (((bu c₁).sum_prod_mem_of_mvpoly_poly_lem U bu).core_arithmetic_eq_lem_90.mono val_fld_1148) (((bu c₁).sum_prod_mem_of_mvpoly_poly_lem U h_eq_hyp_2376).core_arithmetic_eq_lem_90.mono val_fld_1148) (fun x => (bu x).mono (by omega))
        (fun x => (h_eq_hyp_2376 x).mono (by omega)) (fun x => (((bu x).core_arithmetic_prop_lem_12 (h_eq_hyp_2376 x)).core_arithmetic_eq_lem_300 ((bu _).core_arithmetic_prop_lem_12 (h_eq_hyp_2376 _))).mono (by omega))
        fun _ => (bu c₁).core_arithmetic_ne_lem Height.logHeight₁_zero _)) (Nat.cast_nonneg _)) _)
    rintro O ⟨h_eq_hyp_8952, -, -, m', matrix_linear_exists_of_matrix_lem_28, IsMatrixLinearLePred76, σ, polynomial_rings_eq_lem_5384, s⟩
    simp only [hu₁, hu₂] at m' matrix_linear_exists_of_matrix_lem_28 IsMatrixLinearLePred76
    replace s : ∀ x, σ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s _
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => abelian_heights_mem_lem_48 polynomial_rings_eq_lem_5384 (alg _) (s x ▸ m' x)
    have lt : ∀ x, O.valuation ((u x : ℂ) - u' x) < 1 := fun x => by
      rw [Valuation.map_sub_swap, ← s]; exact polynomial_rings_eq_lem_5384 _ (alg _) (mem x)
    have un : ∀ x ∈ U, O.valuation (u x : ℂ) = 1 := fun x h => by
      rw [← sub_add_cancel (u x : ℂ) (u' x), Valuation.map_add_eq_of_lt_right _ (by rw [matrix_linear_exists_of_matrix_lem_28 x h]; exact lt x), matrix_linear_exists_of_matrix_lem_28 x h]
    have wittSubspaceDef_1018 : ∀ i, (ξ i : ℂ) ∈ O := by
      refine core_arithmetic_eq_lem_7230 (fun x => (x : ℂ) ∈ O) (sub_mem (mem _) (m' _))
        ((O.valuation_le_one_iff _).1 (MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548.val_eq_lem_260 O h_ne_zero_hyp_1104 matrix_linear_mem_lem_1776).le) ?_ ?_ mem m' (fun x => ?_) fun _ => zero_mem O
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one un]
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one matrix_linear_exists_of_matrix_lem_28]
      · rw [← O.valuation_le_one_iff]; simpa using div_le_one_of_le₀ (IsMatrixLinearLePred76 x) zero_le
    refine ⟨wittSubspaceDef_1018, by rw [yz]; exact lt c₁, fun O' e p j pp MatrixLinearNs2128 _ vp => ?_⟩
    obtain ⟨σ', h_step_hyp_43948, hσ'⟩ := matrix_eq_zero_lem_168 k O O' σ e.symm polynomial_rings_eq_lem_5384
    refine h1 g r M m lw I c₀ _ T T' _ C P 𝔲 (p ^ j) O' σ' hat h_step_hyp_60980 (fun i => alg _) hu
      (pp.odd_of_ne_two (by omega)).pow (by rw [map_mul, val_eq_lem_190 e h_eq_hyp_8952, Nat.cast_pow, map_pow, vp, one_pow, one_mul])
      (fun i => ?_) h_step_hyp_43948 fun x => ?_
    · have : ξ i ∈ O.comap (algebraMap k ℂ) := wittSubspaceDef_1018 i
      rwa [← e] at this
    · simp only [log_eventually_fld, h_step_hyp_5724]
      exact (hσ' _ (u x).2 (s x ▸ (u' x).2)).trans (s x)
  have main : ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T')) O ∧ IsValExistsPred86 M T' O ∧ ¬ WittSubspaceNs24 M ⊥ T' O)
      (ht y / A + A ^ (2 * e)) := by
    refine combinatorics_graph_le_lem_994 ((wt k).1 _ Finset.univ (fun o : Option _ => o.elim (fun O => O.valuation (M : ℂ) < 1) (ArtinGaloisNs1956 y y'))
      (fun o => o.elim (Real.log M) fun _ => (m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) _ ?_ fun O _ h => ?_)
      (fun _ h => h) ?_
    · rintro (_ | i) -
      exacts [(wt k).2.1 M M0, cls i]
    · rcases ((O.valuation_le_one_iff _).2 (natCast_mem O M)).eq_or_lt with v | v
      · obtain ⟨i, hi⟩ := abelian_heights_exists_of_val_lem M0 hy hy' ((coreArithmeticDef_2492.off T' hy'.1).2 none) eq v h.1 h.2.1 h.2.2
        exact ⟨some i, Finset.mem_univ _, hi⟩
      · exact ⟨none, Finset.mem_univ _, v⟩
    · simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
      have := abelian_heights_le_lem_802 (n := n) (w := m * (q + 6)) (P := P) h_step_hyp_49946 A2 a1 (by omega)
      have := Real.log_le_self complexAnalyticDef_38
      linarith
  exact ⟨.inl main, .inl (combinatorics_graph_le_lem_994 main (fun _ h => ⟨h.1, h.2.1⟩) le_rfl)⟩
end OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs678
