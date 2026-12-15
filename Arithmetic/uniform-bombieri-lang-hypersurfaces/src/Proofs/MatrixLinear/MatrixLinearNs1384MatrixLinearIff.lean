import Proofs.ArtinGalois.UniformBoundsCoeffStruct6

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformBounds.MatrixLinearNs1384
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set MvPowerSeries
variable {k K σ σ' ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype ι]
  {z : σ → K} {D : σ → Derivation k K K} {z' : σ' → K} {D' : σ' → Derivation k K K} {m : ℕ} {g : K}

theorem matrix_linear_iff_lem_834 : g ∈ CombinatoricsGraphNs470 D m ↔ ∀ O, MatrixLinearRingNs4 k O → ArtinGaloisNs1958 D O m g 1 := submodule_iff_lem_30
theorem matrix_det_iff_lem_6 (D : σ → Derivation k K K) (e : σ' ≃ σ) (u : σ → K) : IsDerivExistsPred14 (D ∘ e) (u ∘ e) = IsDerivExistsPred14 D u :=
  Matrix.det_submatrix_equiv_self e (Matrix.of fun a b => D a (u b))
theorem matrix_linear_iff_lem_538 (D : σ → Derivation k K K) (e : σ' ≃ σ) {O : ValuationSubring K} {γ : O.ValueGroup} :
    ArtinGaloisNs1958 (D ∘ e) O m g γ ↔ ArtinGaloisNs1958 D O m g γ :=
  ⟨fun ⟨u, p, q⟩ => ⟨u ∘ e.symm, fun _ => p _, by
      have : (u ∘ e.symm) ∘ e = u := funext fun i => congrArg u (e.symm_apply_apply i)
      rwa [← matrix_det_iff_lem_6 D e, this]⟩,
    fun ⟨u, p, q⟩ => ⟨u ∘ e, fun _ => p _, by rwa [matrix_det_iff_lem_6]⟩⟩
theorem matrix_linear_eq_lem_3746 (h : ArtinGaloisNs1316 z D) (e : σ' ≃ σ) : ArtinGaloisNs1316 (z ∘ e) (D ∘ e) :=
  ⟨h.fg, h.tb.comp_equiv e, fun a b => (h.dual (e a) (e b)).trans (by simp)⟩
theorem matrix_linear_nonempty_lem_8 {α β : Type} {x : α → K} {y : β → K} (a : IsTranscendenceBasis k x) (b : IsTranscendenceBasis k y) :
    Nonempty (α ≃ β) := Cardinal.eq.1 (a.cardinalMk_eq_trdeg.trans b.cardinalMk_eq_trdeg.symm)
theorem matrix_linear_eq_lem_6478 {S T : IntermediateField k K} (h : S ≤ T) (a : Algebra.IsAlgebraic S K) : Algebra.IsAlgebraic T K := by
  let := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower S T K := .of_algebraMap_eq' rfl
  exact Algebra.IsAlgebraic.tower_top (K := S) T
theorem matrix_linear_iff_lem_1250 {x : ι → K} : ArtinGaloisNs636 D m (fun O => (ht x O)⁻¹) g ↔ g ∈ CombinatoricsGraphNs470 D m ∧ ∀ i, x i * g ∈ CombinatoricsGraphNs470 D m := by
  simp only [matrix_linear_iff_lem_834]
  refine ⟨fun h => ⟨fun O o => (h O o).mono (inv_le_one_of_one_le₀ (artin_galois_le_lem_100 _ _)), fun i O o => (h O o).smul
    ((mul_inv_le_iff₀ (val_le_lem_114 _ _)).2 (by rw [one_mul]; exact val_le_lem_190 x O i))⟩, fun h O o => ?_⟩
  obtain ⟨β, hβ, matrix_linear_eq_lem_4104, e⟩ := val_exists_lem_122 x O
  have a : ArtinGaloisNs1958 D O m (β * g) 1 := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [one_mul]; exact h.1 O o
    · exact h.2 i O o
  have := a.smul (g' := β⁻¹) (γ' := (ht x O)⁻¹) (by rw [map_inv₀, e, mul_one])
  rwa [inv_mul_cancel_left₀ matrix_linear_eq_lem_4104] at this
theorem artin_galois_mem_lem_730 {F : Type} [Field F] [Algebra k F] [Algebra F K] (τ : F →ₐ[k] MvPowerSeries σ F) {U : Set K} (u : ι → K)
    (c : ι → F) (h : range u ⊆ U) : coeffSumDef_2 τ u c ∈ CoreArithmeticStepNs2 τ U :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, (range_comp_subset_range _ _).trans h,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
theorem sum_prod_eq_lem_54 (τ : K →ₐ[k] MvPowerSeries σ K) (y : σ → K) (h : ∀ i, τ (y i) = C (y i) + X i) (g : K) :
    coeffSumDef_2 τ (fun p : σ → Bool => ∏ i, cond (p i) g (-(y i * g))) (fun p => ∏ i, cond (p i) (y i) 1) =
      monomial (∑ i, Finsupp.single i 1) (∏ _i : σ, g) := by
  have e : ∀ i, ∑ t : Bool, C (cond t g (-(y i * g))) * MvPowerSeries.map (algebraMap K K) (τ (cond t (y i) 1)) =
      monomial (Finsupp.single i 1) g := fun i => by
    have : (monomial (Finsupp.single i 1) g : MvPowerSeries σ K) = C g * X i := by
      rw [X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
    rw [this, Fintype.sum_bool, Bool.cond_true, Bool.cond_true, Bool.cond_false, Bool.cond_false, h, _root_.map_one, _root_.map_one,
      _root_.map_add, map_C, map_X, _root_.map_neg, _root_.map_mul]
    change C g * (C (y i) + X i) + _ = _
    ring
  rw [← prod_monomial, ← Finset.prod_congr rfl fun i _ => e i, Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [coeffSumDef_2, _root_.map_prod, Finset.prod_mul_distrib]
variable [CharZero k]
theorem polynomial_rings_prop_of_matrix_det_lem_6 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (h : ArtinGaloisNs1316 z D) (h' : ArtinGaloisNs1316 z' D') :
    ∃ c ≠ 0, ∀ (O : ValuationSubring K) m g γ, ArtinGaloisNs1958 D O m g γ ↔ ArtinGaloisNs1958 D' O m (c ^ m * g) γ := by
  obtain ⟨e⟩ := matrix_linear_nonempty_lem_8 h.tb h'.tb
  obtain ⟨c, c0, hc⟩ : ∃ c ≠ 0, ∀ u, IsDerivExistsPred14 (D' ∘ e) u = c * IsDerivExistsPred14 D u :=
    have := (matrixLinearDef_1116 k K h.fg σ z h.tb).2 _ _ (matrix_linear_eq_lem_3746 h' e)
    ⟨_, this.1, this.2 D h⟩
  refine ⟨c, c0, fun O m g γ => ?_⟩
  rw [← matrix_linear_iff_lem_538 D' e]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [hc u, _root_.map_mul, _root_.map_mul, _root_.map_pow, mul_pow, mul_left_comm]
  exact (mul_le_mul_iff_right₀ (pow_pos (O.valuation.pos_iff.2 c0) m)).symm
theorem matrix_linear_exists_lem_1156 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (f : ArtinGaloisNs1316 z D) : ConvexMeasureSitesNs k K m ↔
    ∃ y : σ → K, IsTranscendenceBasis k y ∧ ∃ g ≠ 0, g ∈ CombinatoricsGraphNs470 D m ∧ ∀ i, y i * g ∈ CombinatoricsGraphNs470 D m := by
  constructor
  · rintro ⟨σ', _, _, z', D', f', g, matrixLinearDef_936, h⟩
    obtain ⟨c, c0, hc⟩ := polynomial_rings_prop_of_matrix_det_lem_6 matrixLinearDef_1116 f' f
    obtain ⟨e⟩ := matrix_linear_nonempty_lem_8 f.tb f'.tb
    have := matrix_linear_iff_lem_1250.1 (show ArtinGaloisNs636 D m (fun O => (ht z' O)⁻¹) (c ^ m * g) from fun O o => (hc O m g _).1 (h O o))
    exact ⟨z' ∘ e, f'.tb.comp_equiv e, c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) matrixLinearDef_936, this.1, fun i => this.2 _⟩
  · rintro ⟨y, tb, g, matrixLinearDef_936, h⟩
    obtain ⟨D', f', -⟩ := (matrixLinearDef_1116 k K f.fg σ y tb).1
    obtain ⟨c, c0, hc⟩ := polynomial_rings_prop_of_matrix_det_lem_6 matrixLinearDef_1116 f f'
    exact ⟨σ, _, _, y, D', f', c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) matrixLinearDef_936, fun O o => (hc O m g _).1 (matrix_linear_iff_lem_1250.2 h O o)⟩

theorem matrix_linear_eq_lem_10882 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (fin : UniformBounds.IsMvpolyPolyMatrixEventuallyPred) (matrix_linear_mem_of_mvpoly_poly_lem_134 : UniformBounds.IsFinrankExistsPred134) (sumDef_528 : UniformBounds.IsSumIffPred26) : UniformBounds.IsCardAbsIffPred8 := by
  intro k K _ _ _ _ fg σ _ _ z D f m
  refine ⟨?_, fun m' => mul_le.2 fun a ha b hb => matrix_linear_iff_lem_834.2 fun O o => ?_, fun σ' _ _ z' D' f' => ?_, ⟨fun h => ?_, fun ⟨h, al⟩ => ?_⟩,
    fun h => ⟨fun j ideal_zmod_eventually_lem => ?_, ?_⟩, fun gt => ?_⟩
  · obtain ⟨δ, d0, c, n, μ, h⟩ := fin k K fg σ z D f σ z
    have w : (span k {(δ ^ (m + 0 + 1))⁻¹} * (span k (insert 1 (range z)) ^ (c * (m + 0 + 1)) * coreArithmeticDef_62 k μ)).FG :=
      (fg_span_singleton _).mul (((fg_span ((finite_range z).insert 1)).pow _).mul (artin_galois_eq_lem_3712 μ))
    have := (fg_iff_finiteDimensional _).1 w
    refine (fg_iff_finiteDimensional _).2 (finiteDimensional_of_le (S₂ := span k {(δ ^ (m + 0 + 1))⁻¹} *
      (span k (insert 1 (range z)) ^ (c * (m + 0 + 1)) * coreArithmeticDef_62 k μ)) fun g hg => ?_)
    have := Submodule.mul_mem_mul (mem_span_singleton_self (R := k) (δ ^ (m + 0 + 1))⁻¹)
      (h m 0 g fun O o => (matrix_linear_iff_lem_834.1 hg O o).mono (pow_zero _).ge)
    rwa [inv_mul_cancel_left₀ (pow_ne_zero _ d0)] at this
  · exact ((matrix_linear_iff_lem_834.1 ha O o).mul (matrix_linear_iff_lem_834.1 hb O o)).mono (mul_one _).le
  · obtain ⟨c, c0, hc⟩ := polynomial_rings_prop_of_matrix_det_lem_6 matrixLinearDef_1116 f f'
    exact ⟨c, c0, fun m g => by simp only [matrix_linear_iff_lem_834, hc]⟩
  · obtain ⟨y, tb, g, matrixLinearDef_936, h1, h2⟩ := (matrix_linear_exists_lem_1156 matrixLinearDef_1116 f).1 h
    refine ⟨(Submodule.ne_bot_iff _).2 ⟨g, h1, matrixLinearDef_936⟩, matrix_linear_eq_lem_6478 (adjoin.mono k _ _ ?_) tb.isAlgebraic_field⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨_, h2 i, g, h1, (mul_div_cancel_right₀ _ matrixLinearDef_936).symm⟩
  · obtain ⟨g, h1, matrixLinearDef_936⟩ := (Submodule.ne_bot_iff _).1 h
    have q : ∀ a ∈ CombinatoricsGraphNs470 D m, a / g ∈ adjoin k {a | a * g ∈ CombinatoricsGraphNs470 D m} := fun a ha =>
      subset_adjoin k _ (show a / g * g ∈ CombinatoricsGraphNs470 D m by rwa [div_mul_cancel₀ _ matrixLinearDef_936])
    have a2 : Algebra.IsAlgebraic (adjoin k {a | a * g ∈ CombinatoricsGraphNs470 D m}) K := matrix_linear_eq_lem_6478 (adjoin_le_iff.2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← div_div_div_cancel_right₀ matrixLinearDef_936]
      exact div_mem (q a ha) (q b hb))) al
    have := isAlgebraic_adjoin_iff_top.1 a2
    obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := k) {a | a * g ∈ CombinatoricsGraphNs470 D m}
    obtain ⟨e⟩ := matrix_linear_nonempty_lem_8 f.tb t2
    exact (matrix_linear_exists_lem_1156 matrixLinearDef_1116 f).2 ⟨_, t2.comp_equiv e, g, matrixLinearDef_936, h1, fun i => t1 (e i).2⟩
  · obtain ⟨σ', _, _, z', D', f', g, matrixLinearDef_936, h⟩ := h
    exact ⟨σ', _, _, z', D', f', g ^ j, pow_ne_zero _ matrixLinearDef_936, fun O o => ((h O o).pow j).mono
      (pow_le_of_le_one zero_le (inv_le_one_of_one_le₀ (artin_galois_le_lem_100 _ _)) ideal_zmod_eventually_lem.ne')⟩
  · obtain ⟨y, tb, g, matrixLinearDef_936, h1, h2⟩ := (matrix_linear_exists_lem_1156 matrixLinearDef_1116 f).1 h
    obtain ⟨D', f', -⟩ := (matrixLinearDef_1116 k K f.fg σ y tb).1
    obtain ⟨⟨τ, T⟩, hτ⟩ := sumDef_528.1 k K fg σ y D' f'
    refine ⟨σ, inferInstance, inferInstance, y, D', τ, fun _ => 1, ∑ i, Finsupp.single i 1, T, fun i => ⟨one_pos, ?_⟩,
      monomial (∑ i, Finsupp.single i 1) (∏ _i : σ, g), ?_, ?_, fun γ' n1 polynomial_rings_not_lem_24 => (polynomial_rings_not_lem_24 (coeff_monomial_ne n1 _)).elim⟩
    · simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
    · rw [← sum_prod_eq_lem_54 τ y (hτ τ T) g]
      refine artin_galois_mem_lem_730 τ _ _ ?_
      rintro _ ⟨p, rfl⟩
      refine matrix_linear_iff_lem_834.2 fun O o => ?_
      have := sum_prod_mem_lem_148 (D := D) (O := O) Finset.univ (m := fun _ : σ => m) (g := fun i => cond (p i) g (-(y i * g)))
        (γ := fun _ => 1) fun i _ => by
          cases p i
          · exact matrix_linear_iff_lem_834.1 (neg_mem (h2 i)) O o
          · exact matrix_linear_iff_lem_834.1 h1 O o
      rwa [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.prod_const_one] at this
    · rw [coeff_monomial_same]
      exact Finset.prod_ne_zero_iff.2 fun _ _ => matrixLinearDef_936
  · obtain ⟨S, hS⟩ := f.fg
    obtain ⟨m, m0, g, matrixLinearDef_936, h⟩ := (matrix_linear_mem_of_mvpoly_poly_lem_134 k K fg σ z D f S Subtype.val).1 gt
    obtain ⟨h1, h2⟩ := matrix_linear_iff_lem_1250.1 h
    refine ⟨m, m0, (Submodule.ne_bot_iff _).2 ⟨g, h1, matrixLinearDef_936⟩, top_le_iff.1 (hS.ge.trans (adjoin.mono k _ _ fun a ha => ?_))⟩
    exact ⟨_, h2 ⟨a, ha⟩, g, h1, (mul_div_cancel_right₀ _ matrixLinearDef_936).symm⟩

end UniformBounds.MatrixLinearNs1384
