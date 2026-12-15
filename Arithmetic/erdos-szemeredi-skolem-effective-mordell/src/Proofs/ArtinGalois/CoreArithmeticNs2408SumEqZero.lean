module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Filter Dual

variable {F E Ω Ω' : Type} [Field F] [Field E] [Field Ω] [Field Ω'] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 E]
  [Algebra ArtinGaloisStruct462 Ω] [Algebra ArtinGaloisStruct462 Ω']

private theorem sum_eq_zero_of_lin_indep_lem_6 {a : F →ₐ[ArtinGaloisStruct462] Ω} {b : E →ₐ[ArtinGaloisStruct462] Ω} : PolynomialRingsNs102 a b ↔ ∀ (n : ℕ) (x : Fin n → F),
    LinearIndependent ArtinGaloisStruct462 x → ∀ y : Fin n → E, ∑ i, b (y i) * a (x i) = 0 → ∀ i, y i = 0 :=
  forall₃_congr fun _ _ _ => letI := (b : E →+* Ω).toAlgebra; Fintype.linearIndependent_iff

private theorem artin_galois_prop_lem_1160 {F' E' : Type} [Field F'] [Field E'] [Algebra ArtinGaloisStruct462 F'] [Algebra ArtinGaloisStruct462 E']
    {a : F →ₐ[ArtinGaloisStruct462] Ω} {b : E →ₐ[ArtinGaloisStruct462] Ω} (h : PolynomialRingsNs102 a b) (k : F' →ₐ[ArtinGaloisStruct462] F) (k' : E' →ₐ[ArtinGaloisStruct462] E) :
    PolynomialRingsNs102 (a.comp k) (b.comp k') := by
  refine sum_eq_zero_of_lin_indep_lem_6.2 fun n x hx y e i => ?_
  have := sum_eq_zero_of_lin_indep_lem_6.1 h n (k ∘ x) (hx.map' k.toLinearMap (LinearMap.ker_eq_bot.2 k.injective)) (k' ∘ y)
    (by simpa using e) i
  simpa using this

private theorem artin_galois_prop_lem_16 {a : F →ₐ[ArtinGaloisStruct462] Ω} {b : E →ₐ[ArtinGaloisStruct462] Ω} (l : Ω →ₐ[ArtinGaloisStruct462] Ω')
    (h : PolynomialRingsNs102 (l.comp a) (l.comp b)) : PolynomialRingsNs102 a b :=
  sum_eq_zero_of_lin_indep_lem_6.2 fun n x hx y e => sum_eq_zero_of_lin_indep_lem_6.1 h n x hx y (by simpa using congrArg l e)

private theorem artin_galois_prop_lem_224 [Algebra ArtinGaloisStruct462 ℂ] {ev : Bool → E →ₐ[ArtinGaloisStruct462] ℂ}
    (h : PolynomialRingsNs88 (E := fun _ => E) ev) : PolynomialRingsNs102 (ev false) (ev true) := by
  refine sum_eq_zero_of_lin_indep_lem_6.2 fun n x hx y e i => ?_
  have mem : ∀ c, ev true c ∈ IntermediateField.adjoin ArtinGaloisStruct462 (⋃ (j' : Bool) (_ : j' ≠ false), Set.range (ev j')) :=
    fun c => IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨true, by decide, c, rfl⟩)
  have h0 := Fintype.linearIndependent_iff.1 (h false n x hx) (fun i => ⟨ev true (y i), mem _⟩)
    (by simpa [Algebra.smul_def] using e) i
  have h1 : ev true (y i) = 0 := congrArg Subtype.val h0
  simpa using h1

private theorem core_arithmetic_eq_lem_25434 {K L : Type} [Field K] [Field L] [Algebra K L] {a : K →+* ArtinGaloisStruct462} {ψ : L →+* F}
    (h : SchemesCurvesNs520 a ψ) {b c : F →ₐ[ArtinGaloisStruct462] Ω} (e : (b : F →+* Ω).comp ψ = (c : F →+* Ω).comp ψ) : b = c := by
  refine AlgHom.coe_ringHom_injective (RingHom.eq_of_eqOn_of_field_closure_eq_top h.2.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact (b.commutes x).trans (c.commutes x).symm
  · exact RingHom.congr_fun e x

private theorem artin_galois_eq_lem_4922 [Algebra ArtinGaloisStruct462 ℂ] (S : Set ℂ) :
    IntermediateField.adjoin ArtinGaloisStruct462 (((↑) : IntermediateField.adjoin ArtinGaloisStruct462 S → ℂ) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective (IntermediateField.adjoin ArtinGaloisStruct462 S)
  have h_step_hyp_6472 : ((↑) : IntermediateField.adjoin ArtinGaloisStruct462 S → ℂ) '' (((↑) : IntermediateField.adjoin ArtinGaloisStruct462 S → ℂ) ⁻¹' S) =
      S := by
    ext c
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact hφ
    · intro hc
      exact ⟨⟨c, IntermediateField.subset_adjoin _ _ hc⟩, hc, rfl⟩
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, h_step_hyp_6472]

private def wittSubspaceDef_454 (g : ℕ) : (Bool → Fin g → ℂ) ≃ₜ (Bool → Fin g → ℂ) where
  toFun v b := bif b then v true else v false + v true
  invFun v b := bif b then v true else v false - v true
  left_inv v := funext fun b => by cases b <;> simp
  right_inv v := funext fun b => by cases b <;> simp
  continuous_toFun := continuous_pi fun b => by
    cases b
    · exact (continuous_apply false).add (continuous_apply true)
    · exact continuous_apply true
  continuous_invFun := continuous_pi fun b => by
    cases b
    · exact (continuous_apply false).sub (continuous_apply true)
    · exact continuous_apply true

attribute [local irreducible] IsArtinGaloisPropPred76 AbelianVariety.schemesCurvesDef_530 in
public theorem artin_galois_eq_lem_7000 : IsCoreArithmeticEqPred498 := by
  intro hF h_prod_le_hyp_18 hPL h_ideal_hyp_96 _ g M hM τ hEven hAlg E _ _ x hx K F _ _ _ _ A a u ψ j hg hB
  have h_eq_hyp_8870 := hF.core_arithmetic_eq_lem_23196
  obtain ⟨h_closed_hyp_24, h_step_hyp_26470⟩ := hF.generic g M hM τ hEven hAlg E x hx
  haveI : Countable E := h_closed_hyp_24
  haveI : Countable F := Function.Injective.countable (j : F →+* E).injective
  have polynomial_rings_eq_lem_148 := hB.closure
  have up : ∀ {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (b : F →ₐ[ArtinGaloisStruct462] Ω),
      ((b : F →+* Ω).comp ψ).comp (algebraMap K _) = (algebraMap ArtinGaloisStruct462 Ω).comp a := fun b => by
    rw [RingHom.comp_assoc, polynomial_rings_eq_lem_148.1, ← RingHom.comp_assoc, b.comp_algebraMap]
  have base : ∀ {Ω Ω' : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [Field Ω'] [Algebra ArtinGaloisStruct462 Ω'] (l : Ω →ₐ[ArtinGaloisStruct462] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap ArtinGaloisStruct462 Ω).comp a) = (algebraMap ArtinGaloisStruct462 Ω').comp a := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  choose pt matrix_linear_exists_lem_288 uniq using fun (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (b : F →ₐ[ArtinGaloisStruct462] Ω) => (hPL K Ω A _).1 _ (up b)
  have map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [Field Ω'] [Algebra ArtinGaloisStruct462 Ω'] (l : Ω →ₐ[ArtinGaloisStruct462] Ω')
      (b : F →ₐ[ArtinGaloisStruct462] Ω), A.schemesCurvesDef_530 (l : Ω →+* Ω') (base l) (pt Ω b) = pt Ω' (l.comp b) := fun l b =>
    uniq _ _ _ (((hPL K _ A _).2.2.2 _ _ _ (base l)).2 _ _ (matrix_linear_exists_lem_288 _ b))
  have inj : ∀ {Ω Ω' : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [Field Ω'] [Algebra ArtinGaloisStruct462 Ω'] (l : Ω →ₐ[ArtinGaloisStruct462] Ω'),
      Function.Injective (A.schemesCurvesDef_530 (l : Ω →+* Ω') (base l)) := fun l => ((hPL K _ A _).2.2.2 _ _ _ (base l)).1
  have h_step_hyp_3582 : ∀ {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (b c : F →ₐ[ArtinGaloisStruct462] Ω), pt Ω b = pt Ω c → b = c :=
    fun b c e => core_arithmetic_eq_lem_25434 polynomial_rings_eq_lem_148 (((hPL K _ A _).2.1 _ _ (matrix_linear_exists_lem_288 _ c)).2 _ (by have := matrix_linear_exists_lem_288 _ b; rwa [e] at this))
  have val : ∀ z (ev : E →ₐ[ArtinGaloisStruct462] ℂ), CombinatoricsGraphAnalyticNs τ x z ev → u z = pt ℂ (ev.comp j) := fun z ev core_arithmetic_eq_lem_15176 =>
    uniq _ _ _ (hB.point z ev core_arithmetic_eq_lem_15176)
  have h_step_hyp_56804 : ∀ (σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ) (b : F →ₐ[ArtinGaloisStruct462] ℂ), (∀ y, σ (b y) = b y) →
      A.schemesCurvesDef_530 ((σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ)) (pt ℂ b) = pt ℂ b := fun σ b h => by
    rw [map, show (σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ).comp b = b from AlgHom.ext h]
  have h_step_hyp_6866 : ∀ (σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ) (b : F →ₐ[ArtinGaloisStruct462] ℂ),
      A.schemesCurvesDef_530 ((σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ)) (pt ℂ b) = pt ℂ b →
        ∀ y, σ (b y) = b y := fun σ b h y => by
    rw [map] at h
    exact DFunLike.congr_fun (h_step_hyp_3582 _ _ h) y
  have h_eq_hyp_5626 : ∀ᶠ z in residual (Fin g → ℂ), ∃ ev : E →ₐ[ArtinGaloisStruct462] ℂ, CombinatoricsGraphAnalyticNs τ x z ev := by
    rw [← (Homeomorph.funUnique Unit (Fin g → ℂ)).residual_map_eq]
    exact Filter.eventually_map.2 ((h_step_hyp_26470 Unit).mono fun z ⟨ev, core_arithmetic_eq_lem_15176, _⟩ => ⟨ev (), core_arithmetic_eq_lem_15176 ()⟩)
  refine ⟨?_, ?_⟩
  ·
    have h_eventually_hyp_76 : ∀ᶠ z in residual (Bool → Fin g → ℂ), ∃ ev : Bool → E →ₐ[ArtinGaloisStruct462] ℂ,
        (∀ b, CombinatoricsGraphAnalyticNs τ x (wittSubspaceDef_454 g z b) (ev b)) ∧ PolynomialRingsNs88 (E := fun _ => E) ev := by
      have h := h_step_hyp_26470 Bool
      rw [← (wittSubspaceDef_454 g).residual_map_eq] at h
      exact Filter.eventually_map.1 h
    obtain ⟨z, ⟨ev, core_arithmetic_eq_lem_15176, hi⟩, ⟨matrix_linear_ne_zero_of_mvpoly_poly_lem_16, hv', hi'⟩⟩ := (dense_of_mem_residual ((h_step_hyp_26470 Bool).and h_eventually_hyp_76)).nonempty
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : matrix_linear_ne_zero_of_mvpoly_poly_lem_16 true = ev true :=
      (hF.core_arithmetic_eq_lem_6184 g M hM τ hEven hAlg E x hx (z true) (ev true) (core_arithmetic_eq_lem_15176 true)).1 _ (hv' true)
    set e₁ : F →ₐ[ArtinGaloisStruct462] ℂ := (ev false).comp j
    set e₂ : F →ₐ[ArtinGaloisStruct462] ℂ := (ev true).comp j
    set e₃ : F →ₐ[ArtinGaloisStruct462] ℂ := (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 false).comp j
    have d₁₂ : PolynomialRingsNs102 e₁ e₂ := artin_galois_prop_lem_1160 (artin_galois_prop_lem_224 hi) j j
    have d₃₂ : PolynomialRingsNs102 e₃ e₂ := by
      have := artin_galois_prop_lem_1160 (artin_galois_prop_lem_224 hi') j j
      rwa [matrix_linear_eq_of_mvpoly_poly_lem_12] at this
    have u₁ : u (z false) = pt ℂ e₁ := val _ _ (core_arithmetic_eq_lem_15176 false)
    have tensorLiouvilleDef_56 : u (z true) = pt ℂ e₂ := val _ _ (core_arithmetic_eq_lem_15176 true)
    have u₃ : u (z false + z true) = pt ℂ e₃ := val _ _ (hv' false)
    set S : Set ℂ := Set.range e₁ ∪ Set.range e₂
    set Φ : IntermediateField ArtinGaloisStruct462 ℂ := IntermediateField.adjoin ArtinGaloisStruct462 S
    have m₁ : ∀ y, e₁ y ∈ Φ := fun y => IntermediateField.subset_adjoin _ _ (Or.inl ⟨y, rfl⟩)
    have m₂ : ∀ y, e₂ y ∈ Φ := fun y => IntermediateField.subset_adjoin _ _ (Or.inr ⟨y, rfl⟩)
    haveI : Countable Φ := by
      haveI : Countable ArtinGaloisStruct462 := Cardinal.mk_le_aleph0_iff.1
        ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ ArtinGaloisStruct462).trans (sup_le Cardinal.mk_le_aleph0 le_rfl))
      haveI : Countable S := ((Set.countable_range e₁).union (Set.countable_range e₂)).to_subtype
      exact Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ArtinGaloisStruct462 S).trans
        (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
    have m₃ : ∀ y, e₃ y ∈ Φ := fun y => by
      obtain ⟨φ, hφ⟩ := (h_eq_hyp_8870 Φ Φ.val).1 (e₃ y) fun σ hσ => by
        have f₁ := h_step_hyp_56804 σ e₁ fun y => hσ ⟨_, m₁ y⟩
        have f₂ := h_step_hyp_56804 σ e₂ fun y => hσ ⟨_, m₂ y⟩
        rw [← u₁] at f₁
        rw [← tensorLiouvilleDef_56] at f₂
        have f₃ : A.schemesCurvesDef_530 ((σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ)) (pt ℂ e₃) = pt ℂ e₃ := by
          rw [← u₃, map_add, map_add, f₁, f₂]
        exact h_step_hyp_6866 σ e₃ f₃ y
      rw [← hφ]
      exact φ.2
    let i₁ : F →ₐ[ArtinGaloisStruct462] Φ := e₁.codRestrict Φ.toSubalgebra m₁
    let i₂ : F →ₐ[ArtinGaloisStruct462] Φ := e₂.codRestrict Φ.toSubalgebra m₂
    let μ : F →ₐ[ArtinGaloisStruct462] Φ := e₃.codRestrict Φ.toSubalgebra m₃
    have c₁ : Φ.val.comp i₁ = e₁ := AlgHom.ext fun _ => rfl
    have c₂ : Φ.val.comp i₂ = e₂ := AlgHom.ext fun _ => rfl
    have c₃ : Φ.val.comp μ = e₃ := AlgHom.ext fun _ => rfl
    have top : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range i₁ ∪ Set.range i₂) = ⊤ := by
      refine eq_top_iff.2 ((artin_galois_eq_lem_4922 S).symm.le.trans (IntermediateField.adjoin.mono _ _ _ ?_))
      rintro φ (⟨y, hy⟩ | ⟨y, hy⟩)
      · exact Or.inl ⟨y, Subtype.ext hy⟩
      · exact Or.inr ⟨y, Subtype.ext hy⟩
    have det_deriv_ne_zero_lem : PolynomialRingsNs102 i₁ i₂ := artin_galois_prop_lem_16 Φ.val (by rw [c₁, c₂]; exact d₁₂)
    have mvpoly_poly_tot_deg_le_lem_206 : IsArtinGaloisPropPred150 i₁ i₂ := (((h_prod_le_hyp_18 F F).2 Φ i₁ i₂).2.1).2 ⟨det_deriv_ne_zero_lem, top⟩
    have h_step_hyp_1354 : PolynomialRingsNs102 μ i₂ := artin_galois_prop_lem_16 Φ.val (by rw [c₃, c₂]; exact d₃₂)
    have hsum : pt Φ i₁ + pt Φ i₂ = pt Φ μ := inj Φ.val (by
      rw [map_add, map, map, map, c₁, c₂, c₃, ← u₁, ← tensorLiouvilleDef_56, ← u₃, map_add])
    obtain ⟨Ψ, _, _, k₁, k₂, φ', x', hk, hsr⟩ := h_ideal_hyp_96 g M hM τ hEven hAlg E x hx hg
    obtain ⟨b⟩ := hB.back
    have IsHasSumEqPred : PolynomialRingsNs102 k₁ k₂ := ((((h_prod_le_hyp_18 E E).2 Ψ k₁ k₂).2.1).1 hk).1
    obtain ⟨l, -, -⟩ := ((h_prod_le_hyp_18 E E).2 Φ (i₁.comp b) (i₂.comp b)).2.2 Ψ k₁ k₂ hk (artin_galois_prop_lem_1160 det_deriv_ne_zero_lem b b)
    obtain ⟨l', -, -⟩ := ((h_prod_le_hyp_18 F F).2 Ψ (k₁.comp j) (k₂.comp j)).2.2 Φ i₁ i₂ mvpoly_poly_tot_deg_le_lem_206 (artin_galois_prop_lem_1160 IsHasSumEqPred j j)
    refine ⟨Φ, inferInstance, inferInstance, i₁, i₂, μ, pt Φ i₁, pt Φ i₂, l φ', l ∘ x', mvpoly_poly_tot_deg_le_lem_206, h_step_hyp_1354, matrix_linear_exists_lem_288 Φ i₁,
      matrix_linear_exists_lem_288 Φ i₂, ?_, hF.core_arithmetic_eq_lem_7468 Ψ Φ l l' (g + g) φ' x' hsr⟩
    rw [hsum]
    exact matrix_linear_exists_lem_288 Φ μ
  ·
    have h_eventually_hyp_42 : ∀ᶠ z in residual (Fin g → ℂ), ∃ ev : E →ₐ[ArtinGaloisStruct462] ℂ, CombinatoricsGraphAnalyticNs τ x (-z) ev := by
      have h := h_eq_hyp_5626
      rw [← (Homeomorph.neg (Fin g → ℂ)).residual_map_eq] at h
      exact (Filter.eventually_map.1 h).mono fun z hz => hz
    obtain ⟨z, ⟨h_eventually_hyp_180, hv₁⟩, ⟨h_sum_eventually_hyp, hv₂⟩⟩ := (dense_of_mem_residual (h_eq_hyp_5626.and h_eventually_hyp_42)).nonempty
    set e : F →ₐ[ArtinGaloisStruct462] ℂ := h_eventually_hyp_180.comp j
    set e' : F →ₐ[ArtinGaloisStruct462] ℂ := h_sum_eventually_hyp.comp j
    have hu₁ : u z = pt ℂ e := val _ _ hv₁
    have hu₂ : u (-z) = pt ℂ e' := val _ _ hv₂
    have hinj : Function.Injective e := (e : F →+* ℂ).injective
    have hrange : ∀ y, e' y ∈ e.range := fun y => (AlgHom.mem_range e).2 ((h_eq_hyp_8870 F e).1 (e' y) fun σ hσ => by
      have h1 := h_step_hyp_56804 σ e hσ
      rw [← hu₁] at h1
      have h2 : A.schemesCurvesDef_530 ((σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ)) (pt ℂ e') = pt ℂ e' := by
        rw [← hu₂, map_neg, map_neg, h1]
      exact h_step_hyp_6866 σ e' h2 y)
    let ι : F →ₐ[ArtinGaloisStruct462] F := (AlgEquiv.ofInjective e hinj).symm.toAlgHom.comp (e'.codRestrict e.range hrange)
    have hι : e.comp ι = e' := AlgHom.ext fun y => by
      rw [AlgHom.comp_apply, ← AlgEquiv.ofInjective_apply e hinj (ι y)]
      show ((AlgEquiv.ofInjective e hinj) ((AlgEquiv.ofInjective e hinj).symm ⟨e' y, hrange y⟩) : ℂ) = e' y
      rw [AlgEquiv.apply_symm_apply]
    have hneg : pt F ι = -pt F (AlgHom.id ArtinGaloisStruct462 F) := inj e (by
      rw [map, map_neg, map, hι, AlgHom.comp_id, ← hu₁, ← hu₂, map_neg])
    refine ⟨ι, pt F (AlgHom.id ArtinGaloisStruct462 F), matrix_linear_exists_lem_288 F (AlgHom.id ArtinGaloisStruct462 F), ?_⟩
    rw [← hneg]
    exact matrix_linear_exists_lem_288 F ι

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
