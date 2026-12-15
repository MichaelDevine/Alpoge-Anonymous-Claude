import Proofs.PolynomialRings.PolynomialRingsNs1260MvpolyPoly766

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1186
open MatrixLinearNs2372.CurveReduction MvPolynomial Filter Topology
open MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1260

variable {σ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem polynomial_rings_eq_lem_784 (h : AlgebraicIndependent ℚ T) : CurveReduction.ArtinGaloisClosureNs (CoreArithmeticNs98 T) (mvpolyPolyDef_766 T) :=
  polynomial_rings_prop_of_inj_lem_56 h (polynomial_rings_mem_of_mvpoly_poly_lem_4 _ (artin_galois_mem_lem_278 T) fun q => SubfieldClass.ratCast_mem _ q)
    fun i => Subfield.subset_closure ⟨X i, polynomial_rings_eq_lem_1112 i⟩
theorem polynomial_rings_eq_lem_7402 {F : Type} [Field F] [CharZero F] (φ : mvpolyPolyDef_588 T →+* F) (q : ℚ) : val φ (q : L) = q := by
  have := polynomial_rings_eq_of_mvpoly_poly_lem_580 φ (C q)
  rwa [mvpoly_poly_mem_lem_316, mvpoly_poly_mem_lem_316] at this
def absDef_436 {F : Type} [Field F] (φ : mvpolyPolyDef_588 T →+* F) (g : L ≃ₐ[CoreArithmeticNs98 T] L) : mvpolyPolyDef_588 T →+* F :=
  φ.comp ((g : L →+* L).restrict (mvpolyPolyDef_588 T) (mvpolyPolyDef_588 T) fun _ hx => abs_lt_lem_94 _ (artin_galois_eq_lem_5568 g) hx)
theorem polynomial_rings_eq_lem_222 {F : Type} [Field F] (φ : mvpolyPolyDef_588 T →+* F) (g : L ≃ₐ[CoreArithmeticNs98 T] L) {a : L} (h : a ∈ mvpolyPolyDef_588 T) :
    val (absDef_436 φ g) a = val φ (g a) := by
  rw [artin_galois_eq_lem_2930 _ h, artin_galois_eq_lem_2930 _ (show g a ∈ mvpolyPolyDef_588 T from abs_lt_lem_94 (g : L →+* L) (artin_galois_eq_lem_5568 g) h)]; rfl

theorem polynomial_rings_eq_lem_5784 (h0 : CurveReduction.CardStruct) [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {κ : Type} [Fintype κ]
    {ξ : κ → L} (hξ : ∀ k, ξ k ∈ mvpolyPolyDef_588 T) (φ₀ φ₁ : mvpolyPolyDef_588 T →+* ℂ) (h : ∀ i, val φ₁ (T i) = val φ₀ (T i)) :
    ∃ g : L ≃ₐ[CoreArithmeticNs98 T] L, ∀ k, val φ₁ (g (ξ k)) = val φ₀ (ξ k) := by
  classical
  have := hT.isAlgebraic_field
  have := artin_galois_eq_lem_7774 (K := CoreArithmeticNs98 T) (L := L)
  let E := IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range ξ)
  have : FiniteDimensional (CoreArithmeticNs98 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let x : κ → E := fun k => ⟨ξ k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
  let p : (E →ₐ[CoreArithmeticNs98 T] L) → Subspace ℚ (κ → ℚ) := fun ι =>
    LinearMap.ker (Fintype.linearCombination ℚ fun k => val φ₁ (ι (x k)) - val φ₀ (ξ k))
  have core_arithmetic_eq_lem_9548 : ∀ (φ : mvpolyPolyDef_588 T →+* ℂ) (c : κ → ℚ) (y : κ → L), (∀ k, y k ∈ mvpolyPolyDef_588 T) →
      val φ (∑ k, (c k : L) * y k) = ∑ k, c k • val φ (y k) := fun φ c y hy => by
    rw [sum_mem_lem_4 φ _ fun k _ => mul_mem (mvpoly_poly_mem_lem_24 T _) (hy k)]
    exact Finset.sum_congr rfl fun k _ => by rw [artin_galois_mem_lem_24 φ (mvpoly_poly_mem_lem_24 T _) (hy k), polynomial_rings_eq_lem_7402, Rat.smul_def]
  obtain ⟨ι, hι⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p) (Set.eq_univ_of_forall fun c => by
    set u := ∑ k, (c k : L) * ξ k with hu
    have core_arithmetic_mem_lem_1174 : u ∈ mvpolyPolyDef_588 T := sum_mem fun k _ => mul_mem (mvpoly_poly_mem_lem_24 T _) (hξ k)
    let P := (minpoly (CoreArithmeticNs98 T) u).map (algebraMap (CoreArithmeticNs98 T) L)
    have coreArithmeticDef_2748 : ∀ i, P.coeff i ∈ mvpolyPolyDef_588 T := fun i => by
      rw [Polynomial.coeff_map]; exact witt_subspace_mem_of_submodule_lem (mvpolyPolyDef_588 T) (fun g => abs_lt_lem_94 (g : L →+* L) (artin_galois_eq_lem_5568 g) core_arithmetic_mem_lem_1174) i
    have IsSumEqPred54 : ∀ i, val φ₁ (P.coeff i) = val φ₀ (P.coeff i) := fun i => by
      have := coreArithmeticDef_2748 i
      rw [Polynomial.coeff_map] at this ⊢
      obtain ⟨f, hf⟩ := (polynomial_rings_eq_lem_784 hT.1).matrix_linear_mem_lem_874 (mvpoly_poly_iff_lem_10.1 this)
      rw [← hf, polynomial_rings_eq_of_mvpoly_poly_lem_580, polynomial_rings_eq_of_mvpoly_poly_lem_580, funext h]
    obtain ⟨a, -, mvpoly_poly_tot_deg_exists_lem_18, va⟩ := (h0 σ L T hT ℂ).2 φ₁ P (val φ₀ u)
      ((minpoly.monic (Algebra.IsIntegral.isIntegral u)).map _) coreArithmeticDef_2748 (by
        have e : P.eval u = 0 := by rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
        have := congrArg (val φ₀) e
        rw [Polynomial.eval_eq_sum_range, sum_mem_lem_4 φ₀ _ fun i _ => mul_mem (coreArithmeticDef_2748 i) (pow_mem core_arithmetic_mem_lem_1174 i), artin_galois_eq_zero_lem_6] at this
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => by rw [IsSumEqPred54, artin_galois_mem_lem_24 φ₀ (coreArithmeticDef_2748 i) (pow_mem core_arithmetic_mem_lem_1174 i), artin_galois_eq_zero_lem_8 φ₀ core_arithmetic_mem_lem_1174])
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (R := CoreArithmeticNs98 T) u)
      (x := a) (by rwa [Polynomial.eval_map_algebraMap] at mvpoly_poly_tot_deg_exists_lem_18)
    refine Set.mem_iUnion.2 ⟨CurveReduction.matrixLinearDef_666 E g, ?_⟩
    have e : g u = ∑ k, (c k : L) * g (ξ k) := by simp [hu]
    rw [e, core_arithmetic_eq_lem_9548 φ₁ c (fun k => g (ξ k)) fun k => abs_lt_lem_94 (g : L →+* L) (artin_galois_eq_lem_5568 g) (hξ k), hu, core_arithmetic_eq_lem_9548 φ₀ c _ hξ, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at va
    simp only [← smul_sub] at va
    exact va)
  obtain ⟨g, hg⟩ := artin_galois_eq_lem_4124 E ι
  refine ⟨g, fun k => ?_⟩
  have : (Pi.single k 1 : κ → ℚ) ∈ p ι := hι ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply_single, one_smul, sub_eq_zero, ← hg] at this
  exact this

theorem mvpoly_poly_coeff_le_lem_80 (f : MvPolynomial σ ℚ) : Continuous fun w : σ → ℂ => mvpolyPolyDef_766 w f := by
  induction f using MvPolynomial.induction_on with
  | C q => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, polynomial_rings_eq_lem_1112]; exact hp.mul (continuous_apply i)
theorem coeff_nat_deg_le_of_poly_lem_54 {p : Polynomial ℂ} (hp : p.Monic) {x : ℂ} (h : p.IsRoot x) :
    ‖x‖ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ + 1 := by
  have := (h.norm_lt_cauchyBound hp.ne_zero).le
  rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one] at this
  have b : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊) (fun _ _ => zero_le) hi
  simpa using NNReal.coe_le_coe.2 (this.trans (add_le_add_left b 1))

theorem val_lt_lem_294 (h0 : CurveReduction.CardStruct) : PolynomialRingsStruct452 := by
  intro σ κ _ _ L _ _ _ T hT ξ φ₀ hξ W hW
  choose φ hφ using (h0 σ L T hT ℂ).1
  refine Filter.mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  have IsMvpolyPolyCardExistsPred10 : ∀ a : mvpolyPolyDef_588 T, ∃ x, Tendsto (fun w => φ w a) 𝒰 (𝓝 x) := fun a => by
    obtain ⟨p, hp, e⟩ := mvpoly_poly_iff_lem_10.1 a.2
    have c : Continuous fun w : σ → ℂ => ∑ i ∈ Finset.range p.natDegree, ‖mvpolyPolyDef_766 w (p.coeff i)‖ + 1 :=
      (continuous_finsetSum _ fun i _ => (mvpoly_poly_coeff_le_lem_80 _).norm).add continuous_const
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) (∑ i ∈ Finset.range p.natDegree,
      ‖mvpolyPolyDef_766 (fun i => val φ₀ (T i)) (p.coeff i)‖ + 1 + 1)).ultrafilter_le_nhds (𝒰.map fun w => φ w a)
      (le_principal_iff.2 ((((c.tendsto _).eventually_lt_const (lt_add_one _)).filter_mono h𝒰).mono fun w hw => by
        have r := polynomial_rings_eq_zero_of_mvpoly_poly_lem_216 (φ w) a.2 e
        rw [funext (hφ w), matrix_linear_eq_lem_10, ← Polynomial.eval_map] at r
        have := coeff_nat_deg_le_of_poly_lem_54 (hp.map _) r
        simp only [hp.natDegree_map, Polynomial.coeff_map] at this
        exact mem_closedBall_zero_iff.2 (this.trans hw.le)))
    exact ⟨x, hx⟩
  choose f hf using IsMvpolyPolyCardExistsPred10
  let φ₁ : mvpolyPolyDef_588 T →+* ℂ :=
    { toFun := f
      map_one' := tendsto_nhds_unique (hf 1) (by simpa using tendsto_const_nhds)
      map_zero' := tendsto_nhds_unique (hf 0) (by simpa using tendsto_const_nhds)
      map_mul' := fun a b => tendsto_nhds_unique (hf (a * b)) (by simpa using (hf a).mul (hf b))
      map_add' := fun a b => tendsto_nhds_unique (hf (a + b)) (by simpa using (hf a).add (hf b)) }
  have lim : ∀ a ∈ mvpolyPolyDef_588 T, Tendsto (fun w => val (φ w) a) 𝒰 (𝓝 (val φ₁ a)) := fun a ha => by
    simp only [artin_galois_eq_lem_2930 _ ha]; exact hf _
  obtain ⟨g, hg⟩ := polynomial_rings_eq_lem_5784 h0 hT hξ φ₀ φ₁ fun i => tendsto_nhds_unique (lim _ (artin_galois_mem_lem_198 T i)) (by
    simp only [hφ]; exact ((continuous_apply i).tendsto _).mono_left h𝒰)
  have : Tendsto (fun w k => val (absDef_436 (φ w) g) (ξ k)) 𝒰 (𝓝 fun k => val φ₀ (ξ k)) := tendsto_pi_nhds.2 fun k => by
    simp only [polynomial_rings_eq_lem_222 _ g (hξ k), ← hg]
    exact lim _ (abs_lt_lem_94 (g : L →+* L) (artin_galois_eq_lem_5568 g) (hξ k))
  exact mem_of_superset (this hW) fun w hw => ⟨_, fun i => by rw [polynomial_rings_eq_lem_222 _ g (artin_galois_mem_lem_198 T i), artin_galois_eq_lem_5568, hφ], hw⟩

end MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1186
