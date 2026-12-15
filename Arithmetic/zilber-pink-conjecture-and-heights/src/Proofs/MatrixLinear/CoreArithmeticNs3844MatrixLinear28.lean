import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalytic
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs3844
open Matrix Complex Filter Topology Metric MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev matrixLinearDef_28 (j : Bool) : PolynomialRingsNs1822 g → PolynomialRingsNs1822 (g + g) := Sum.map (IsCoreArithmeticEqPred10 j) (IsCoreArithmeticEqPred10 j)
theorem matrix_linear_eq_lem_9788 (j : Bool) (a : Fin g) : finSumFinEquiv.symm (IsCoreArithmeticEqPred10 j a) = cond j (.inr a) (.inl a) := Equiv.symm_apply_apply _ _
theorem matrix_linear_iff_lem_370 (j : Bool) (p : PolynomialRingsNs1822 g) : e2 g (matrixLinearDef_28 j p) = cond j (.inr p) (.inl p) := by
  cases j <;> cases p <;> simp [e2, matrix_linear_eq_lem_9788]
theorem matrix_linear_iff_lem_848 {i j : Bool} {a b : Fin g} : IsCoreArithmeticEqPred10 i a = IsCoreArithmeticEqPred10 j b ↔ i = j ∧ a = b := by
  rw [IsCoreArithmeticEqPred10, IsCoreArithmeticEqPred10, Equiv.apply_eq_iff_eq]; cases i <;> cases j <;> simp
theorem abs_exists_lem_146 (x : PolynomialRingsNs1822 (g + g)) : ∃ j p, x = matrixLinearDef_28 j p := by
  rcases h : e2 g x with p | p
  exacts [⟨false, p, (e2 g).injective (h.trans (matrix_linear_iff_lem_370 false p).symm)⟩, ⟨true, p, (e2 g).injective (h.trans (matrix_linear_iff_lem_370 true p).symm)⟩]
section
variable {R : Type} [CommRing R]
theorem matrix_linear_lt_lem_130 (a : Bool → AbelianHeightsNs14 g R) (i j : Bool) (p q : PolynomialRingsNs1822 g) : complexAnalyticDef_54 a (matrixLinearDef_28 i p) (matrixLinearDef_28 j q) = if i = j then a j p q else 0 := by
  rw [complexAnalyticDef_54, submatrix_apply, matrix_linear_iff_lem_370, matrix_linear_iff_lem_370]; cases i <;> cases j <;> simp
theorem matrix_linear_eq_lem_1202 {A B : AbelianHeightsNs14 (g + g) R} (h : ∀ i j p q, A (matrixLinearDef_28 i p) (matrixLinearDef_28 j q) = B (matrixLinearDef_28 i p) (matrixLinearDef_28 j q)) : A = B := by
  ext x y
  obtain ⟨i, p, rfl⟩ := abs_exists_lem_146 x
  obtain ⟨j, q, rfl⟩ := abs_exists_lem_146 y
  exact h i j p q
def matrixLinearDef_466 (g : ℕ) (R : Type) [CommRing R] : (Bool → AbelianHeightsNs14 g R) →ₐ[R] AbelianHeightsNs14 (g + g) R := .ofLinearMap
  { toFun := complexAnalyticDef_54
    map_add' := fun a b => matrix_linear_eq_lem_1202 fun i j p q => by simp only [Matrix.add_apply, matrix_linear_lt_lem_130]; split_ifs <;> simp
    map_smul' := fun c a => matrix_linear_eq_lem_1202 fun i j p q => by simp only [Matrix.smul_apply, matrix_linear_lt_lem_130]; split_ifs <;> simp }
  (by simp [complexAnalyticDef_54]) fun a b => by simp [complexAnalyticDef_54, fromBlocks_multiply]
theorem matrix_linear_eq_lem_1370 (a : Bool → AbelianHeightsNs14 g R) : (complexAnalyticDef_54 a)ᵀ = complexAnalyticDef_54 fun j => (a j)ᵀ := by simp [complexAnalyticDef_54, fromBlocks_transpose]
theorem matrix_eq_zero_lem_100 : complexAnalyticDef_54 (fun _ => J (Fin g) R) = J (Fin (g + g)) R := matrix_linear_eq_lem_1202 fun i j p q => by
  rw [matrix_linear_lt_lem_130]; cases p <;> cases q <;> by_cases h : i = j <;> simp [J, Matrix.one_apply, matrix_linear_iff_lem_848, h]
theorem matrix_linear_eq_lem_4352 {R' : Type} [CommRing R'] (f : R → R') (h : f 0 = 0) (a : Bool → AbelianHeightsNs14 g R) :
    (complexAnalyticDef_54 a).map f = complexAnalyticDef_54 fun j => (a j).map f := matrix_linear_eq_lem_1202 fun i j p q => by
  simp only [Matrix.map_apply, matrix_linear_lt_lem_130]; split_ifs <;> simp [h]
theorem sum_eq_lem_888 (a b : Bool → AbelianHeightsNs14 g R) : complexAnalyticDef_54 a * complexAnalyticDef_54 b = complexAnalyticDef_54 fun j => a j * b j := ((matrixLinearDef_466 g R).map_mul a b).symm
end
def matrixLinearDef_722 (g : ℕ) : (Bool → IsMultiplicativeSpectrumPoint g) →* IsMultiplicativeSpectrumPoint (g + g) where
  toFun γ := ⟨complexAnalyticDef_54 fun j => (γ j).1, SymplecticGroup.mem_iff.2 (by
    rw [← matrix_eq_zero_lem_100, matrix_linear_eq_lem_1370, sum_eq_lem_888, sum_eq_lem_888]; exact congrArg complexAnalyticDef_54 (funext fun j => SymplecticGroup.mem_iff.1 (γ j).2))⟩
  map_one' := Subtype.ext (matrixLinearDef_466 g ℤ).map_one
  map_mul' γ δ := Subtype.ext (sum_eq_lem_888 (fun j => (γ j).1) fun j => (δ j).1).symm

theorem matrix_linear_eq_lem_2044 : IsComplexAnalyticExistsPred70 := fun g => ⟨fun R _ => ⟨matrixLinearDef_466 g R, fun _ => rfl, matrix_linear_eq_lem_1370, matrix_eq_zero_lem_100, matrix_linear_lt_lem_130⟩, abs_exists_lem_146, matrixLinearDef_722 g, fun _ => rfl⟩

def matrixLinearDef_920 (g : ℕ) : complexAnalyticDef_90 g →ₗ[ℂ] ArtinGaloisNs1088 g where
  toFun := sym
  map_add' v w := by ext i j; simp only [sym, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' c w := by ext i j; simp only [sym, of_apply, Matrix.smul_apply]; split_ifs <;> rfl
theorem matrix_eq_lem_2478 {τ : ArtinGaloisNs1088 g} (h : τ.IsSymm) : sym (mvpolyPolySuppDef_10 τ) = τ := by
  ext i j; simp only [sym, of_apply, mvpolyPolySuppDef_10]; split_ifs; exacts [rfl, h.apply i j]
theorem matrix_linear_eq_of_matrix_lem_876 {A B : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  refine .of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hB.1) fun x hx => ?_
  have a := hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ .inl)
  have b := hB.posSemidef.dotProduct_mulVec_nonneg (x ∘ .inr)
  rw [star_trivial, fromBlocks_mulVec, dotProduct_block, zero_mulVec, zero_mulVec, add_zero, zero_add]
  by_cases h : x ∘ .inl = 0
  · exact add_pos_of_nonneg_of_pos a (hB.dotProduct_mulVec_pos fun h' => hx (funext (Sum.rec (congrFun h) (congrFun h'))))
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h) b

theorem matrix_linear_eq_lem_10788 : IsComplexAnalyticEqPred312 := by
  intro l1 core_arithmetic_eq_lem_9840 prop_fld_68 _ g
  have IsMatrixSumEqPred2 := fun {g} v => ((core_arithmetic_eq_lem_9840 g).2.1 v).2
  have sd : ∀ v : Bool → complexAnalyticDef_90 g, sym (complexAnalyticDef_56 v) = _ := fun v => matrix_eq_lem_2478 (((IsMatrixSumEqPred2 _).fromBlocks (by simp) (IsMatrixSumEqPred2 _)).submatrix _)
  have hs : ∀ v : Bool → complexAnalyticDef_90 g, (∀ j, v j ∈ ArtinGaloisNs2080 g) → complexAnalyticDef_56 v ∈ ArtinGaloisNs2080 (g + g) := fun v h => ⟨IsMatrixSumEqPred2 _, by
    have := (matrix_linear_eq_of_matrix_lem_876 (h false).2 (h true).2).submatrix finSumFinEquiv.symm.injective
    rw [sd, ← submatrix_map, fromBlocks_map]
    simpa using this⟩
  have diff_matrix_det_eq_lem : ∀ v : Bool → complexAnalyticDef_90 g, (∀ j, v j ∈ ArtinGaloisNs2080 g) → IsAbsExistsPred380 (complexAnalyticDef_56 v) = complexAnalyticDef_54 fun j => IsAbsExistsPred380 (v j) := fun v h => by
    refine ((((l1 _).1 _ (hs v h)).2.2.2.2 _).1 ?_).symm
    have c := fun j => (((l1 _).1 _ (h j)).2.2.2.2 (IsAbsExistsPred380 (v j))).2 rfl
    unfold IsSubmoduleEqPred8 at c
    have e : fromRows (sym (complexAnalyticDef_56 v)) (1 : ArtinGaloisNs1088 (g + g)) = (fromBlocks (fromRows (sym (v false)) (1 : ArtinGaloisNs1088 g)) 0 0
        (fromRows (sym (v true)) (1 : ArtinGaloisNs1088 g))).submatrix (e2 g) finSumFinEquiv.symm := by
      ext x y
      obtain ⟨i, p, rfl⟩ := abs_exists_lem_146 x
      rw [submatrix_apply, matrix_linear_iff_lem_370, sd, ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
      cases i <;> cases p <;> simp only [Sum.map_inl, Sum.map_inr, fromRows_apply_inl, fromRows_apply_inr, submatrix_apply,
        matrix_linear_eq_lem_9788] <;> rcases finSumFinEquiv.symm y with _ | _ <;> rfl
    rw [IsSubmoduleEqPred8, e, matrix_linear_eq_lem_4352 _ ofReal_zero, complexAnalyticDef_54, submatrix_mul_equiv, fromBlocks_multiply, c, c]
    ext x y
    simp only [submatrix_apply, Matrix.smul_apply]
    rcases e2 g x with _ | _ <;> rcases finSumFinEquiv.symm y with _ | _ <;> simp
  refine ⟨fun j => ⟨LinearMap.toContinuousLinearMap
      { toFun := complexAnalyticDef_116 j
        map_add' := fun v w => congrArg (fun τ : ArtinGaloisNs1088 (g + g) => mvpolyPolySuppDef_10 (τ.submatrix (IsCoreArithmeticEqPred10 j) (IsCoreArithmeticEqPred10 j))) ((matrixLinearDef_920 _).map_add v w)
        map_smul' := fun v w => congrArg (fun τ : ArtinGaloisNs1088 (g + g) => mvpolyPolySuppDef_10 (τ.submatrix (IsCoreArithmeticEqPred10 j) (IsCoreArithmeticEqPred10 j))) ((matrixLinearDef_920 _).map_smul v w) },
      fun _ => rfl⟩, ⟨LinearMap.toContinuousLinearMap
      { toFun := complexAnalyticDef_56
        map_add' := fun v w => funext fun p => ?_
        map_smul' := fun v w => funext fun p => ?_ }, fun _ => rfl⟩, fun j v h => ⟨IsMatrixSumEqPred2 _, ?_⟩,
    fun v => ⟨fun j => ?_, fun h => ⟨hs v h, diff_matrix_det_eq_lem v h, fun γ δ e => ?_, fun κ v' h' e j x => ?_⟩⟩⟩
  · have a : ∀ a b : complexAnalyticDef_90 g, sym (a + b) = sym a + sym b := (matrixLinearDef_920 g).map_add
    simp only [complexAnalyticDef_56, mvpolyPolySuppDef_10, submatrix_apply, Pi.add_apply, a]
    rcases finSumFinEquiv.symm p.1.1 with _ | _ <;> rcases finSumFinEquiv.symm p.1.2 with _ | _ <;> simp
  · have a : ∀ b : complexAnalyticDef_90 g, sym (v • b) = v • sym b := (matrixLinearDef_920 g).map_smul v
    simp only [complexAnalyticDef_56, mvpolyPolySuppDef_10, submatrix_apply, Pi.smul_apply, a]
    rcases finSumFinEquiv.symm p.1.1 with _ | _ <;> rcases finSumFinEquiv.symm p.1.2 with _ | _ <;> simp
  · rw [complexAnalyticDef_116, matrix_eq_lem_2478 ((IsMatrixSumEqPred2 v).submatrix _)]
    exact h.2.submatrix fun a b e => (matrix_linear_iff_lem_848.1 e).2
  · rw [complexAnalyticDef_116, sd, ← ((core_arithmetic_eq_lem_9840 g).2.1 (v j)).1]
    congr 1; ext a b; cases j <;> simp [matrix_linear_eq_lem_9788]
  · obtain rfl : γ = matrixLinearDef_722 g δ := Subtype.ext e
    have a := fun j => ((core_arithmetic_eq_lem_9840 g).2.2.2 (δ j) _ (h j)).2.1
    have s : ∀ δ, complexAnalyticDef_30 ℝ (matrixLinearDef_722 g δ) = complexAnalyticDef_54 fun j => complexAnalyticDef_30 ℝ (δ j) := fun δ => matrix_linear_eq_lem_4352 Int.cast Int.cast_zero fun j => (δ j).1
    rw [← ((core_arithmetic_eq_lem_9840 _).2.1 (complexAnalyticDef_36 _ _)).1, (l1 _).2.1 ((core_arithmetic_eq_lem_9840 _).2.2.2 _ _ (hs v h)).2.1 (hs _ a) ?_, ((core_arithmetic_eq_lem_9840 _).2.1 _).1]
    refine (((prop_fld_68 _).2.2 _).2 _ (hs v h)).trans (Eq.trans ?_ (diff_matrix_det_eq_lem _ a).symm)
    rw [complexAnalyticDef_136, ← map_inv, s, s, diff_matrix_det_eq_lem v h, sum_eq_lem_888, sum_eq_lem_888]
    exact congrArg complexAnalyticDef_54 (funext fun j => (((prop_fld_68 _).2.2 _).2 _ (h j)).symm)
  · have q : ∀ v : Bool → complexAnalyticDef_90 g, (∀ j, v j ∈ ArtinGaloisNs2080 g) → ∀ x y, (Sum.elim x y ∘ e2 g) ⬝ᵥ matrixMatrixDef_250 (sym (complexAnalyticDef_56 v)) *ᵥ (Sum.elim x y ∘ e2 g) =
        x ⬝ᵥ matrixMatrixDef_250 (sym (v false)) *ᵥ x + y ⬝ᵥ matrixMatrixDef_250 (sym (v true)) *ᵥ y := fun v h x y => by
      rw [show matrixMatrixDef_250 (sym (complexAnalyticDef_56 v)) = complexAnalyticDef_54 fun j => matrixMatrixDef_250 (sym (v j)) from (congrArg₂ (fun a b => -(a * b)) matrix_eq_zero_lem_100.symm (diff_matrix_det_eq_lem v h)).trans
        ((congrArg _ (sum_eq_lem_888 _ _)).trans (map_neg (matrixLinearDef_466 g ℝ) fun j => J (Fin g) ℝ * IsAbsExistsPred380 (v j)).symm), complexAnalyticDef_54, submatrix_mulVec_equiv,
        comp_equiv_dotProduct_comp_equiv]
      simp [Function.comp_assoc, fromBlocks_mulVec]
    cases j
    · simpa [q v h, q v' h'] using e (Sum.elim x 0 ∘ e2 g)
    · simpa [q v h, q v' h'] using e (Sum.elim 0 x ∘ e2 g)

theorem matrix_linear_eq_lem_8310 : IsComplexAnalyticEqPred332 := by
  intro core_arithmetic_eq_lem_9840 _ cont_sum_eq_lem_2 g d e _ _ h S Γ H U
  obtain ⟨mvpoly_poly_eq_lem_1986, ⟨ι, hι⟩, -, b⟩ := cont_sum_eq_lem_2 g
  choose π hπ using mvpoly_poly_eq_lem_1986
  have inj : Function.Injective (matrixLinearDef_722 g) := fun γ δ e => funext fun j => Subtype.ext (Matrix.ext fun p q => by
    simpa [matrixLinearDef_722, matrix_linear_lt_lem_130] using congrArg (fun a : IsMultiplicativeSpectrumPoint (g + g) => a.1 (matrixLinearDef_28 j p) (matrixLinearDef_28 j q)) e)
  let E := (Subgroup.pi Set.univ Γ).equivMapOfInjective (matrixLinearDef_722 g) inj
  have core_arithmetic_eq_lem_15176 : ∀ {p : WittSubspaceNs134 (g + g) d e} {v : Bool → complexAnalyticDef_90 g}, (∀ j, (p.1, (v j, p.2.2)) ∈ S j) → ∀ j, v j ∈ ArtinGaloisNs2080 g :=
    fun a j => (H j).2 _ (a j)
  refine ⟨_, fun j => (Pi.evalMonoidHom _ j).comp ((Subgroup.subtype _).comp E.symm.toMonoidHom),
    ⟨(H false).1.ne, fun p ⟨v, a, c⟩ => ⟨((H false).1.mem _ (c false)).1, fun γ _ => ((core_arithmetic_eq_lem_9840 _).2.2.2 γ _ (a ▸ ((b v).2 (core_arithmetic_eq_lem_15176 c)).1)).1⟩,
      ?_, fun polynomial_rings_lt_lem_158 h0 => ?_, fun p ⟨v, a, c⟩ => ?_⟩, fun γ => congrArg (·.1.1) (E.apply_symm_apply γ).symm,
    fun j γ => (E.symm γ).2 j trivial, fun δ a => ⟨E ⟨δ, fun j _ => a j⟩, fun j => congrArg (·.1 j) (E.symm_apply_apply _)⟩⟩
  · rintro _ ⟨δ, a, rfl⟩ p ⟨v, c, c'⟩
    exact ⟨_, (congrArg _ c).trans (((b v).2 (core_arithmetic_eq_lem_15176 c')).2.2.1 _ δ rfl), fun j => (H j).1.schemes_curves_eq_lem_248 _ (a j trivial) _ (c' j)⟩
  · choose r abelianHeightsDef_526 B WittSubspaceNs1172 SchemesCurvesNs650 CoreArithmeticNs626 using fun j => (H j).1.loc polynomial_rings_lt_lem_158 h0
    have matrix_linear_le_lem_368 : ∀ j, ∀ σ ∈ B j, ContinuousAt (fun w => (σ w).2) polynomial_rings_lt_lem_158 := fun j σ a =>
      ((SchemesCurvesNs650 j σ a).1 polynomial_rings_lt_lem_158 (mem_ball_self (abelianHeightsDef_526 j))).continuousAt.snd
    have matrixLinearDef_486 : ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, ∀ j, w ∈ ball polynomial_rings_lt_lem_158 (r j) := eventually_all.2 fun j => ball_mem_nhds _ (abelianHeightsDef_526 j)
    have fin := Set.Finite.pi' WittSubspaceNs1172
    have ev : ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, ∀ σ ∈ {σ : Bool → _ | ∀ j, σ j ∈ B j}, ∀ j,
        ((σ j w).2 = (σ false w).2 ↔ (σ j polynomial_rings_lt_lem_158).2 = (σ false polynomial_rings_lt_lem_158).2) :=
      (eventually_all_finite fin).2 fun σ a => eventually_all.2 fun j => by
        by_cases c : (σ j polynomial_rings_lt_lem_158).2 = (σ false polynomial_rings_lt_lem_158).2
        · obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ := U (polynomial_rings_lt_lem_158, (σ false polynomial_rings_lt_lem_158).2) h0
          filter_upwards [matrixLinearDef_486, (continuousAt_id.prodMk (matrix_linear_le_lem_368 _ _ (a false))).preimage_mem_nhds abelianHeightsDef_260,
            (continuousAt_id.prodMk (matrix_linear_le_lem_368 _ _ (a j))).preimage_mem_nhds (c ▸ abelianHeightsDef_260)] with w x y z
          exact iff_of_true (Prod.ext_iff.1 (complexAnalyticDef_38 ⟨z, j, _, (SchemesCurvesNs650 j _ (a j)).2 w (x j)⟩
            ⟨y, false, _, (SchemesCurvesNs650 _ _ (a false)).2 w (x false)⟩ rfl)).2 c
        · exact (((matrix_linear_le_lem_368 _ _ (a j)).ne_iff_eventually_ne (matrix_linear_le_lem_368 _ _ (a false))).1 c).mono fun w x => iff_of_false x c
    obtain ⟨s, s0, hs⟩ := Metric.mem_nhds_iff.1 (matrixLinearDef_486.and ev)
    refine ⟨s, s0, _, (fin.inter_of_left {σ | ∀ j, (σ j polynomial_rings_lt_lem_158).2 = (σ false polynomial_rings_lt_lem_158).2}).image
      fun σ w => (ι fun j => (σ j w).1, (σ false w).2), ?_, fun p ⟨v, a, c⟩ x => ?_⟩
    · rintro _ ⟨σ, ⟨a, c⟩, rfl⟩
      have matrix_linear_eq_lem_6810 := fun j w x => (SchemesCurvesNs650 j _ (a j)).1 w ((hs x).1 j)
      refine ⟨fun w x => ((ι.analyticAt _).comp (AnalyticAt.pi fun j => analyticAt_fst.comp (matrix_linear_eq_lem_6810 j w x))).prod
        (analyticAt_snd.comp (matrix_linear_eq_lem_6810 false w x)), fun w x => ⟨_, hι _, fun j => ?_⟩⟩
      have := (SchemesCurvesNs650 j _ (a j)).2 w ((hs x).1 j)
      rwa [← Prod.mk.eta (p := σ j w), ((hs x).2 σ a j).2 (c j)] at this
    · choose δ d1 σ d2 d3 using fun j => CoreArithmeticNs626 j _ (c j) ((hs x).1 j)
      have u := fun j => congrArg Prod.snd (d3 j)
      refine ⟨matrixLinearDef_722 g δ, ⟨δ, fun j _ => d1 j, rfl⟩, _, ⟨σ, ⟨d2, fun j => ((hs x).2 σ d2 j).1 ((u j).symm.trans (u false))⟩, rfl⟩,
        Prod.ext (a.trans ?_) (u false)⟩
      refine Eq.trans (congrArg complexAnalyticDef_56 (funext fun j => congrArg Prod.fst (d3 j))) (Eq.trans ?_ (congrArg (complexAnalyticDef_36 _) (hι _).symm))
      exact (((b _).2 fun j => (H j).2 _ ((SchemesCurvesNs650 j _ (d2 j)).2 _ ((hs x).1 j))).2.2.1 _ δ rfl).symm
  · choose W abelianHeightsDef_260 complexAnalyticDef_38 using fun j => (H j).1.inj _ (c j)
    have coreArithmeticDef_584 : ∀ {p : WittSubspaceNs134 (g + g) d e} {v}, p.2.1 = complexAnalyticDef_56 v → ∀ j, π j p.2.1 = v j := fun {p v} a j => by rw [hπ, a, (b v).1]
    refine ⟨{q | ∀ j, (q.1, (π j q.2.1, q.2.2)) ∈ W j}, eventually_all.2 fun j => ContinuousAt.preimage_mem_nhds
      (f := fun q : WittSubspaceNs134 (g + g) d e => (q.1, (π j q.2.1, q.2.2))) (by fun_prop) (by rw [coreArithmeticDef_584 a]; exact abelianHeightsDef_260 j), ?_⟩
    rintro q ⟨⟨x, x1, core_arithmetic_le_lem_5742⟩, core_arithmetic_le_lem_5916⟩ q' ⟨⟨y, core_arithmetic_le_lem_1694, y2⟩, h_val_hyp_172⟩ e
    have u := fun j => complexAnalyticDef_38 j ⟨core_arithmetic_le_lem_5742 j, coreArithmeticDef_584 x1 j ▸ core_arithmetic_le_lem_5916 j⟩ ⟨y2 j, coreArithmeticDef_584 core_arithmetic_le_lem_1694 j ▸ h_val_hyp_172 j⟩ e
    exact Prod.ext e (Prod.ext (x1.trans ((congrArg complexAnalyticDef_56 (funext fun j => congrArg (·.2.1) (u j))).trans core_arithmetic_le_lem_1694.symm))
      (congrArg (·.2.2) (u false)))

end MatrixLinearNs2372.CoreArithmeticNs3844
