import Proofs.MatrixLinear.MatrixLinearNs1632MvpolyPolyCard
import Proofs.PolynomialRings.PolynomialRingsNs1114PolynomialRingsMem

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.U.MatrixLinearNs1902
open MatrixLinearNs2372 Matrix CoreArithmeticNs1418.U.MatrixLinearNs1632 CoreArithmeticNs1418.PolynomialRingsNs1114 Module Function
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def artinGaloisDef_450 (𝔥 : Lie (j * g)) (i : Fin j) : Lie g where
  carrier := {A | φ ℚ (Pi.single i A) ∈ 𝔥}
  add_mem' a b := by rw [Set.mem_setOf_eq, Pi.single_add, map_add]; exact add_mem a b
  zero_mem' := by rw [Set.mem_setOf_eq, Pi.single_zero, map_zero]; exact zero_mem _
  smul_mem' c A a := by rw [Set.mem_setOf_eq, Pi.single_smul, map_smul]; exact 𝔥.smul_mem c a
  lie_mem' {A B} a b := by
    show φ ℚ (Pi.single i (A * B - B * A)) ∈ 𝔥
    rw [Pi.single_sub, Pi.single_mul, Pi.single_mul, map_sub, map_mul, map_mul]
    exact 𝔥.lie_mem a b
variable {𝔥 : Lie (j * g)} {i : Fin j}
theorem matrix_linear_eq_lem_3906 {R R' : Type} [CommRing R] [CommRing R'] (f : R → R') (h : f 0 = 0) (A : AbelianHeightsNs14 g R) :
    (φ R (Pi.single i A)).map f = φ R' (Pi.single i (A.map f)) := (matrix_linear_prop_lem_1544 _ _ h _).trans (congrArg _ (funext fun k =>
  Pi.apply_single (fun _ (A : AbelianHeightsNs14 g R) => A.map f) (fun _ => Matrix.map_zero _ h) i A k))
theorem matrix_linear_iff_lem_508 (Y : AbelianHeightsNs14 g ℝ) : Y ∈ matrixLinearDef_666 (artinGaloisDef_450 𝔥 i) ↔ φ ℝ (Pi.single i Y) ∈ matrixLinearDef_666 𝔥 := by
  simp only [matrix_linear_iff_lem_1258]
  exact forall_congr' fun l => by rw [matrix_linear_eq_lem_3906 _ (map_zero l)]; rfl
theorem matrix_linear_eq_lem_9440 {q : Fin j → ArtinGaloisNs1088 g} (hq : ∀ k, q k ∈ absDef_314 g) (h : ArtinGaloisNs1668 𝔥 (matrixLinearDef_486 q)) : ArtinGaloisNs1668 (artinGaloisDef_450 𝔥 i) (q i) := by
  refine ⟨hq i, fun A hA => by simpa using (matrix_linear_iff_lem_674 _).1 (h.2.1 _ hA) i, fun A hA => (matrix_linear_iff_lem_508 _).2 ?_⟩
  have := h.2.2 _ hA
  rw [matrix_linear_mem_lem_1750 hq, toR, matrix_linear_eq_lem_3906 _ Rat.cast_zero, ← map_mul, ← map_mul, ← map_sub, ← Pi.single_mul_right,
    ← Pi.single_mul_left, ← Pi.single_sub] at this
  exact this
theorem matrix_eq_lem_724 {p : Fin j → ArtinGaloisNs1088 g} (hp : ∀ k, p k ∈ absDef_314 g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (k) : update p i τ k ∈ absDef_314 g := by
  rw [update_apply]; split_ifs; exacts [h, hp k]
theorem matrix_linear_iff_lem_1010 {p : Fin j → ArtinGaloisNs1088 g} (hp : ∀ k, p k ∈ absDef_314 g) {τ τ' : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (h' : τ' ∈ absDef_314 g) :
    τ' ∈ submoduleAbsDef (artinGaloisDef_450 𝔥 i) τ ↔ matrixLinearDef_486 (update p i τ') ∈ submoduleAbsDef 𝔥 (matrixLinearDef_486 (update p i τ)) := by
  have e : artinGaloisDef_132 (matrixLinearDef_486 (update p i τ')) - artinGaloisDef_132 (matrixLinearDef_486 (update p i τ)) = φ ℝ (Pi.single i (artinGaloisDef_132 τ' - artinGaloisDef_132 τ)) := by
    rw [matrix_linear_mem_lem_1750 (matrix_eq_lem_724 hp h), matrix_linear_mem_lem_1750 (matrix_eq_lem_724 hp h'), ← map_sub]
    refine congrArg _ (funext fun k => ?_)
    by_cases hk : k = i
    · simp [hk]
    · simp [hk]
  exact ⟨fun a => ⟨matrix_linear_prop_of_matrix_abs_lem_6 (matrix_eq_lem_724 hp h'), e ▸ (matrix_linear_iff_lem_508 _).1 a.2⟩, fun a => ⟨h', (matrix_linear_iff_lem_508 _).2 (e ▸ a.2)⟩⟩
theorem matrix_linear_prop_lem_740 (sqrtNormIntegralDef : ArtinGaloisNs94) (δ : Fin j → IsMultiplicativeSpectrumPoint g) {h_step_hyp_41076 : Lie (j * g)} (h : CoreArithmeticNs3204 (combinatoricsGraphDef_32 (IsMatrixLinearMemPred74 δ).1) 𝔥 h_step_hyp_41076) :
    CoreArithmeticNs3204 (combinatoricsGraphDef_32 (δ i).1) (artinGaloisDef_450 𝔥 i) (artinGaloisDef_450 h_step_hyp_41076 i) := fun A => (h _).trans (by
  rw [show combinatoricsGraphDef_32 (IsMatrixLinearMemPred74 δ).1 = φ ℚ fun k => combinatoricsGraphDef_32 (δ k).1 from matrix_linear_prop_lem_1544 _ _ Int.cast_zero _,
    matrix_linear_eq_lem_13756 _ fun k => SymplecticGroup.symplectic_det ((sqrtNormIntegralDef g).2.1 (δ k)).1, ← map_mul, ← map_mul, ← Pi.single_mul_right,
    ← Pi.single_mul_left]
  rfl)
theorem SchemesCurvesNs32 (f : SchemesCurvesNs450) {M : ℕ} {𝒯} (hl : ConvexMeasureCellNs8 g M 𝒯) {V : Set (ArtinGaloisNs1088 g)} (hV : Sub M V) {ι : Type} [Countable ι]
    (Z : ι → Set (ArtinGaloisNs1088 g)) (IsConvexMeasureExistsPred82 : ∀ a, Closed2 (artinGaloisDef_872 M) (Z a)) (h : ∀ τ ∈ V, ∃ a, τ ∈ Z a) : ∃ a, V ⊆ Z a := by
  by_contra! n
  have : ∀ a, ∃ (k : ℕ) (P : MvPolynomial (MatrixLinearNs1568 g M) ℂ), P.IsHomogeneous k ∧ (∀ τ ∈ Z a, MvPolynomial.eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P = 0) ∧
      ∃ τ ∈ V, MvPolynomial.eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P ≠ 0 := fun a => by
    obtain ⟨T, t, e⟩ := IsConvexMeasureExistsPred82 a
    obtain ⟨τ, a1, a2⟩ := Set.not_subset.1 (n a)
    obtain ⟨T', -, e'⟩ := hV.1
    by_contra! H
    refine a2 (e ▸ ⟨(e'.subset a1).1, fun F hF => ?_⟩)
    obtain ⟨k, P, p1, -, rfl⟩ := t hF
    exact H k P p1 (fun x hx => (e.subset hx).2 _ hF) τ a1
  choose k P p1 p2 core_arithmetic_ne_zero_lem_70 using this
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (f.val_fld_3504 _ _ _ _ _ (f.val_fld_3482 g M 𝒯 hl)).1 V _ hV
    (Set.countable_range fun x : ι × (MatrixLinearNs1568 g M →₀ ℕ) => (P x.1).coeff x.2)
  obtain ⟨a, ha⟩ := h q witt_subspace_eq_lem_336
  obtain ⟨τ, t1, t2⟩ := core_arithmetic_ne_zero_lem_70 a
  exact t2 ((core_arithmetic_exists_lem_182 t1).2 _ ⟨k a, P a, p1 a, fun m => ⟨(a, m), rfl⟩, rfl⟩ (p2 a q ha))

theorem low (f : SchemesCurvesNs450) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (alg : IsMatrixLinearEqZeroPred42) : IsMatrixLinearLePred112 := by
  intro g j M V p k hl hV hp hk h
  have schemesCurvesDef_666 : V ⊆ absDef_314 g := fun τ hτ => let ⟨_, _, e⟩ := hV.1; (e.subset hτ).1
  have hs : ∀ i, p i ∈ absDef_314 g := fun i => schemesCurvesDef_666 (hp i)
  have sqrtNormIntegralDef := f.val_fld_4024
  have ad : ∀ {G : ℕ} {x : ArtinGaloisNs1088 G}, x ∈ absDef_314 G → ConvexMeasureNs1540 (submoduleDef_14 x) x := fun hx => ((core_arithmetic_le_lem_2090 _).2.2.2.2 _ hx).1
  have matrix_linear_prop_lem_2132 : ∀ {G : ℕ} {x : ArtinGaloisNs1088 G} {𝔪}, ConvexMeasureNs1540 𝔪 x → ArtinGaloisNs1668 𝔪 x := fun hx => ((f.val_fld_6634 _ _).2.1 _ hx).1
  have h_le_hyp_14494 : ∀ i, k ≤ finrankDef_12 (artinGaloisDef_450 (submoduleDef_14 (matrixLinearDef_486 p)) i) (p i) := fun i => by
    choose 𝔪 h_step_hyp_60104 using fun γ : IsMultiplicativeSpectrumPoint (j * g) => (f.val_fld_6048 _ _ ((sqrtNormIntegralDef _).2.1 γ).1).1 (submoduleDef_14 (matrixLinearDef_486 p))
    let Y : IsMultiplicativeSpectrumPoint (j * g) → ArtinGaloisNs1088 g → Prop := fun γ τ => τ ∈ absDef_314 g ∧ ConvexMeasureNs1540 (𝔪 γ) (matrixLinearDef_486 (update p i τ)) ∧
      finrankDef_12 (𝔪 γ) (matrixLinearDef_486 (update p i τ)) = sd (matrixLinearDef_486 p)
    have coreArithmeticDef_1150 : ∀ γ τ, Y γ τ → ArtinGaloisNs1668 (artinGaloisDef_450 (𝔪 γ) i) τ := fun γ τ y => by
      simpa using matrix_linear_eq_lem_9440 (i := i) (matrix_eq_lem_724 hs y.1) (matrix_linear_prop_lem_2132 y.2.1)
    haveI : Countable (AbelianHeightsNs14 (j * g) ℤ) := inferInstanceAs (Countable (artinGaloisDef_1040 (j * g) → artinGaloisDef_1040 (j * g) → ℤ))
    obtain ⟨⟨γ, hγ⟩, c⟩ := SchemesCurvesNs32 f hl.1 hV (fun a : {γ // ∃ τ, Y γ τ} => abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef (artinGaloisDef_450 (𝔪 a.1) i) a.2.choose))
      (fun a => ((alg g M _ hl.1).1 _ _ (coreArithmeticDef_1150 _ _ a.2.choose_spec)).1.1) fun τ hτ => by
        obtain ⟨γ, -, x, hx, e⟩ := h (update p i τ) fun l => by rw [update_apply]; split_ifs; exacts [hτ, hp l]
        obtain ⟨n0, d, -, a, -⟩ := (f.val_fld_6634 _ _).2.1 _ (ad (matrix_linear_prop_of_matrix_abs_lem_6 hs))
        obtain ⟨-, -, mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406⟩ := ((f.val_fld_6048 _ _ ((sqrtNormIntegralDef _).2.1 γ).1).2.2 _ _ (h_step_hyp_60104 γ)).2.2 x hx.1
        rw [← (sqrtNormIntegralDef _).1, ← e] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
        have y : Y γ τ := ⟨schemesCurvesDef_666 hτ, mvpoly_poly_eq_lem_1986 ((a x).1 hx), polynomial_rings_eq_lem_4406.trans ((f.val_fld_1554 _ _ _ n0).2.1 x (d ▸ hx)).2.2⟩
        have y' := (⟨τ, y⟩ : ∃ τ, Y γ τ).choose_spec
        exact ⟨⟨γ, τ, y⟩, 1, one_mem _, τ, (matrix_linear_iff_lem_1010 hs y'.1 y.1).2 ⟨y.2.1.1, sub_mem y.2.1.2.2 y'.2.1.2.2⟩,
          (polynomial_rings_mem_lem_82 sqrtNormIntegralDef τ).symm⟩
    have y := hγ.choose_spec
    dsimp only at c
    generalize hγ.choose = τ₁ at c y
    obtain ⟨δ, -, τ₂, t, e⟩ := c (hp i)
    have k₁ := (hk _ _ (coreArithmeticDef_1150 γ τ₁ y) c).trans_eq ((f.val_fld_1554 _ _ _ (coreArithmeticDef_1150 γ τ₁ y)).2.1 τ₂ t).2.2.symm
    have w := (matrix_linear_iff_lem_1010 hs y.1 t.1).1 t
    obtain ⟨n₂, -, m₂⟩ := (f.val_fld_1554 _ _ _ (matrix_linear_prop_lem_2132 y.2.1)).2.1 _ w
    have coreArithmeticDef_482 : artinGaloisDef_1512 (combinatoricsGraphDef_32 (IsMatrixLinearMemPred74 (update 1 i δ)).1) (matrixLinearDef_486 (update p i τ₂)) = matrixLinearDef_486 p := by
      rw [← (sqrtNormIntegralDef _).1, matrix_linear_eq_lem_1796 sqrtNormIntegralDef _ (matrix_eq_lem_724 hs t.1)]
      refine congrArg _ (funext fun l => ?_)
      by_cases hl : l = i
      · rw [hl, update_self, update_self, e]
      · rw [update_of_ne hl, update_of_ne hl]; exact polynomial_rings_mem_lem_82 sqrtNormIntegralDef _
    obtain ⟨c₁, c₂, -⟩ := (f.val_fld_6048 _ _ ((sqrtNormIntegralDef _).2.1 (IsMatrixLinearMemPred74 (update 1 i δ))).1).2.1 _ w.1
    rw [coreArithmeticDef_482] at c₁ c₂
    have le : submoduleDef_14 (matrixLinearDef_486 (update p i τ₂)) ≤ 𝔪 γ := sInf_le (by simpa using add_mem w.2 y.2.1.2.2)
    have r := ((f.val_fld_1554 _ _ _ n₂).2.2.2.1 _ (matrix_linear_prop_lem_2132 (ad w.1))).1.1 ((((f.val_fld_1554 _ _ _ (matrix_linear_prop_lem_2132 (ad w.1))).2.2.2.1 _ n₂).2
      fun x hx => ⟨hx.1, submodule_iff_lem_134 le hx.2⟩).2 (m₂.trans (y.2.2.trans c₂)).le).ge
    have c₃ := matrix_linear_prop_lem_740 (i := i) sqrtNormIntegralDef _ c₁
    rw [update_self] at c₃
    have m₃ := (((f.val_fld_6048 _ _ ((sqrtNormIntegralDef _).2.1 δ).1).2.2 _ _ c₃).2.2 τ₂ t.1).2.2.2.2
    rw [← (sqrtNormIntegralDef _).1, ← e] at m₃
    rw [m₃]
    refine k₁.trans (Nat.div_le_div_right (Submodule.finrank_mono fun X hX => ⟨(matrix_linear_iff_lem_508 _).2 (r ⟨(matrix_linear_iff_lem_508 _).1 hX.1,
      (matrix_linear_iff_lem_1170 (matrix_eq_lem_724 hs t.1) _).2 fun l => ?_⟩), hX.2⟩))
    by_cases hl : l = i
    · rw [hl, update_self, Pi.single_eq_same]; exact hX.2
    · rw [Pi.single_eq_of_ne hl]; exact zero_mem _
  have h₁ : ∑ i, finrank ℝ ↥(matrixLinearDef_666 (artinGaloisDef_450 (submoduleDef_14 (matrixLinearDef_486 p)) i) ⊓ norm_sum_le_lem (p i)) ≤ finrank ℝ ↥(matrixLinearDef_666 (submoduleDef_14 (matrixLinearDef_486 p)) ⊓ norm_sum_le_lem (matrixLinearDef_486 p)) := by
    rw [← finrank_pi_fintype]
    refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict _ ((φ ℝ).toLinearMap.comp
      (LinearMap.pi fun i => (Submodule.subtype _).comp (LinearMap.proj i))) fun X => ⟨?_, (matrix_linear_iff_lem_1170 hs _).2 fun i => (X i).2.2⟩)
      fun X Z e => funext fun i => Subtype.ext (congrFun (matrix_det_inj_eq_lem_6 _ (congrArg Subtype.val e)) i)
    show φ ℝ (fun i => (X i).1) ∈ matrixLinearDef_666 (submoduleDef_14 (matrixLinearDef_486 p))
    rw [← Finset.univ_sum_single fun i => (X i).1, map_sum]
    exact sum_mem fun i _ => (matrix_linear_iff_lem_508 _).1 (X i).2.1
  have h₂ := Finset.card_nsmul_le_sum Finset.univ _ (k * 2) fun i _ => (Nat.le_div_iff_mul_le two_pos).1 (h_le_hyp_14494 i)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc] at h₂
  exact (Nat.le_div_iff_mul_le two_pos).2 (h₂.trans h₁)
theorem matrix_linear_eq_lem_5254 (f : SchemesCurvesNs450) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (alg : IsMatrixLinearEqZeroPred42) : IsMatrixLinearEqPred366 := fun _ => low f core_arithmetic_le_lem_2090 alg

end CoreArithmeticNs1418.U.MatrixLinearNs1902
