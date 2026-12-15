import Proofs.MatrixLinear.UniformBoundsMvpolyPolyStruct118
import Proofs.MatrixLinear.MatrixLinearNs1748SumExists198
import Proofs.ArtinGalois.ArtinGaloisNs2274ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2208AbsSumEq

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformBounds.MatrixLinearNs1748
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set Module
variable {k F K L M σ τ ι : Type} [Field k] [CharZero k] [Field F] [Field K] [Field L] [Field M] [Algebra k K] [Algebra k L] [Fintype σ] [DecidableEq σ] {z : σ → K} {φ : K →ₐ[k] L}
theorem matrix_linear_eq_zero_of_det_lem (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (artinGaloisDef_710 : ArtinGaloisNs k K) (MatrixLinearSizeNs : IsTranscendenceBasis k z) (θ : Derivation k L L) (h : ∀ b, θ (φ (z b)) = 0) (a : K) : θ (φ a) = 0 := by
  obtain ⟨D, f⟩ := matrix_linear_exists_lem matrixLinearDef_1116 artinGaloisDef_710 MatrixLinearSizeNs
  have := f.sum_exists_lem_6
  simp [log_card_sum_le_lem f.dual φ θ a, h]
variable [Algebra k F] [Algebra F L] [IsScalarTower k F L] [Fintype τ] [DecidableEq τ] {t : τ → F} {D₀ : τ → Derivation k F F} {D : σ → Derivation F L L}
  {m c l r : ℕ} {b : Fin l → F} {x : Fin r → L}
variable (φ z t m c b x) in
def MatrixLinearNs466 : Prop := ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : F), ∃ e : ℕ, IsMatrixLinearPropPred30 k F L (Λ × Fin r) fun M _ _ _ _ j => ∀ polyDef_4, ArtinGaloisNs1316 (k := k) (Z t (φ ∘ z) j) polyDef_4 →
  ArtinGaloisNs636 polyDef_4 m (fun O => ht (algebraMap F M ∘ b) O ^ c * ht (fun p : (Λ × Fin r) × σ => j p.1 (φ (z p.2))) O ^ e) (g • matrix_linear_le_of_matrix_lem_2 x j)
variable (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (pow : UniformBounds.ArtinGaloisStruct596) (matrix_linear_mem_lem_1406 : UniformBounds.MvpolyPolyStruct196) (f₀ : ArtinGaloisNs1316 t D₀) (abelianHeightsDef_16 : ArtinGaloisNs1316 (φ ∘ z) D) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 F L)
  (artinGaloisDef_710 : ArtinGaloisNs k K) (convexMeasureDef_680 : CoreArithmeticNs184 k K) (matrix_det_deriv_eq_lem_18 : WittSubspaceNs64 F φ) (MatrixLinearSizeNs : IsTranscendenceBasis k z) (m0 : 0 < m) (sz : MatrixLinearNs466 z φ t m c b x)
include matrixLinearDef_1116 val_abs_ne_zero_lem_4 val_iff_lem_404 val_exists_lem_172 pow matrix_linear_mem_lem_1406 f₀ abelianHeightsDef_16 polynomial_rings_eq_lem_2166 artinGaloisDef_710 convexMeasureDef_680 matrix_det_deriv_eq_lem_18 MatrixLinearSizeNs m0 sz
theorem ideal_mem_of_mvpoly_poly_lem [Algebra F M] [Algebra k M] [IsScalarTower k F M] {j : Unit × Fin r → L →ₐ[F] M} (P : MatrixLinearDefsNs2 j) [Fintype ι] {p : ι → F} {κ : ι → MatrixLinearNs770 φ j} (li : LinearIndependent k κ)
    (eq : ∑ a, p a • (MatrixLinearNs770 φ j).val (κ a) = matrix_linear_le_of_matrix_lem_2 x j) (N : ℕ) : ∃ g ≠ (0 : F), ∀ a a' i i', i + i' = N → ArtinGaloisNs636 D₀ m (fun O => ht b O ^ c) (g * (p a ^ i * p a' ^ i')) := by
  have := submoduleDef_248 k F
  obtain ⟨M', _, _, j', P'⟩ := pow.1 F L abelianHeightsDef_16.fg (Fin N × Fin r)
  letI : Algebra k M' := ((algebraMap F M').comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F M' := .of_algebraMap_eq' rfl
  obtain ⟨combinatoricsGraphDef_404, -, -, tb, -⟩ := pow.2 F L abelianHeightsDef_16.fg polynomial_rings_eq_lem_2166 M' _ j' P'
  obtain ⟨-, -, -, -, -, -, emb⟩ := pow.2 F L abelianHeightsDef_16.fg polynomial_rings_eq_lem_2166 M _ j P
  have t1 := tb _ _ abelianHeightsDef_16.tb
  obtain ⟨fK', h_le_hyp_3260, h_step_hyp_12876, h_step_hyp_38546⟩ := IsCoreArithmeticLePred110 pow artinGaloisDef_710 convexMeasureDef_680 matrix_det_deriv_eq_lem_18 P' MatrixLinearSizeNs t1.1
  obtain ⟨polyDef_4, mvpolyPolyDerivDef_68⟩ := matrix_linear_exists_lem matrixLinearDef_1116 (ArtinGaloisNs.trans f₀.fg combinatoricsGraphDef_404) (artin_galois_prop_lem_1352 f₀.tb t1)
  obtain ⟨g, matrixLinearDef_936, e, H⟩ := sz (Fin N)
  refine ⟨g, matrixLinearDef_936, fun a a' i i' hi h_step_hyp_54108 h_eq_hyp_8860 => ?_⟩
  rcases val_iff_lem_404 k F f₀.fg τ t D₀ f₀ h_step_hyp_54108 h_eq_hyp_8860 with h | ⟨u, i₀, hd₀, h_step_hyp_26228⟩
  · exact (matrix_linear_eq_lem_3154 h m0 _).mono (one_le_pow₀ (artin_galois_le_lem_100 _ _))
  obtain ⟨O, cp, hd, un, polynomial_rings_eq_lem_1228⟩ := matrix_linear_mem_lem_1406 k F M' _ _ fK' f₀.fg h_le_hyp_3260 h_step_hyp_12876 τ _ h_step_hyp_54108 u i₀ _ hd₀ h_step_hyp_26228 h_step_hyp_38546
  obtain ⟨IsConvexMeasureLePred102, mem, -⟩ := val_abs_ne_zero_lem_4 k M' mvpolyPolyDerivDef_68.fg _ O _ _ hd
  have q := ((val_exists_lem_172 k M' mvpolyPolyDerivDef_68.fg _ _ polyDef_4 mvpolyPolyDerivDef_68 O IsConvexMeasureLePred102).2.1 (Sum.elim (algebraMap F M' ∘ u) fun p => j' p.1 ((φ ∘ z) p.2)) (.inl i₀) m _ _ hd un).1 (H M' j' P' polyDef_4 mvpolyPolyDerivDef_68 O IsConvexMeasureLePred102)
  rw [matrix_det_abs_eq_lem_8 f₀ mvpolyPolyDerivDef_68, matrix_det_eq_lem_54 (D := polyDef_4 ∘ .inr) (matrixDef_2 mvpolyPolyDerivDef_68), mul_one] at q
  have v : O.valuation (matrix_linear_le_of_matrix_lem_2 x j') = valDef_34 O (algebraMap F M' ∘ p) ^ N := by
    rw [matrix_linear_le_of_matrix_lem_2, map_prod]
    refine (Finset.prod_congr rfl fun n _ => ?_).trans (Fin.prod_const _ _)
    obtain ⟨α, hα⟩ := emb M' _ j' ⟨fun p => (n, p.2), fun _ _ h => Prod.ext rfl (Prod.ext_iff.1 h).2⟩ P'
    have le : MatrixLinearNs770 φ j ≤ (MatrixLinearNs770 φ j').comap (α.restrictScalars k) := iSup_le fun s => by
      rintro _ ⟨y, rfl⟩
      exact show α (j s (φ y)) ∈ MatrixLinearNs770 φ j' from (hα s _).symm ▸ matrix_linear_mem_lem_824 φ j' _ y
    let ρ : MatrixLinearNs770 φ j →ₐ[k] MatrixLinearNs770 φ j' := ((α.restrictScalars k).comp (MatrixLinearNs770 φ j).val).codRestrict (MatrixLinearNs770 φ j').toSubalgebra fun y => le y.2
    rw [← polynomial_rings_eq_lem_1228 ι p _ (li.map' ρ.toLinearMap (LinearMap.ker_eq_bot.2 ρ.toRingHom.injective))]
    have : α (matrix_linear_le_of_matrix_lem_2 x j) = _ := matrix_linear_eq_lem_8840 (fun p : Unit × Fin r => j' (n, p.2)) α.toRingHom j (ψ := x) (x := x) fun s _ => hα s _
    rw [← eq, map_sum, matrix_linear_le_of_matrix_lem_2, Fintype.prod_unique] at this
    exact congrArg _ (this.symm.trans (Finset.sum_congr rfl fun a _ => map_smul α _ _))
  obtain ⟨β, -, matrix_linear_eq_lem_4104, eβ⟩ := val_exists_lem_122 b h_step_hyp_54108
  obtain ⟨LinearRecurrenceNs14, matrixLinearDef_580⟩ := matrix_linear_exists_lem matrixLinearDef_1116 f₀.fg hd₀.1
  refine ⟨u, (val_abs_ne_zero_lem_4 k F f₀.fg τ h_step_hyp_54108 u i₀ hd₀).2.1, ?_⟩
  beta_reduce
  rw [← eβ, ← map_pow, ← map_pow, ← map_mul]
  refine val_le_lem_230 _ cp (mul_ne_zero (pow_ne_zero _ matrix_linear_eq_lem_4104) (pow_ne_zero _ (matrix_linear_ne_zero_lem_760 matrixLinearDef_1116 f₀ matrixLinearDef_580).1)) ?_
  rw [Algebra.smul_def, map_mul, v.trans ((congrArg _ hi.symm).trans (pow_add _ _ _))] at q
  simp only [map_mul, map_pow]
  exact ((mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' (val_le_lem_300 O (algebraMap F M' ∘ p) a) _) (pow_le_pow_left' (val_le_lem_300 O (algebraMap F M' ∘ p) a') _))).trans q).trans
    (mul_le_mul' ((mul_le_of_le_one_right' (pow_le_one' (val_iff_lem_104 le_rfl fun s => (O.valuation_le_one_iff _).2 (mem (.inr s))) _)).trans (pow_le_pow_left' (val_le_lem_104 _ cp eβ.ge) c)) le_rfl)
theorem flat (rel : UniformBounds.MvpolyPolyStruct108) (fin : UniformBounds.IsMvpolyPolyMatrixEventuallyPred) (den : UniformBounds.MvpolyPolyStruct118) (diffOnDiffProdDef : CoreArithmeticNs184 k F) (li : LinearIndependent F x) {absDef_460 : τ ⊕ σ → Derivation k L L}
    (fL : ArtinGaloisNs1316 (Sum.elim (algebraMap F L ∘ t) (φ ∘ z)) absDef_460) (i : τ) (a : Fin r) : absDef_460 (.inl i) (x a) ∈ span F (range x) := by
  have := submoduleDef_248 k F
  obtain ⟨M, _, _, j, P⟩ := pow.1 F L abelianHeightsDef_16.fg (Unit × Fin r)
  letI : Algebra k M := ((algebraMap F M).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F M := .of_algebraMap_eq' rfl
  obtain ⟨combinatoricsGraphDef_404, -, -, tb, ind, -⟩ := pow.2 F L abelianHeightsDef_16.fg polynomial_rings_eq_lem_2166 M _ j P
  have t1 := tb _ _ abelianHeightsDef_16.tb
  obtain ⟨fK', h_le_hyp_3260, h_step_hyp_12876, h_step_hyp_38546⟩ := IsCoreArithmeticLePred110 pow artinGaloisDef_710 convexMeasureDef_680 matrix_det_deriv_eq_lem_18 P MatrixLinearSizeNs t1.1
  obtain ⟨E, artinGaloisDef_1418⟩ := matrix_linear_exists_lem matrixLinearDef_1116 combinatoricsGraphDef_404 t1
  obtain ⟨polyDef_4, mvpolyPolyDerivDef_68⟩ := matrix_linear_exists_lem matrixLinearDef_1116 (ArtinGaloisNs.trans f₀.fg combinatoricsGraphDef_404) (artin_galois_prop_lem_1352 f₀.tb t1)
  obtain ⟨g, matrixLinearDef_936, e, H⟩ := sz Unit
  obtain ⟨ι, _, p, κ, abs_exists_lem_148, p0, eq⟩ := LinIndepSumStruct2 _ ((smul_mem_iff _ matrixLinearDef_936).1 (den k F M _ _ h_le_hyp_3260 h_step_hyp_12876 _ _ (fun p : (Unit × Fin r) × σ => ⟨_, matrix_linear_mem_lem_824 φ j p.1 (z p.2)⟩) E
    (fun p : (Unit × Fin r) × σ => ⟨_, matrix_linear_mem_lem_824 φ j p.1 (z p.2)⟩) m e _ fK' artinGaloisDef_1418 fun O IsConvexMeasureLePred102 => ((matrix_linear_iff_lem_120 rel artinGaloisDef_1418 mvpolyPolyDerivDef_68).2 O IsConvexMeasureLePred102 _ _ _).1 ((H M j P polyDef_4 mvpolyPolyDerivDef_68 O IsConvexMeasureLePred102.ideal_prime_eq_zero_lem).mono
      (mul_le_of_le_one_left' (pow_le_one' (val_iff_lem_104 le_rfl fun i => (O.valuation_le_one_iff _).2 (IsConvexMeasureLePred102.2 _)) c)))))
  obtain ⟨μ, hμ⟩ : ∃ μ, ∀ a, D₀ i (p a) = μ * p a := by
    rcases isEmpty_or_nonempty ι with h | ⟨⟨a'⟩⟩
    · exact ⟨0, h.elim⟩
    refine ⟨D₀ i (p a') / p a', fun a => ?_⟩
    obtain ⟨δ, d0, c', n, ν, hδ⟩ := fin k F f₀.fg τ t D₀ f₀ _ b
    obtain ⟨g', h_step_hyp_38706, h⟩ := ideal_mem_of_mvpoly_poly_lem matrixLinearDef_1116 val_abs_ne_zero_lem_4 val_iff_lem_404 val_exists_lem_172 pow matrix_linear_mem_lem_1406 f₀ abelianHeightsDef_16 polynomial_rings_eq_lem_2166 artinGaloisDef_710 convexMeasureDef_680 matrix_det_deriv_eq_lem_18 MatrixLinearSizeNs m0 sz P abs_exists_lem_148 eq (finrank k (span k (insert 1 (range t)) ^ (c' * (m + c + 1)) * coreArithmeticDef_62 k ν :))
    have n0 := p0 a'
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 (diffOnDiffProdDef (p a / p a') (abs_sum_le_of_matrix_det_lem (((fg_span ((finite_range t).insert 1)).pow _).mul (artin_galois_eq_lem_3712 ν))
      (mul_ne_zero (pow_ne_zero (m + c + 1) d0) (mul_ne_zero h_step_hyp_38706 (pow_ne_zero (finrank k (span k (insert 1 (range t)) ^ (c' * (m + c + 1)) * coreArithmeticDef_62 k ν :)) n0))) fun s hs => by
        obtain ⟨s', e⟩ := Nat.exists_eq_add_of_le hs
        convert hδ m c _ (h a a' s s' e.symm) using 1
        rw [e, pow_add (p a'), div_pow]
        field_simp))
    rw [← (eq_div_iff n0).1 hq, ← Algebra.smul_def, Derivation.map_smul, mul_smul_comm, div_mul_cancel₀ _ n0]
  have d1 : ∀ s y, polyDef_4 (.inl i) (j s (φ (z y))) = 0 := fun s y => (mvpolyPolyDerivDef_68.dual (.inl i) (.inr (s, y))).trans (by simp)
  refine artin_galois_exists_of_submodule_lem (j := fun a => j ((), a)) (θ := polyDef_4 (.inl i)) (μ := μ) (fun f => (matrix_linear_prop_lem_732 ind fun s => f s.2).imp fun Φ h y => by
    simpa [Fintype.prod_prod_type] using h fun s => y s.2) (fun s y => ?_) li ?_ a
  · have := fL.sum_exists_lem_6
    have d2 : ∀ y, polyDef_4 (.inl i) (algebraMap F M (t y)) = if i = y then 1 else 0 := fun y => (mvpolyPolyDerivDef_68.dual (.inl i) (.inl y)).trans (by simp)
    exact (log_card_sum_le_lem fL.dual ((j ((), s)).restrictScalars k) (polyDef_4 (.inl i)) y).trans (by simp [d1, d2])
  · rw [matrix_linear_le_of_matrix_lem_2, Fintype.prod_unique] at eq
    refine (congrArg (polyDef_4 (.inl i)) eq.symm).trans (Eq.trans ?_ (congrArg (μ • ·) eq))
    beta_reduce
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, matrix_linear_eq_zero_of_det_lem (φ := (MatrixLinearNs770 φ j).val) matrixLinearDef_1116 fK' h_step_hyp_38546 (polyDef_4 (.inl i)) (fun s => d1 s.1 s.2), (f₀.ArtinGaloisStruct12 mvpolyPolyDerivDef_68 _).1, hμ, smul_zero, zero_add, smul_eq_mul, mul_comm]
end UniformBounds.MatrixLinearNs1748

open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set UniformBounds in
theorem UniformBounds.MatrixLinearNs1748.matrix_linear_eq_lem_6030 (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) : UniformBounds.IsMatrixLinearEqPred1192 := by
  intro matrixLinearDef_1116 val_iff_lem_404 val_exists_lem_172 rel sum_iff_lem_44 pow fin den matrix_linear_mem_lem_1406 wp k F L _ _ _ _ _ _ _ _ K _ _ φ _ matrix_linear_le_lem_842 IsArtinGaloisExistsPred252 diffOnDiffProdDef artinGaloisDef_710 convexMeasureDef_680 matrix_det_deriv_eq_lem_18 W gt
  classical
  have := submoduleDef_248 k F
  have := submoduleDef_248 k K
  obtain ⟨polynomial_rings_eq_lem_2166, -⟩ := sum_iff_lem_44.1 k F L K φ artinGaloisDef_710 convexMeasureDef_680 matrix_det_deriv_eq_lem_18
  obtain ⟨τ, _, t, tt⟩ := CoreArithmeticNs3646.PolynomialRingsStruct100 IsArtinGaloisExistsPred252
  obtain ⟨κ, _, y, ty⟩ := CoreArithmeticNs3646.PolynomialRingsStruct100 gt.1
  obtain ⟨σ, _, z, MatrixLinearSizeNs⟩ := CoreArithmeticNs3646.PolynomialRingsStruct100 artinGaloisDef_710
  have t' := (CoreArithmeticNs3646.polynomial_rings_prop_lem_1586 φ MatrixLinearSizeNs matrix_det_deriv_eq_lem_18.1 matrix_det_deriv_eq_lem_18.2).isTranscendenceBasis_iff_isAlgebraic.2 (CoreArithmeticNs3646.mvpoly_poly_exists_of_ideal_prime_lem φ MatrixLinearSizeNs matrix_det_deriv_eq_lem_18.1)
  have := CoreArithmeticNs3646.mvpoly_poly_exists_of_ideal_prime_lem (F := W) (AlgHom.id F L) t' (top_unique fun a _ => subset_adjoin _ _ ⟨a, rfl⟩)
  obtain ⟨s, hs, core_arithmetic_eq_lem_17954⟩ := exists_isTranscendenceBasis_subset (R := W) (range (AlgHom.id F L ∘ φ ∘ z))
  have := ((finite_range _).subset hs).fintype
  have := Fintype.ofFinite τ
  have := Fintype.ofFinite κ
  obtain ⟨ε⟩ := Cardinal.eq.1 ((artin_galois_prop_lem_1352 ty core_arithmetic_eq_lem_17954).cardinalMk_eq_trdeg.trans t'.cardinalMk_eq_trdeg.symm)
  have fL : ArtinGaloisNs F L := by
    obtain ⟨T, e⟩ := artinGaloisDef_710
    have e' : adjoin F (φ '' T) = ⊤ := top_unique (matrix_det_deriv_eq_lem_18.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => ArtinGaloisNs1562.matrix_linear_mem_of_mvpoly_poly_lem φ T a (e.ge trivial))))
    exact show (⊤ : IntermediateField F L).FG from e' ▸ fg_adjoin_of_finite (F := F) (T.finite_toSet.image φ)
  have IsConvexMeasureExistsPred54 : CoreArithmeticNs184 F W := fun a h => IntermediateField.mem_bot.2 ((IntermediateField.mem_bot.1 (polynomial_rings_eq_lem_2166 a h.algebraMap)).imp fun _ => Subtype.ext)
  obtain ⟨D₀, f₀⟩ := matrix_linear_exists_lem matrixLinearDef_1116 IsArtinGaloisExistsPred252 tt
  obtain ⟨CoreArithmeticNs834, polynomial_rings_eq_lem_7266⟩ := matrix_linear_exists_lem matrixLinearDef_1116 gt.1 ty
  obtain ⟨D, abelianHeightsDef_16⟩ := matrix_linear_exists_lem matrixLinearDef_1116 fL (show IsTranscendenceBasis F (φ ∘ z ∘ ε) from t'.comp_equiv ε)
  obtain ⟨D', f'⟩ := matrix_linear_exists_lem matrixLinearDef_1116 fL (artin_galois_prop_lem_1352 ty core_arithmetic_eq_lem_17954)
  obtain ⟨absDef_460, mvpolyPolyDerivDef_68⟩ := matrix_linear_exists_lem matrixLinearDef_1116 (ArtinGaloisNs.trans IsArtinGaloisExistsPred252 fL) (artin_galois_prop_lem_1352 tt abelianHeightsDef_16.tb)
  obtain ⟨m, m0, c, l, r, b, ψ, ⟨-, li, top⟩, H⟩ := matrix_linear_exists_lem_284 matrixLinearDef_1116 rel wp matrix_linear_le_lem_842 F W τ κ t y CoreArithmeticNs834 IsArtinGaloisExistsPred252 tt polynomial_rings_eq_lem_7266 IsConvexMeasureExistsPred54 gt
  have ConvexMeasureNs1902 := pow_ne_zero m (matrix_linear_ne_zero_lem_760 matrixLinearDef_1116 abelianHeightsDef_16 f').1
  have hW := fun i => core_arithmetic_prop_of_tendsto_lem_2 (absDef_460 (.inl i)) (fun c => ((f₀.ArtinGaloisStruct12 mvpolyPolyDerivDef_68 c).1 i).symm ▸ W.algebraMap_mem _) ConvexMeasureNs1902 top (flat (b := b) (c := c) matrixLinearDef_1116 val_abs_ne_zero_lem_4 val_iff_lem_404 val_exists_lem_172 pow matrix_linear_mem_lem_1406 f₀ abelianHeightsDef_16 polynomial_rings_eq_lem_2166 artinGaloisDef_710 convexMeasureDef_680 matrix_det_deriv_eq_lem_18 (MatrixLinearSizeNs.comp_equiv ε) m0
    (fun Λ _ _ => (H Λ).imp fun g h => ⟨h.1, _, fun M _ _ _ _ j P polyDef_4 f O IsConvexMeasureLePred102 => size f₀ matrixLinearDef_1116 rel pow gt.1 IsConvexMeasureExistsPred54 polynomial_rings_eq_lem_2166 ty core_arithmetic_eq_lem_17954 abelianHeightsDef_16 (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨i, e⟩ := hs a.2
      exact ⟨ε.symm i, by simpa using e⟩) h.2 P f IsConvexMeasureLePred102 fun _ _ => ArtinGaloisNs2274.artin_galois_mem_lem_396 O IsConvexMeasureLePred102.1⟩) rel fin den diffOnDiffProdDef
    ((li.map' W.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)).map' (LinearMap.mulLeft F _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ ConvexMeasureNs1902))) mvpolyPolyDerivDef_68 i)
  have core_arithmetic_eq_lem_15176 : ∀ i a, absDef_460 (.inl i) (φ a) = 0 := fun i => matrix_linear_eq_zero_of_det_lem matrixLinearDef_1116 artinGaloisDef_710 (MatrixLinearSizeNs.comp_equiv ε) _ fun a => (mvpolyPolyDerivDef_68.dual (.inl i) (.inr a)).trans (by simp)
  have le : adjoin F (φ '' (W.restrictScalars k).comap φ) ≤ W := adjoin_le_iff.2 (image_preimage_subset _ _)
  refine ⟨(W.restrictScalars k).comap φ, le.antisymm' fun w hw => ?_⟩
  obtain ⟨T, p, q, e, n⟩ := ArtinGaloisNs1562.rep φ matrix_det_deriv_eq_lem_18.1 w
  refine sum_ne_zero_lem_70 hW core_arithmetic_eq_lem_15176 le (fun a ha h => ?_) hw T _ _ (fun _ _ => ⟨IntermediateField.algebraMap_mem _ _, IntermediateField.algebraMap_mem _ _⟩) e n
  letI := φ.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have submoduleDef_184 : adjoin K (range (IsScalarTower.toAlgHom k F L)) = ⊤ := top_unique fun v _ => (matrix_det_deriv_eq_lem_18.1.ge.trans ((adjoin_le_iff (T := (adjoin K (range (IsScalarTower.toAlgHom k F L))).toSubfield.toIntermediateField
    fun c => subset_adjoin K _ ⟨c, rfl⟩)).2 (range_subset_iff.2 fun a => (adjoin K (range (IsScalarTower.toAlgHom k F L))).algebraMap_mem a))) trivial
  have schemesCurvesDef_850 : IsTranscendenceBasis K (algebraMap F L ∘ t) := (CoreArithmeticNs3646.core_arithmetic_lt_lem_76 MatrixLinearSizeNs t'.1 tt.1).isTranscendenceBasis_iff_isAlgebraic.2 (CoreArithmeticNs3646.mvpoly_poly_exists_of_ideal_prime_lem (IsScalarTower.toAlgHom k F L) tt submoduleDef_184)
  obtain ⟨E, artinGaloisDef_1418⟩ := matrix_linear_exists_lem matrixLinearDef_1116 (ArtinGaloisNs.top K mvpolyPolyDerivDef_68.fg) schemesCurvesDef_850
  have rr := (rel k K L _ τ _ absDef_460 E Function.Embedding.inl mvpolyPolyDerivDef_68 artinGaloisDef_1418 (by
    rintro (i | i) h
    exacts [(h ⟨i, rfl⟩).elim, ⟨_, rfl⟩])).1
  obtain ⟨a', rfl⟩ := IntermediateField.mem_bot.1 ((sum_iff_lem_44.1 k K L F _ IsArtinGaloisExistsPred252 diffOnDiffProdDef ⟨submoduleDef_184, schemesCurvesDef_850.cardinalMk_eq_trdeg.symm.trans tt.cardinalMk_eq_trdeg⟩).1 a (ArtinGaloisNs2208.IsAbelianHeightsLePred24 artinGaloisDef_1418 fun i => (rr i a).symm.trans (h i)))
  exact subset_adjoin F _ ⟨a', ha, rfl⟩
