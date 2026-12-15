import Proofs.ArtinGalois.HMatrixLinearExists
import Proofs.LinearRecurrence.LinearRecurrenceNs98ArtinGaloisEq
import Proofs.ComplexAnalytic.LComplexAnalyticExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.MatrixLinearNs1606
open Matrix Complex PureShimura.L PureShimura.MatrixLinearNs806.LinearRecurrenceNs98
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem matrix_sum_eq_lem_132 {n : ℕ} {L : MatrixMatrixSumStruct n} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : IsPolynomialRingsEqPred490 n R) :
    φ.mapMatrix (ad L R x) = ad L S (φ ∘ x) := Matrix.ext fun i j => by
  simp only [RingHom.mapMatrix_apply, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul,
    map_intCast, Function.comp_apply]
theorem ideal_prop_lem_46 (h : y ∈ D.X) {g : CoreArithmeticNs1920 D.n ℚ} (hm : MatrixLinearNs2814 D.L (g.map (Rat.cast : ℚ → ℂ)))
    (u : IsUnit (g.map (Rat.cast : ℚ → ℂ))) (fx : submoduleMatrixMatrixDef_2 g *ᵥ y = y) : D.MatrixLinearNs62 D g := by
  replace u : IsUnit g := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero
    (((Rat.castHom ℂ).map_det _).symm.trans (by rw [z, map_zero])))
  obtain ⟨g', hg⟩ := u.exists_right_inv
  exact ⟨(rank_of_isUnit _ u).trans (Fintype.card_fin _), rfl, artin_galois_eq_lem_9362 (Rat.castHom ℂ) hm, fun x m =>
    (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image (submoduleMatrixMatrixDef_2 g *ᵥ ·)
      (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := matrix_linear_nonempty_lem_12 D.L) ⟨y, h, fx⟩
      (Set.image_subset_iff.2 fun z b => MatrixLinearNs2814.matrix_linear_nonempty_lem_12 (g := submoduleMatrixMatrixDef_2 g) (artin_galois_eq_lem_9362 ofRealHom ((congrArg (MatrixLinearNs2814 D.L) (Matrix.ext fun i j =>
        ofReal_ratCast (g i j))).mpr hm)) (g' := submoduleMatrixMatrixDef_2 g') (by rw [← matrix_eq_lem_2850, hg, matrix_eq_lem_870])
        (connectedComponentIn_subset _ _ b)) ⟨x, m, rfl⟩)⟩
def complex_analytic_eq_lem_4 (a s : ℂ) : ℂ := a * ((s * s - s) / 2) + a⁻¹ * ((s + s * s) / 2) + (1 - s * s)
theorem artin_galois_eq_lem_2280 (a : ℂ) {s : ℂ} {v : IsPolynomialRingsEqPred490 D.n ℂ} (e : IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y) *ᵥ v = s • v) : core_arithmetic_le_lem_90 D y a *ᵥ v = complex_analytic_eq_lem_4 a s • v := by
  simp only [core_arithmetic_le_lem_90, core_arithmetic_iff_lem_1020, core_arithmetic_eq_lem_25652, coreArithmeticDef_2384, coreArithmeticDef_1290, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, e,
    mulVec_smul, complex_analytic_eq_lem_4]
  module
theorem artin_galois_eq_lem_8594 (a : ℂ) {M : CoreArithmeticNs1920 D.n ℂ} (c : Commute M (D.artinGaloisDef_152 y)) : Commute M (core_arithmetic_le_lem_90 D y a) := by
  have c1 : Commute _ (D.pm y) := ((c.smul_right I).sub_right (c.pow_right 2)).smul_right _
  have c2 : Commute _ (D.mvpoly_poly_coeff_ne_zero_lem y) := (((c.smul_right I).add_right (c.pow_right 2)).smul_right _).neg_right
  exact ((c2.smul_right a).add_right (c1.smul_right _)).add_right (((Commute.one_right M).sub_right c2).sub_right c1)
theorem matrix_linear_eq_lem_4300 {n : ℕ} {H M M' : CoreArithmeticNs1920 n ℂ} (h : H * H * H = H)
    (e : ∀ s : ℂ, s = 0 ∨ s = 1 ∨ s = -1 → ∀ v, H *ᵥ v = s • v → M *ᵥ v = M' *ᵥ v) : M = M' := ext_iff_mulVec.2 fun v => by
  have h' : H *ᵥ H *ᵥ H *ᵥ v = H *ᵥ v := by rw [mulVec_mulVec, mulVec_mulVec, h]
  have e0 := e 0 (.inl rfl) (v - H *ᵥ H *ᵥ v) (by rw [mulVec_sub, h', sub_self, zero_smul])
  have e1 := e 1 (.inr (.inl rfl)) (H *ᵥ H *ᵥ v + H *ᵥ v) (by rw [mulVec_add, h', one_smul, add_comm])
  have e2 := e (-1) (.inr (.inr rfl)) (H *ᵥ H *ᵥ v - H *ᵥ v) (by rw [mulVec_sub, h', neg_one_smul, neg_sub])
  simp only [mulVec_add, mulVec_sub] at e0 e1 e2
  linear_combination (norm := module) e0 + (2⁻¹ : ℂ) • e1 + (2⁻¹ : ℂ) • e2
theorem linear_recurrence_eq_lem_222 (h : y ∈ D.X) {a : ℂ} (a0 : a ≠ 0) : MatrixLinearNs2814 D.L (core_arithmetic_le_lem_90 D y a) ∧ core_arithmetic_le_lem_90 D y a * core_arithmetic_le_lem_90 D y a⁻¹ = 1 := by
  have c : CoreArithmeticNs158 D.L (mvpoly_poly_eq_lem_10 y) := core_arithmetic_eq_lem_23454 (connectedComponentIn_subset _ _ h)
  refine ⟨fun z => matrix_linear_eq_lem_4300 c fun s m x e => ?_, matrix_linear_eq_lem_4300 c fun s m x e => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 z, matrix_eq_lem_1910 (_ *ᵥ z), mulVec_neg, mulVec_mulVec, mulVec_mulVec z]
    refine congrArg (fun M => -(M *ᵥ z)) (matrix_linear_eq_lem_4300 c fun t m' w e' => ?_)
    have k : IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y) *ᵥ ad D.L ℂ x *ᵥ w = (s + t) • ad D.L ℂ x *ᵥ w := by
      rw [mulVec_mulVec, ← eq_sub_iff_add_eq.1 (core_arithmetic_eq_lem_17396 (mvpoly_poly_eq_lem_10 y) x), add_mulVec, ← mulVec_mulVec, e, e', matrix_linear_eq_zero_lem_1314, smul_mulVec,
        mulVec_smul, add_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, artin_galois_eq_lem_2280 a e, artin_galois_eq_lem_2280 a e', artin_galois_eq_lem_2280 a k, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, smul_smul]
    obtain z0 | z0 := eq_or_ne (ad D.L ℂ x *ᵥ w) 0
    · rw [z0, smul_zero, smul_zero]
    have := congrArg (· *ᵥ ad D.L ℂ x *ᵥ w) c
    simp only [← mulVec_mulVec, k, mulVec_smul, smul_smul] at this
    replace this := smul_left_injective ℂ z0 this
    congr 1
    rcases m with rfl | rfl | rfl <;> rcases m' with rfl | rfl | rfl <;>
      first | (norm_num [complex_analytic_eq_lem_4, a0]; done) | (norm_num at this)
  · rw [← mulVec_mulVec, artin_galois_eq_lem_2280 _ e, mulVec_smul, artin_galois_eq_lem_2280 _ e, smul_smul, one_mulVec]
    rcases m with rfl | rfl | rfl <;> norm_num [complex_analytic_eq_lem_4, a0]
theorem artin_galois_eq_zero_lem_166 (c : D.CombinatoricsGraphNs366 y) (σ : ℂ ≃+* ℂ) : D.artinGaloisDef_152 y *ᵥ (σ ∘ mvpoly_poly_eq_lem_10 y) = 0 := by
  have M := (matrix_linear_eq_lem_13516 c.1).2.2
  refine (Submodule.span_le (p := LinearMap.ker (D.artinGaloisDef_152 y).mulVecLin)).2 ?_ (convex_measure_iff_lem_52.2 fun φ => matrix_linear_iff_lem_1258.1 M
    (φ ∘ₗ (σ.toRingHom.comp ofRealHom).toRatAlgHom.toLinearMap) : σ ∘ mvpoly_poly_eq_lem_10 y ∈ core_arithmetic_le_lem (D.submoduleDef_14 y))
  rintro _ ⟨t, k, rfl⟩
  show D.artinGaloisDef_152 y *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 t) = 0
  rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158, submodule_iff_lem_168 c.2 y M _ (submodule_iff_lem_144 k)]
  exact funext fun _ => rfl
theorem artin_galois_eq_lem_5812 (c : D.CombinatoricsGraphNs366 y) (i : Fin D.n) : IsIntegral ℚ (mvpoly_poly_eq_lem_10 y i) := by
  have M := matrix_linear_eq_lem_13516 c.1
  have p : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ c.1
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := complex_analytic_exists_of_submodule_lem (D.submoduleDef_14 y) (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (complex_analytic_eq_zero_lem_56 (abelian_heights_eq_lem_404 M) _ (submodule_iff_lem_144 a) (complex_analytic_eq_zero_lem_58 k)) j)) ((matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ *ᵥ Pi.single i 1)
  have e := complex_analytic_eq_zero_lem_58 polynomial_rings_eq_lem_4406 y M.2.2
  rw [matrix_linear_eq_lem_2948, show matrix_linear_prop_of_prime_lem_26 (_ - b) = matrix_linear_prop_of_prime_lem_26 _ - matrix_linear_prop_of_prime_lem_26 b from funext fun _ => Rat.cast_sub _ _, mulVec_sub, dotProduct_sub,
    sub_eq_zero, matrix_linear_eq_lem_12614 y (matrix_linear_prop_of_prime_lem_26 b), show matrix_linear_mem_lem_2370 D.L ℝ = submoduleMatrixMatrixDef_2 (matrix_linear_mem_lem_2370 D.L ℚ) from Matrix.ext fun i j => by simp [matrix_linear_mem_lem_2370, submoduleMatrixMatrixDef_2], matrix_eq_lem_1592,
    mulVec_mulVec, mul_nonsing_inv _ (det_ne_zero_lem_14 p).isUnit, one_mulVec, show matrix_linear_prop_of_prime_lem_26 (Pi.single i 1) = Pi.single i 1 from
      funext fun j => by simp [matrix_linear_prop_of_prime_lem_26, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)], dotProduct_single_one] at e
  have IsCoreArithmeticLtPred24 := matrix_linear_eq_lem_4996 (L := D.L) y (matrix_linear_prop_of_prime_lem_26 b)
  rw [submodule_iff_lem_168 c.2 y M.2.2 _ (submodule_iff_lem_144 mvpoly_poly_eq_lem_1986), sum_eq_zero_lem_176, matrix_eq_lem_2154] at IsCoreArithmeticLtPred24
  rw [matrix_eq_lem_2154] at e
  generalize ad D.L ℚ b = A at e IsCoreArithmeticLtPred24
  have r : (ad D.L ℝ y * submoduleMatrixMatrixDef_2 A) * (ad D.L ℝ y * submoduleMatrixMatrixDef_2 A) * (ad D.L ℝ y * submoduleMatrixMatrixDef_2 A) = submoduleMatrixMatrixDef_2 (-(A * A)) * (ad D.L ℝ y * submoduleMatrixMatrixDef_2 A) := by
    have k : Commute (ad D.L ℝ y) (submoduleMatrixMatrixDef_2 A) := sub_eq_zero.1 IsCoreArithmeticLtPred24.symm
    rw [← pow_three', k.mul_pow, p.1, show submoduleMatrixMatrixDef_2 (-(A * A)) = -(submoduleMatrixMatrixDef_2 A * submoduleMatrixMatrixDef_2 A) from
      (map_neg (Rat.castHom ℝ).mapMatrix _).trans (congrArg _ (matrix_eq_lem_2850 _ _)), neg_mul, neg_mul, ← mul_assoc,
      ← (k.mul_right k).eq]
    noncomm_ring
  generalize ad D.L ℝ y * submoduleMatrixMatrixDef_2 A = T at e r
  rw [show mvpoly_poly_eq_lem_10 y i = (T.map ofRealHom).trace from (congrArg ofReal e).trans (AddMonoidHom.map_trace ofRealHom T),
    trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun μ m => ?_
  obtain ⟨v, v0, core_arithmetic_eq_lem_15176⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ μ).symm.trans (Polynomial.isRoot_of_mem_roots m))
  replace core_arithmetic_eq_lem_15176 : T.map ofRealHom *ᵥ v = μ • v := by
    rw [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec] at core_arithmetic_eq_lem_15176
    exact core_arithmetic_eq_lem_15176.symm
  obtain rfl | core_arithmetic_ne_zero_lem_264 := eq_or_ne μ 0
  · exact isIntegral_zero
  have k := congrArg (fun M : CoreArithmeticNs1920 D.n ℝ => M.map ofRealHom *ᵥ v) r
  simp only [Matrix.map_mul, ← mulVec_mulVec, core_arithmetic_eq_lem_15176, mulVec_smul] at k
  replace k : (-(A * A)).map (Rat.cast : ℚ → ℂ) *ᵥ v = (μ ^ 2) • v := by
    rw [pow_two, mul_smul, smul_right_injective _ core_arithmetic_ne_zero_lem_264 k]
    exact congrArg (· *ᵥ v) (Matrix.ext fun i j => (ofReal_ratCast _).symm)
  refine IsIntegral.of_pow two_pos ⟨_, (-(A * A)).charpoly_monic, (smul_eq_zero.1 ((ev k _).symm.trans ?_)).resolve_right v0⟩
  rw [aeval_self_charpoly, Matrix.map_zero _ Rat.cast_zero, zero_mulVec]

theorem tor (artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) : IsFinrankNcardAbsLePred8 := by
  intro D y c
  classical
  obtain ⟨K, _, _, matrix_eq_lem_622, matrix_linear_eventually_of_submodule_lem_4⟩ : ∃ K : AlgClosureLoc10, FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ I ∈ K ∧ ∀ i, mvpoly_poly_eq_lem_10 y i ∈ K := by
    have it : ∀ o : Option (Fin D.n), IsIntegral ℚ (o.elim I (mvpoly_poly_eq_lem_10 y)) := fun o => by
      cases o
      · exact IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)
      · exact artin_galois_eq_lem_5812 c _
    obtain ⟨f, hf⟩ : ∃ f : Polynomial ℚ, ∀ o : Option (Fin D.n), o.elim I (mvpoly_poly_eq_lem_10 y) ∈ f.rootSet ℂ :=
      ⟨∏ o : Option (Fin D.n), minpoly ℚ (o.elim I (mvpoly_poly_eq_lem_10 y)), fun o => (Polynomial.mem_rootSet_of_ne
        (Finset.prod_ne_zero_iff.2 fun o _ => minpoly.ne_zero (it o))).2 (by
          rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ o) (minpoly.aeval _ _))⟩
    have := IntermediateField.adjoin_rootSet_isSplittingField (L := ℂ) (p := f) (IsAlgClosed.splits _)
    have := Polynomial.IsSplittingField.finiteDimensional (IntermediateField.adjoin ℚ (f.rootSet ℂ)) f
    have := Normal.of_isSplittingField (E := IntermediateField.adjoin ℚ (f.rootSet ℂ)) f
    exact ⟨IntermediateField.adjoin ℚ (f.rootSet ℂ), inferInstance, {}, IntermediateField.subset_adjoin _ _ (hf none),
      fun i => IntermediateField.subset_adjoin _ _ (hf (some i))⟩
  let ι : CoreArithmeticNs1920 D.n K →+* CoreArithmeticNs1920 D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have matrix_linear_le_lem_2338 : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have abelianHeightsDef_526 : D.artinGaloisDef_152 y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, matrix_linear_eventually_of_submodule_lem_4 i⟩, matrix_sum_eq_lem_132 _ _⟩
  have linear_recurrence_eq_lem_500 : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.mvpoly_poly_coeff_ne_zero_lem y ∈ ι.range := neg_mem (matrix_linear_le_lem_2338 _ linear_recurrence_eq_lem_500 _ (add_mem (matrix_linear_le_lem_2338 _ matrix_eq_lem_622 _ abelianHeightsDef_526) (pow_mem abelianHeightsDef_526 2)))
  have r2 : D.pm y ∈ ι.range := matrix_linear_le_lem_2338 _ linear_recurrence_eq_lem_500 _ (sub_mem (matrix_linear_le_lem_2338 _ matrix_eq_lem_622 _ abelianHeightsDef_526) (pow_mem abelianHeightsDef_526 2))
  have en : ∀ M ∈ ι.range, ∀ i j, M i j ∈ K := fun _ ⟨M, e⟩ i j => e ▸ (M i j).2
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (artinGaloisDef_260 K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm : ∀ (σ : ℂ ≃+* ℂ) a b, Commute ((core_arithmetic_le_lem_90 D y a).map σ) (core_arithmetic_le_lem_90 D y b) := fun σ a b => by
    have k : Commute (σ.symm.mapMatrix (D.artinGaloisDef_152 y)) (D.artinGaloisDef_152 y) := by
      have := matrix_linear_eq_lem_4996 (L := D.L) (mvpoly_poly_eq_lem_10 y) (σ.symm ∘ mvpoly_poly_eq_lem_10 y)
      rw [show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ _ = 0 from artin_galois_eq_zero_lem_166 c _, sum_eq_zero_lem_176] at this
      exact (congrArg (Commute · _) (matrix_sum_eq_lem_132 σ.symm.toRingHom (mvpoly_poly_eq_lem_10 y))).mpr (sub_eq_zero.1 this.symm).symm
    exact artin_galois_eq_lem_8594 b ((congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((artin_galois_eq_lem_8594 a k).map σ.mapMatrix).symm)
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ : ∃ l : List (K ≃ₐ[ℚ] K), l.Nodup ∧ ∀ τ, τ ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun τ => Finset.mem_toList.2 (Finset.mem_univ τ)⟩
  refine ⟨K, l.map s, inferInstance, inferInstance, fun i j => ⟨en _ r1 i j, en _ r2 i j⟩, fun τ => ?_, cm,
    fun a matrixLinearDef_800 a0 => ?_⟩
  · obtain ⟨i, p, rfl⟩ := List.getElem_of_mem (sqrtNormIntegralDef τ)
    refine ⟨⟨i, by simpa using p⟩, fun a => by simp [hs], fun j k => Fin.ext ((l1.getElem_inj_iff (hi := by
      simpa using j.2) (hj := p)).1 (AlgEquiv.ext fun a => Subtype.ext (by simpa [hs] using k a)))⟩
  obtain ⟨m, hm⟩ : core_arithmetic_le_lem_90 D y a ∈ ι.range := add_mem (add_mem (matrix_linear_le_lem_2338 _ matrixLinearDef_800 _ r1) (matrix_linear_le_lem_2338 _ (inv_mem matrixLinearDef_800) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (core_arithmetic_le_lem_90 D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (sqrtNormIntegralDef τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, sqrtNormIntegralDef _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ : MatrixLinearNs2814 D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y := by
    rw [eg]
    refine List.prod_induction (fun M => MatrixLinearNs2814 D.L M ∧ IsUnit M ∧ M *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := linear_recurrence_eq_lem_222 c.1 a0
    have z : core_arithmetic_le_lem_90 D y a *ᵥ (σ.symm ∘ mvpoly_poly_eq_lem_10 y) = σ.symm ∘ mvpoly_poly_eq_lem_10 y := by
      rw [artin_galois_eq_lem_2280 a (s := 0) (by rw [IsPolyCoeffNatDegNeZeroPred, smul_mulVec, show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ _ = 0 from artin_galois_eq_zero_lem_166 c _, smul_zero, zero_smul])]
      simp [complex_analytic_eq_lem_4]
    refine ⟨artin_galois_eq_lem_9362 σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (core_arithmetic_le_lem_90 D y a) (σ.symm ∘ mvpoly_poly_eq_lem_10 y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : submoduleMatrixMatrixDef_2 (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((matrix_linear_eq_of_matrix_lem_1158 _ y).trans ((congrArg (· *ᵥ mvpoly_poly_eq_lem_10 y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans coreArithmeticDef_2204)) i)
  exact ⟨of g, ideal_prop_lem_46 c.1 g1 g2 fx, fx, eg⟩

end PureShimura.H.MatrixLinearNs1606
