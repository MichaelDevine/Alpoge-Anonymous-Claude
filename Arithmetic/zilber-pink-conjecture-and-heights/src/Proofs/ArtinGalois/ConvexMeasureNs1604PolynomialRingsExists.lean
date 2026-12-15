import Proofs.CombinatoricsGraph.ConvexMeasureNs1604MatrixEq592
import Proofs.MatrixLinear.LTPrime224
import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearIff

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.ConvexMeasureNs1604
open PureShimura.MatrixLinearNs806 hiding k
open Matrix PureShimura.L PureShimura.MatrixLinearNs806.CoreArithmeticNs170 PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.TensorLiouvilleNs16.T
open PureShimura.CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 IsSumEqZeroPred4 CoreArithmeticNs226 IsArtinGaloisExistsPred334 CoreArithmeticNs812 IsMultiplicativeSpectrumPoint)

open LieAlgebra LieModule in
theorem polynomial_rings_exists_of_prime_lem {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤)
    (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅y, x⁆ ∈ H) → y ∈ H) (S : Set (Module.End ℂ 𝔤))
    (h : ∀ A ∈ S, ∀ x ∈ H, A x = 0 ∧ ∀ y, A ⁅x, y⁆ = ⁅x, A y⁆) : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A := by
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => a' y ((H.mem_normalizer_iff y).1 m)) H.le_normalizer⟩
  have k : ∀ χ : Weight ℂ H 𝔤, ∀ A ∈ S, ∀ y ∈ genWeightSpace 𝔤 χ, ∃ c : ℂ, c • y = A y := fun χ A m y q => by
    by_cases sumDef_200 : y = 0
    · exact ⟨0, by simp [sumDef_200]⟩
    by_cases z : χ.IsZero
    · exact ⟨0, (zero_smul ℂ y).trans (h A m y ((rootSpace_zero_eq ℂ 𝔤 H).le (z.eq ▸ q))).1.symm⟩
    have e : ∀ x : H, ⁅x.1, y⁆ = χ x • y := IsKilling.lie_eq_smul_of_mem_rootSpace q
    exact ((finrank_eq_one_iff_of_nonzero' (⟨y, q⟩ : rootSpace H χ) fun w => sumDef_200 (congrArg Subtype.val w)).1
      (IsKilling.finrank_rootSpace_eq_one χ z) ⟨A y, (mem_genWeightSpace _ _ _).2 fun x => ⟨1, by
        simpa [sub_eq_zero, e] using ((h A m x x.2).2 y).symm⟩⟩).imp fun c => congrArg Subtype.val
  refine fun A m B m' => LinearMap.ext fun y => ?_
  refine LieSubmodule.iSup_induction _ (motive := fun y => (A * B) y = (B * A) y) ((iSup_genWeightSpace_eq_top' ℂ H 𝔤).ge trivial)
    (fun χ y q => ?_) (by simp) fun y z i j => by simp only [map_add, i, j]
  obtain ⟨c, e⟩ := k χ A m y q
  obtain ⟨c', e'⟩ := k χ B m' y q
  simp only [Module.End.mul_apply, ← e, ← e', map_smul, smul_comm c]
theorem matrix_linear_exists_of_poly_lem (sp : IsMvpolyPolyExistsPred266) : IsPolyDiffExistsPred := by
  intro D y cm A B h
  have hd := fun a => ArtinGaloisNs1886.matrix_linear_iff_lem_232 (a := a) cm.1
  have artin_galois_le_lem_818 : D.submoduleDef_14 y ≤ D.cen (D.submoduleDef_14 y) := fun a m => matrix_linear_iff_lem_1120.2 fun x k => cm.2.le (Submodule.subset_span ⟨x, k, a, m, rfl⟩)
  obtain ⟨U, ⟨u1, core_arithmetic_eq_lem_20322⟩, IsMatrixLinearLePred76⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian ℚ (IsPolynomialRingsEqPred490 D.n ℚ))
    {U | D.submoduleDef_14 y ≤ U ∧ U ≤ D.cen U} ⟨_, le_rfl, artin_galois_le_lem_818⟩
  have hU : ∀ a ∈ D.cen U, CoreArithmeticNs3214 D y a := fun a m => (hd a).1 (matrix_linear_iff_lem_1120.2 fun x k => matrix_linear_iff_lem_1120.1 m x (u1 k))
  have n : ∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U) → a ∈ U := fun a k => by
    have c : ∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0 := fun x m => funext fun i => Rat.cast_eq_zero.1 (congrFun (((sp D).2 y cm.1).2.1 _
      (hU _ (core_arithmetic_eq_lem_20322 (k x m))) (by
        rw [matrixLinearDef_2, WittSubspaceNs26.matrix_linear_mem_lem_958, congrArg₂ dotProduct (matrix_eq_lem_1910 a x) rfl, neg_dotProduct, matrix_eq_lem_1636, matrix_linear_iff_lem_1120.1 (core_arithmetic_eq_lem_20322 (k x m)) x m]; simp)) i)
    by_contra q
    refine IsMatrixLinearLePred76 (U ⊔ .span ℚ {a}) ⟨le_sup_of_le_left u1, fun z i => matrix_linear_iff_lem_1120.2 fun w j => ?_⟩ (Submodule.lt_sup_iff_notMem.2 q)
    obtain ⟨z, i', _, ⟨s, rfl⟩, rfl⟩ := by simpa only [Submodule.mem_sup, Submodule.mem_span_singleton] using i
    obtain ⟨w, j', _, ⟨t, rfl⟩, rfl⟩ := by simpa only [Submodule.mem_sup, Submodule.mem_span_singleton] using j
    simp [matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, matrix_linear_iff_lem_1120.1 (core_arithmetic_eq_lem_20322 i') w j', matrix_linear_eq_zero_lem_986, matrix_eq_lem_1910 w a, c w j', c z i']
  letI := LT.primeDef_224 D.L ℂ; letI := LT.la D.L ℂ
  haveI := LT.matrix_linear_eq_lem_12496 D.L ℂ D.mem
  let κ := Rat.castHom ℂ
  have e1 : ∀ (M : CoreArithmeticNs1920 D.n ℚ) x, M.map κ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (M *ᵥ x)) := fun M x => funext fun i => by
    simp [κ, mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, mulVec, dotProduct]
  have e2 : ∀ x, ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) = (ad D.L ℚ x).map κ := fun x => (congrArg _ (funext fun i => by simp [κ, mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26])).trans
    (matrix_eq_lem_2750 D.L κ x).symm
  have ext : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (f : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] E), (∀ x ∈ U, f (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) = 0) → ∀ x ∈ core_arithmetic_le_lem U, f x = 0 :=
    fun f k => (Submodule.span_le (p := LinearMap.ker f)).2 (Set.image_subset_iff.2 k)
  have matrixLinearDef_184 : ∀ x ∈ core_arithmetic_le_lem U, ∀ z ∈ core_arithmetic_le_lem U, ad D.L ℂ x *ᵥ z = 0 := fun x i => ext (mulVecLin _) fun z j => (matrix_eq_lem_1910 _ _).trans (neg_eq_zero.2
    (ext (mulVecLin _) (fun w k => by rw [mulVecLin_apply, e2, e1, matrix_linear_iff_lem_1120.1 (core_arithmetic_eq_lem_20322 k) z j]; ext; simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]) x i))
  have k : ∀ M : CoreArithmeticNs1920 D.n ℚ, (∀ a, CoreArithmeticNs3214 D y a → M *ᵥ a = 0 ∧ Commute M (ad D.L ℚ a)) → ∀ x ∈ core_arithmetic_le_lem U, M.map κ *ᵥ x = 0 ∧
      ∀ z, M.map κ *ᵥ ad D.L ℂ x *ᵥ z = ad D.L ℂ x *ᵥ M.map κ *ᵥ z := fun M q x i =>
    ⟨ext (mulVecLin _) (fun w j => by rw [mulVecLin_apply, e1, (q w (hU w (core_arithmetic_eq_lem_20322 j))).1]; ext; simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]) x i, fun z => by
      rw [mulVec_mulVec, mulVec_mulVec]
      exact congrArg (· *ᵥ z) (sub_eq_zero.1 (ext ((LinearMap.mulLeft ℂ (M.map κ) - LinearMap.mulRight ℂ (M.map κ)) ∘ₗ matrixDef_478 D.L ℂ)
        (fun w j => sub_eq_zero.2 (show M.map κ * ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 w)) = ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 w)) * M.map κ by
          rw [e2, ← Matrix.map_mul, ← Matrix.map_mul, (q w (hU w (core_arithmetic_eq_lem_20322 j))).2]) ) x i))⟩
  have := polynomial_rings_exists_of_prime_lem ⟨core_arithmetic_le_lem U, fun i j => (matrixLinearDef_184 _ i _ j).symm.subst (motive := (· ∈ core_arithmetic_le_lem U)) (zero_mem _)⟩ matrixLinearDef_184 (fun z q => convex_measure_iff_lem_52.2 fun φ => n _ fun x i => by
      have := convex_measure_iff_lem_52.1 (q _ (Submodule.subset_span ⟨x, i, rfl⟩)) φ
      rw [matrix_eq_lem_1910, neg_mem_iff]
      convert neg_mem this using 1
      change _ = -(φ ∘ (ad D.L ℂ z *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)))
      rw [matrix_eq_lem_1910 z, e2]
      ext j; simp [κ, mulVec, dotProduct, ← Rat.smul_def]) {toLin' (A.map κ), toLin' (B.map κ)} (by
      rintro _ (rfl | rfl)
      exacts [k A fun a i => ⟨(h a i).1, (h a i).2.2.1⟩, k B fun a i => ⟨(h a i).2.1, (h a i).2.2.2⟩]) _ (.inl rfl) _ (.inr rfl)
  exact Matrix.map_injective κ.injective (toLin'.injective (by simp only [Matrix.map_mul, toLin'_mul]; exact this))

theorem matrix_eq_lem_744 {n : ℕ} (φ : MatrixLinearNs2008 →ₗ[ℚ] ℚ) (A : CoreArithmeticNs1920 n ℚ) (g : CoreArithmeticNs1920 n MatrixLinearNs2008) : (injDef_100 A * g).map φ = A * g.map φ ∧ (g * injDef_100 A).map φ = g.map φ * A := by
  constructor <;> ext i j <;> simp [mul_apply, injDef_100, mul_comm (g _ _), ← Algebra.smul_def, mul_comm (φ _)]
theorem artin_galois_eq_lem_418 {n : ℕ} {g g' : CoreArithmeticNs1920 n MatrixLinearNs2008} (h : ∀ φ ψ : MatrixLinearNs2008 →ₗ[ℚ] ℚ, Commute (g.map φ) (g'.map ψ)) : Commute g g' := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ MatrixLinearNs2008
  have e : ∀ g : CoreArithmeticNs1920 n MatrixLinearNs2008, ∃ s : Finset _, g = ∑ i ∈ s, b i • injDef_100 (g.map (b.coord i)) := fun g =>
    ⟨Finset.univ.biUnion fun a : Fin n × Fin n => (b.repr (g a.1 a.2)).support, Matrix.ext fun i j => by
      rw [← b.linearCombination_repr (g i j), Finsupp.linearCombination_apply, Matrix.sum_apply]
      exact (Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun a : Fin n × Fin n => (b.repr (g a.1 a.2)).support)
        (Finset.mem_univ (i, j))) (fun k c => c • b k) fun _ _ => zero_smul _ _).trans (Finset.sum_congr rfl fun k _ => by
          rw [Matrix.smul_apply, smul_eq_mul, mul_comm, Algebra.smul_def]; rfl)⟩
  obtain ⟨s, e1⟩ := e g
  obtain ⟨t, e2⟩ := e g'
  rw [e1, e2]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => (Commute.smul_left (show _ * _ = _ * _ by
    rw [← matrix_linear_eq_of_matrix_lem_1010, ← matrix_linear_eq_of_matrix_lem_1010, h]) _).smul_right _
theorem matrix_eq_lem_2652 (core_arithmetic_eq_lem_17194 : IsMatrixLinearEqPred1402) (convexMeasureDef_652 : IsPolyDiffExistsPred) {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {σ τ y u v} (cm : D.CombinatoricsGraphNs366 y) (m : C.SchemesCurvesNs244 σ y y u) (m' : C.SchemesCurvesNs244 τ y y v) :
    ∀ N, 0 < N → MatrixLinearNs774 N (u N * v N) (v N * u N) := by
  have k : ∀ σ u, C.SchemesCurvesNs244 σ y y u → ∀ (φ : MatrixLinearNs2008 →ₗ[ℚ] ℚ) a, CoreArithmeticNs3214 D y a → (artinGaloisDef_8 u - 1).map φ *ᵥ a = 0 ∧ Commute ((artinGaloisDef_8 u - 1).map φ) (ad D.L ℚ a) :=
    fun σ u m φ a h => by
    obtain ⟨u', w, -⟩ := (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ _ _ u m).1
    obtain ⟨d, A, -, p, e, -⟩ := core_arithmetic_exists_lem_586 a a
    have f := (matrix_linear_iff_lem_1148 w.c).1 ⟨d, A, A, p, e, e, fun N q i => core_arithmetic_eq_lem_17194 D C σ y u m A (by
      rw [e, show matrix_linear_prop_of_prime_lem_26 ((d : ℚ) • a) = (d : ℝ) • matrix_linear_prop_of_prime_lem_26 a from funext fun i => by simp [matrix_linear_prop_of_prime_lem_26], mulVec_smul, show _ *ᵥ matrix_linear_prop_of_prime_lem_26 a = 0 from h,
        smul_zero]) N i q⟩
    refine ⟨funext fun i => ?_, show _ * _ = _ * _ by
      rw [← (matrix_eq_lem_744 φ _ _).1, ← (matrix_eq_lem_744 φ _ _).2, ← matrix_linear_eq_lem_6104, sub_mul, mul_sub, w.h, f, one_mul, mul_one]⟩
    have : (artinGaloisDef_8 u - 1) *ᵥ matrix_linear_prop_lem_860 a = 0 := by rw [sub_mulVec, f, one_mulVec, sub_self]
    generalize artinGaloisDef_8 u - 1 = g at this
    simpa [mulVec, dotProduct, matrix_linear_prop_lem_860, mul_comm (g _ _), ← Algebra.smul_def, mul_comm (φ _)] using congrArg φ (congrFun this i)
  have := artin_galois_eq_lem_418 fun φ ψ => convexMeasureDef_652 D y cm _ _ fun a h => ⟨(k σ u m φ a h).1, (k τ v m' ψ a h).1, (k σ u m φ a h).2, (k τ v m' ψ a h).2⟩
  rw [matrix_zmod_iff_lem_18 ((core_arithmetic_ne_zero_lem_468 m).mul (core_arithmetic_ne_zero_lem_468 m')) ((core_arithmetic_ne_zero_lem_468 m').mul (core_arithmetic_ne_zero_lem_468 m)), matrix_eq_lem_62, matrix_eq_lem_62]
  simpa only [sub_add_cancel] using ((this.add_left (Commute.one_left _)).add_right (Commute.one_right _)).eq
theorem polynomialRingsDef_528 (s : Finset ℂ) : ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k), ∀ σ : ℂ ≃+* ℂ,
    (∀ a ∈ k, σ a = a) ↔ ∀ a ∈ s, IsAlgebraic ℚ a → σ a = a :=
  haveI := (s.finite_toSet.sep (IsAlgebraic ℚ)).to_subtype
  haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := {a ∈ (s : Set ℂ) | IsAlgebraic ℚ a}) fun _ m => m.2.isIntegral
  ⟨.adjoin ℚ {a ∈ (s : Set ℂ) | IsAlgebraic ℚ a}, {}, fun σ => ⟨fun h a i j => h a (IntermediateField.subset_adjoin _ _ ⟨i, j⟩), fun h =>
    (Subfield.closure_le (t := σ.toRingHom.eqLocusField (.id ℂ))).2 (by
      rintro a (⟨q, rfl⟩ | ⟨i, j⟩); exacts [map_ratCast σ q, h a i j])⟩⟩
theorem artin_galois_eq_lem_3568 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (abs_subset_lem : F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {y} (cm : D.CombinatoricsGraphNs366 y) : WittSubspaceNs1056 C y :=
  ⟨cm.1, fun i j => mem_algebraicClosure_iff.1 (matrix_linear_exists_lem_312 artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 C three_pos dvd_rfl cm i j)⟩

theorem artin_galois_eq_lem_7142 : IsPolynomialRingsEqPred1582 := by
  classical
  intro artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 fr core_arithmetic_eq_lem_17194 convexMeasureDef_652 D C y p v cm hp
  have al := artin_galois_eq_lem_3568 artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 C cm
  obtain ⟨k, _, hk⟩ := polynomialRingsDef_528 (core_arithmetic_le_lem_6802 C 3 y)
  obtain ⟨t, ta, matrixLinearDef_184⟩ := artin_galois_mem_lem_584 hp v.V v.lt k
  refine ⟨insert t (core_arithmetic_le_lem_6802 C 3 y), fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  have f' := fun a m => f a (Finset.mem_insert_of_mem m)
  obtain ⟨u, m, -⟩ := core_arithmetic_exists_lem_1206 artinGaloisDef_260 three_pos dvd_rfl al f'
  refine ⟨u, m, fun j => ?_⟩
  have q' := core_arithmetic_lt_lem_556 q j
  generalize Q ^ j = M at q'
  have o : C.SchemesCurvesNs244 (1 : ℂ ≃ₐ[k] ℂ).toRingEquiv y y fun _ => 1 := (C.one y cm.1 _ _).2 ⟨1, one_mem _, (WittSubspaceNs26.core_arithmetic_eq_lem_248 y).symm, fun _ _ => artin_galois_eq_lem_6518⟩
  have mu : ∀ {g g' : ℂ ≃ₐ[k] ℂ} {u u'}, C.SchemesCurvesNs244 g.toRingEquiv y y u → C.SchemesCurvesNs244 g'.toRingEquiv y y u' →
      C.SchemesCurvesNs244 (g * g').toRingEquiv y y fun N => u N * u' N := fun a b => C.mul _ _ _ _ _ _ _ b a
  have mk : ∀ g : ℂ ≃ₐ[k] ℂ, ∃ u u', C.SchemesCurvesNs244 g.toRingEquiv y y u ∧ C.SchemesCurvesNs244 g⁻¹.toRingEquiv y y u' ∧ MatrixLinearNs774 M (u M * u' M) 1 := fun g =>
    let ⟨u, a, _⟩ := core_arithmetic_exists_lem_1206 artinGaloisDef_260 three_pos dvd_rfl al ((hk g.toRingEquiv).1 fun a m => g.commutes ⟨a, m⟩)
    let ⟨u', b, c⟩ := C.inv _ _ _ _ a
    ⟨u, u', a, b, matrix_eq_lem_2002 (c M q'.1)⟩
  obtain ⟨u', m', c⟩ := matrixLinearDef_184 ⟨⟨⟨{g | ∃ u, C.SchemesCurvesNs244 g.toRingEquiv y y u ∧ MatrixLinearNs774 M (u M) 1}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ =>
    ⟨_, mu a c, by simpa using matrix_dvd_lem_12 b d⟩⟩, _, o, artin_galois_eq_lem_6518⟩, fun ⟨_, a, b⟩ => let ⟨u', c, d⟩ := C.inv _ _ _ _ a
      ⟨u', c, core_arithmetic_eq_lem_15830 b (matrix_eq_lem_2002 (d M q'.1))⟩⟩ (core_arithmetic_le_lem_6802 C (3 * M) y) (fun g => by
      obtain ⟨u, u', a, a', b⟩ := mk g
      have core_arithmetic_ne_zero_lem_70 := Nat.mul_pos three_pos q'.1
      refine ⟨fun h => (core_arithmetic_exists_lem_1206 artinGaloisDef_260 core_arithmetic_ne_zero_lem_70 (Dvd.intro _ rfl) al h).imp fun w e => ⟨e.1, (core_arithmetic_iff_lem_420 (core_arithmetic_ne_zero_lem_468 e.1) core_arithmetic_ne_zero_lem_70 (Dvd.intro_left _ rfl)).2
        (core_arithmetic_eq_lem_21510 (Dvd.intro_left _ rfl) e.2)⟩, (nat_deg_exists_lem hp q' b).imp fun n e => ⟨e.1, fun N => u N ^ n, ?_, e.2⟩, fun τ => ?_⟩
      · clear e
        induction n with
        | zero => simpa only [pow_zero] using o
        | succ n i => simpa only [pow_succ] using mu i a
      · obtain ⟨w, w', c, c', d⟩ := mk τ
        refine ⟨_, mu (mu (mu a c) a') c', core_arithmetic_dvd_lem_168 (matrix_dvd_lem_12 (core_arithmetic_dvd_lem_168 (matrix_dvd_lem_12 (matrix_eq_lem_2652 core_arithmetic_eq_lem_17194 convexMeasureDef_652 cm a c M q'.1) artin_galois_eq_lem_6518) ?_) artin_galois_eq_lem_6518) d⟩
        simpa only [mul_assoc, mul_one] using matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := w M)) b)
    (.ofRingEquiv (f := σ) fun a => (hk σ).2 f' a a.2) (f t (Finset.mem_insert_self _ _) ta) i
  exact core_arithmetic_dvd_lem_168 (tensor_liouville_iff_lem_72 fr m' m q'.1) c

theorem polynomial_rings_nonempty_lem {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} {o : ArtinGaloisNs300 T D} {g : T.G} {γ : matrixLinearDef_768 D.n} (h : 1 * o.mat g = matrixMatrixDef_106 γ.1 * 1) (x : T.X) :
    IsConvexMeasureExistsPred2 (D' := D) o 1 (g • x) = arithmeticAction γ (IsConvexMeasureExistsPred2 (D' := D) o 1 x) := (combinatorics_graph_mem_lem_208 h x).trans (core_arithmetic_eq_lem_4192 _ _)
theorem artin_galois_mem_lem_970 {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} {o : ArtinGaloisNs300 T D} {g : T.G} {γ : matrixLinearDef_768 D.n} {N : ℕ} {A} (l : ConvexMeasureCellNs8 (D' := D) o 1 N A) (h : 1 * o.mat g = matrixMatrixDef_106 γ.1 * 1)
    (a : g ∈ A) : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N :=
  let ⟨_, b, c⟩ := (l g).1 a; (Units.ext (matrix_eq_lem_362 (by simpa only [Matrix.mul_one] using h.symm.trans c)) : γ = _) ▸ b
theorem artin_galois_eq_lem_3006 : IsPolynomialRingsEqPred416 := by
  classical
  intro artinGaloisDef_260 matrix_linear_eq_lem_12148 abs_subset_lem matrixDetMatrixDef_20 sg fr ta st sp matrix_linear_le_of_matrix_lem_2 matrixLinearDef_580 mvpoly_poly_ideal_mem_lem_34 D C
  obtain ⟨T, o, m, is⟩ := tower matrixDetMatrixDef_20 C
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, -, core_arithmetic_le_lem_4402⟩ := matrix_linear_le_of_matrix_lem_2 T D D o 1 C m (schemes_curves_mem_lem_272 D) is
  obtain ⟨ζ, norm_abs_le_lem_50, matrixLinearDef_580⟩ := matrixLinearDef_580 T D D o 1 C m (schemes_curves_mem_lem_272 D) is
  obtain ⟨c, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (abs_subset_lem D).2.2 ⊤ _ ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, matrix_linear_mem_lem_2534⟩⟩
  obtain ⟨x₀, rfl, r₀⟩ := mvpoly_poly_eq_lem_1986 c cm.1
  replace r₀ := r₀ (artin_galois_eq_lem_3568 artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 C cm)
  refine matrix_linear_eq_of_prime_val_lem_2 (matrix_linear_eq_lem_4194 (sg T m o.can.1) (matrix_linear_eq_lem_4194 ((sp T m m).2 x₀ r₀) (card_prod_zmod_mem_lem D.n three_pos))) ?_
  rintro p V hp - ⟨tac_step_4, p₀, a3⟩ h y al it
  obtain ⟨s, us⟩ := mvpoly_poly_ideal_mem_lem_34 D C _ p ⟨V, h⟩ cm hp
  obtain ⟨x, rfl, r, polynomialRingsDef_452⟩ : ∃ x, IsConvexMeasureExistsPred2 o 1 x = y ∧ m.WittSubspaceNs42 AlgebraicNumbers x ∧ m.ArtinGaloisNs1088 V x := by
    obtain ⟨x, rfl, r⟩ := mvpoly_poly_eq_lem_1986 y al.1
    obtain ⟨t, a, b⟩ := combinatorics_graph_eq_lem_5700 (r al) (((polynomial_rings_eq_lem_4406 x).2.2.2 p _).2 it).choose_spec
    exact ⟨_, convex_measure_eq_lem_1706 t x, b, a⟩
  refine ⟨insert ζ (s ∪ core_arithmetic_le_lem_6802 C 3 (IsConvexMeasureExistsPred2 o 1 x) ∪ (Finset.univ.image (fun i => T.ev x (m.z i)) ∪ Finset.univ.image fun i => T.ev x₀ (m.z i))),
    fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  obtain ⟨u, k, -⟩ := core_arithmetic_exists_lem_1206 artinGaloisDef_260 three_pos dvd_rfl al fun a t => f a (by simp [t])
  refine ⟨u, k, fun j => ?_⟩
  have matrix_linear_ne_zero_lem_334 := card_sum_le_lem_134 a3 (core_arithmetic_lt_lem_556 q j)
  have h_le_hyp_1460 := card_sum_le_lem_134 a3 matrix_linear_ne_zero_lem_334
  obtain ⟨A, lv, l, primeDef_258⟩ := core_arithmetic_le_lem_4402 _ matrix_linear_ne_zero_lem_334.1 (Dvd.intro _ rfl)
  have measurableDef_2 := ta T m V p tac_step_4 A l (primeDef_258 p hp matrix_linear_ne_zero_lem_334)
  obtain ⟨u₀, k₀, c₀⟩ := (us _ h_le_hyp_1460).2 σ i fun a t => f a (by simp [t])
  replace c₀ := c₀ 1
  rw [pow_one] at c₀
  obtain ⟨Φ, polynomial_rings_eq_lem_2330, abelianHeightsDef_16, co, mv⟩ := matrixLinearDef_580 σ _ _ u₀ _ A (f ζ (by simp) norm_abs_le_lem_50) k₀ matrix_linear_ne_zero_lem_334.1 lv l c₀
  obtain ⟨_, w, k', c'⟩ := (matrixLinearDef_1564 C).tot _ σ _ _ u₀ h_le_hyp_1460.1 (Dvd.intro _ rfl) k₀ _ al.1
  obtain ⟨β, b, rfl, e⟩ := core_arithmetic_exists_lem_518 k k'
  obtain ⟨g, hg⟩ := (matrix_linear_le_of_matrix_lem_2 T D D o 1 C m (schemes_curves_mem_lem_272 D) is).2.2.1 _ _ (core_arithmetic_exists_lem_732 b).choose_spec
  have a := (is.core_arithmetic_eq_of_matrix_lem_476 g).2 ⟨β, b, hg⟩
  have m1 := mv x (g • x) w (polynomial_rings_nonempty_lem hg x ▸ k') (core_arithmetic_dvd_lem_168 c' c₀) fun i => (combinatorics_graph_mem_lem_82 a i).trans (f _ (by simp) (artin_galois_eq_lem_9266 r _)).symm
  have := core_arithmetic_mem_lem_1012 (artin_galois_mem_lem_970 lv hg ((fr T m V p tac_step_4 A).1 l.op l.le measurableDef_2 g a x ⟨polynomialRingsDef_452.smul a, polynomialRingsDef_452, fun b t => by
    have := Valuation.map_sub_lt _ (i _ (artin_galois_eq_lem_9266 r b) (val_lt_lem_84 polynomialRingsDef_452.1 t)) ((st T m V p tac_step_4 A σ Φ x₀ l measurableDef_2 polynomial_rings_eq_lem_2330 i abelianHeightsDef_16 co p₀ r₀
      (mv x₀ x₀ u₀ k₀ c₀ fun i => (f _ (by simp) (artin_galois_eq_lem_9266 r₀ _)).symm) b t).2.2 _ (polynomialRingsDef_452.smul a))
    rwa [map_sub (T.ev _), m1 b (m.val_exists_lem_148.1 t).1, sub_sub_sub_cancel_left] at this⟩))
  have h_step_hyp_29284 : Q ^ j ∣ 3 * (3 * Q ^ j) := (Dvd.intro_left _ rfl).mul_left 3
  exact (core_arithmetic_iff_lem_420 (core_arithmetic_ne_zero_lem_468 k) h_le_hyp_1460.1 h_step_hyp_29284).2 (core_arithmetic_eq_lem_15830 (core_arithmetic_eq_lem_21510 (Dvd.intro_left _ rfl) this) (core_arithmetic_eq_lem_21510 h_step_hyp_29284 (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (e _ h_le_hyp_1460.1)) (core_arithmetic_dvd_lem_168 c' c₀))))

theorem artin_galois_eq_lem_6494 : IsPolynomialRingsEqPred488 := by
  classical
  intro artinGaloisDef_260 mvpolyPolyDef_182 sp D C
  obtain ⟨q, q0, sp⟩ := sp D C
  have matrix_linear_ne_zero_lem_334 := Nat.mul_pos three_pos q0
  refine ⟨3 * q, matrix_linear_ne_zero_lem_334, matrix_linear_eq_of_prime_val_lem_2 sp fun p V hp _ sp h s y un => by_contra fun core_arithmetic_eq_lem_18448 => ?_⟩
  obtain ⟨k, _, hk⟩ := polynomialRingsDef_528 (insert (C.ζ 3) s)
  obtain ⟨π, core_arithmetic_ne_zero_lem_632, p0, p1, hπ⟩ := deriv_norm_eventually_lem hp V h k
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  have al : ∀ y a, WittSubspaceNs1056 C y → PolynomialRingsNs1632 (p := p) ⟨V, h⟩ C y a → IsAlgebraic ℚ a := fun y a u ⟨i, _, _, A, _, e⟩ =>
    mem_algebraicClosure_iff.1 (e ▸ prod_mem fun j _ => mem_algebraicClosure_iff.2 (u.2 j i))
  have key : ∀ n y a, CoreArithmeticNs1252 V C (3 * q) (insert (C.ζ 3) s) y → ¬ IsArtinGaloisExistsPred334 (p := p) ⟨V, h⟩ C y → PolynomialRingsNs1632 (p := p) ⟨V, h⟩ C y a →
      V.valuation a ≤ V.valuation π ^ 2 ^ n := fun n => by
    induction n with
    | zero =>
      intro y a u core_arithmetic_eq_lem_18448 dp
      have a1 := al y a u.1 dp
      obtain ⟨i, n, w, A, hA, rfl⟩ := dp
      have lt := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (prod_mem fun j (_ : j ∈ A) => w j)) fun e => core_arithmetic_eq_lem_18448 ⟨i, u.1.1, n, w, A, hA,
        (Finset.prod_eq_one_iff_of_le_one fun j _ => (V.valuation_le_one_iff _).2 (w j)).1 ((map_prod _ _ _).symm.trans e)⟩
      by_contra! c
      obtain ⟨σ, f, j, ne⟩ := MatrixLinearNs2372.CoreArithmeticInjNs.polynomial_rings_eq_zero_of_inj_lem_4 k (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_3544 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770) V hp.ne_zero h a1 fun b m e => by
        obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
        rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
        rw [← e, e', ← zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ z p1] at c
        simp at c; omega
      obtain ⟨w, m, -⟩ := u.2 σ j ((hk σ).1 f)
      exact ne ((map_prod σ _ _).trans (Finset.prod_congr rfl fun l _ => core_arithmetic_eq_lem_6782 three_pos dvd_rfl ((hk σ).1 f _
        (Finset.mem_insert_self _ _) (C.base 3 three_pos dvd_rfl).2) m (C.wf _ _ _ _ m).2.2.1 l i))
    | succ n ih =>
      intro y a u core_arithmetic_eq_lem_18448 dp
      obtain ⟨α, b, k, cont_sum_eq_lem_2, le, matrixLinearDef_962⟩ := sp h y u.1.1 a dp
      have d : 3 * q ^ 2 ∣ (3 * q) ^ 2 := ⟨3, by ring⟩
      rw [pow_succ, pow_mul]
      exact le.trans (pow_le_pow_left₀ zero_le (ih _ b (core_arithmetic_prop_lem_1610 artinGaloisDef_260 mvpolyPolyDef_182 k matrix_linear_ne_zero_lem_334 (Finset.mem_insert_self _ _) u fun σ w _ m c =>
        (core_arithmetic_iff_lem_420 (core_arithmetic_ne_zero_lem_468 m) (pow_pos matrix_linear_ne_zero_lem_334 2) d).2 (core_arithmetic_eq_lem_21510 d (c 2))) (mt matrixLinearDef_962 core_arithmetic_eq_lem_18448) cont_sum_eq_lem_2) 2)
  obtain ⟨j, n, w⟩ := combinatorics_graph_exists_lem_420 V.valuation.toMonoidWithZeroHom ((C.base 3 three_pos dvd_rfl).1.model.ne y un.1.1)
  obtain ⟨A, hA, ne⟩ := (C.base 3 three_pos dvd_rfl).1.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 y un.1.1
  have dp : PolynomialRingsNs1632 (p := p) ⟨V, h⟩ C y _ := ⟨j, n, fun l => (V.valuation_le_one_iff _).1 (w l), A, hA, rfl⟩
  obtain ⟨e, l⟩ := artin_galois_le_lem_16 hp V h (al _ _ un.1 dp) (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_exists_lem_354 k core_arithmetic_ne_zero_lem_632) (Finset.prod_ne_zero_iff.2 fun i t =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 ne i t) n) p1
  exact l.not_ge ((key e y _ (combinatorics_graph_le_of_card_lem (Finset.subset_insert _ _) un) core_arithmetic_eq_lem_18448 dp).trans
    (pow_le_pow_of_le_one zero_le p1.le Nat.lt_two_pow_self.le))

end PureShimura.ConvexMeasureNs1604
