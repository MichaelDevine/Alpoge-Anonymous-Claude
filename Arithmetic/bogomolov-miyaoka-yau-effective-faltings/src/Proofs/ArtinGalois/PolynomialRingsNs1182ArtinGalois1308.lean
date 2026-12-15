module
public import Proofs.WittSubspace.LogCotangentIntegralAt
public import Proofs.PolynomialRings.LogCotangentSumEq2538
public import Proofs.CoreArithmetic.PolynomialRingsNs1182MatrixLinearEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1182
open Module MvPolynomial

def artinGaloisDef_1308 {E L : Type} [Field E] [Field L] [Algebra E L] (τ : L ≃ₐ[E] L) (D : Derivation E L L) :
    Derivation E L L where
  toFun x := τ.symm (D (τ x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply]
    rw [D.map_smul, map_smul]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show τ.symm (D (τ (x * y))) = x * τ.symm (D (τ y)) + y * τ.symm (D (τ x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]

theorem artin_galois_eq_lem_7388 {E L : Type} [Field E] [Field L] [Algebra E L] (τ : L ≃ₐ[E] L) (D : Derivation E L L)
    (x : L) : artinGaloisDef_1308 τ D x = τ.symm (D (τ x)) := rfl

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem artin_galois_eq_of_mvpoly_poly_lem_32 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem sum_eq_lem_178 (ω : PolynomialRingsNs1216 ρ) {E L : Type} [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] {p : ℕ} (lam : Fin p → Fin ω.g → E) (τ : L ≃ₐ[E] L) (D : Derivation E L L)
    (o : Fin (r + 1)) (z : Fin (r + 1) → L) (i : Fin p) :
    ∑ a, lam i a • ω.value_2 a o (fun l => τ (z l)) D = τ (∑ a, lam i a • ω.value_2 a o z (artinGaloisDef_1308 τ D)) := by
  simp only [map_sum, map_smul, PolynomialRingsNs1216.value_2, map_mul, artin_galois_eq_lem_7388, AlgEquiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  exact congrArg (· * D (τ (z l))) (artin_galois_eq_of_mvpoly_poly_lem_32 ((τ : L →ₐ[E] L).restrictScalars k) z (ω.c a o l))

theorem artin_galois_prop_of_sum_lem_58 (ω : PolynomialRingsNs1216 ρ) {E K L : Type} [Field E] [Field K] [Field L] [Algebra k E] [Algebra k L]
    [Algebra E L] [Algebra K L] [IsScalarTower k E L] {p : ℕ} (lam : Fin p → Fin ω.g → E) {h_eq_hyp_7248 o' : Fin (r + 1)}
    {x : Fin (r + 1) → K} {η : Fin (r + 1) → L}
    (hη : ∀ D : Derivation E L L, (∀ i, ∑ a, lam i a • ω.value_2 a o' η D =
        ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 (fun l => algebraMap K L (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 (fun l => algebraMap K L (x l)) D = 0) → ∀ l, D (η l) = 0))
    (τ : L ≃ₐ[E] L) (hτ : ∀ z, τ (algebraMap K L z) = algebraMap K L z) (D : Derivation E L L) :
    (∀ i, ∑ a, lam i a • ω.value_2 a o' (fun l => τ (η l)) D =
        ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 (fun l => algebraMap K L (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 (fun l => algebraMap K L (x l)) D = 0) → ∀ l, D (τ (η l)) = 0) := by
  have hx : ∀ i, ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 (fun l => algebraMap K L (x l)) D =
      τ (∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 (fun l => algebraMap K L (x l)) (artinGaloisDef_1308 τ D)) := fun i => by
    have := sum_eq_lem_178 ω lam τ D h_eq_hyp_7248 (fun l => algebraMap K L (x l)) i
    simp only [hτ] at this
    exact this
  obtain ⟨h1, h2⟩ := hη (artinGaloisDef_1308 τ D)
  refine ⟨fun i => ?_, fun h l => ?_⟩
  · rw [sum_eq_lem_178 ω lam τ D o' η i, h1 i, hx i]
  · have h0 : ∀ i, ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 (fun l => algebraMap K L (x l)) (artinGaloisDef_1308 τ D) = 0 := fun i => by
      have := hx i
      rw [h i] at this
      exact (map_eq_zero_iff _ τ.injective).1 this.symm
    have := h2 h0 l
    rw [artin_galois_eq_lem_7388, map_eq_zero_iff _ τ.symm.injective] at this
    exact this

theorem sum_eq_lem_284 (ω : PolynomialRingsNs1216 ρ) {E K L : Type} [Field E] [Field K] [Field L] [Algebra k K]
    [Algebra k L] [Algebra E K] [Algebra E L] [Algebra K L] [IsScalarTower k K L] [IsScalarTower E K L] {p : ℕ}
    (lam : Fin p → Fin ω.g → E) (o : Fin (r + 1)) (z : Fin (r + 1) → K) (D : K → K) (D' : L → L)
    (h : ∀ f, D' (algebraMap K L f) = algebraMap K L (D f)) (i : Fin p) :
    algebraMap K L (∑ a, lam i a • ω.value_2 a o z D) = ∑ a, lam i a • ω.value_2 a o (fun l => algebraMap K L (z l)) D' := by
  simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply E K L,
    ArtinGaloisNs700.artin_galois_eq_lem_1346 ω _ o z D D' h]

theorem artin_galois_prop_lem_2078 [CharZero k] (hρ : Homogeneous2 ρ) {ω : PolynomialRingsNs1216 ρ} (G : ω.PolynomialRingsNs1508)
    (mvpoly_poly_submodule_exists_lem_6 : ω.IsMvpolyPolySumExistsPred) (hIS : MatrixLinearNs2324)
    {E C K : Type} [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    [IsScalarTower k C K]
    (hC : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin ω.g → E) {h_eq_hyp_7248 : Fin (r + 1)} {x : Fin (r + 1) → K}
    (hxv : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 x v = 0) (c : K)
    {h_step_hyp_44458 : Fin (r + 1)} {η : Fin (r + 1) → AlgebraicClosure K} (hη : ω.IsAbelianHeightsEqZeroPred8 h_step_hyp_44458 η)
    (h_mem_hyp_1348 : ∀ O : ValuationSubring (AlgebraicClosure K), (∀ c, algebraMap E (AlgebraicClosure K) c ∈ O) →
      (∀ l, algebraMap K (AlgebraicClosure K) (x l) ∈ O) → (algebraMap K (AlgebraicClosure K) c)⁻¹ ∈ O →
        ∀ l, η l ∈ O)
    (h_eq_hyp_2760 : ∀ D : Derivation E (AlgebraicClosure K) (AlgebraicClosure K),
      (∀ i, ∑ a, lam i a • ω.value_2 a h_step_hyp_44458 η D =
        ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D = 0) →
        ∀ l, D (η l) = 0)) :
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < n ∧ ω.IsAbelianHeightsEqZeroPred8 o' y ∧
      (∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.value_2 a o' y D') = n • ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 x D) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, x l ∈ O) → c⁻¹ ∈ O →
        IntegralAt ω.Λ O fun l => algebraMap C K (y l) := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let L := AlgebraicClosure K
  let K₁ := IntermediateField.adjoin K (Set.range η)
  haveI : FiniteDimensional K K₁ :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  haveI : IsScalarTower k K₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let η₁ : Fin (r + 1) → K₁ := fun l => ⟨η l, IntermediateField.subset_adjoin K _ ⟨l, rfl⟩⟩
  have hη₁ : ω.IsAbelianHeightsEqZeroPred8 h_step_hyp_44458 η₁ := by
    refine ⟨hη.1, Subtype.ext (by rw [IntermediateField.coe_one]; exact hη.2.1), fun i => ?_⟩
    have e := artin_galois_eq_of_mvpoly_poly_lem_32 (IsScalarTower.toAlgHom k K₁ L) η₁ (ρ i)
    exact (map_eq_zero_iff (algebraMap K₁ L) (algebraMap K₁ L).injective).1 (e.symm.trans (hη.2.2 i))
  obtain ⟨P₁, hP₁⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ hη₁.2.2
    ⟨h_step_hyp_44458, hη₁.1, by rw [hη₁.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := ArtinGaloisNs700.artin_galois_prop_of_sum_lem_60 hρ G (C := K) (P₁ : G.CoreArithmeticNs62 K₁)
  obtain ⟨o', schemesCurvesDef_414, h_step_hyp_17542, h_step_hyp_38968⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 hρ (Q : ω.CoreArithmeticNs62 K)
  haveI : Nonempty (K₁ →ₐ[K] L) := ⟨IsAlgClosed.lift⟩
  have hτ : ∀ σ : K₁ →ₐ[K] L, ∃ τ : L ≃ₐ[E] L, (∀ z : K, τ (algebraMap K L z) = algebraMap K L z) ∧
      ∀ l, σ (η₁ l) = τ (η l) := by
    intro σ
    let τ : L ≃ₐ[K] L := AlgEquiv.ofBijective (σ.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
    refine ⟨τ.restrictScalars E, fun z => τ.commutes z, fun l => ?_⟩
    have := σ.liftNormal_commutes L (η₁ l)
    rw [Algebra.algebraMap_self, RingHom.id_apply] at this
    exact this.symm
  choose τ h_mem_hyp_3770 h_step_hyp_48040 using hτ
  have hconj := fun σ D => artin_galois_prop_of_sum_lem_58 ω lam h_eq_hyp_2760 (τ σ) (h_mem_hyp_3770 σ) D
  have h_eq_hyp_4096 : ∀ σ : K₁ →ₐ[K] L, (G.map hρ (σ.restrictScalars k) P₁).ConvexMeasureNs74 fun l => τ σ (η l) := fun σ => by
    have h := G.polynomial_rings_eq_lem_3870 hρ (σ.restrictScalars k) hP₁
    have e : (fun l => (σ.restrictScalars k) (η₁ l)) = fun l => τ σ (η l) := funext fun l => h_step_hyp_48040 σ l
    rwa [e] at h
  have h_step_hyp_260 : ∀ σ : K₁ →ₐ[K] L, ω.IsAbelianHeightsEqZeroPred8 h_step_hyp_44458 fun l => τ σ (η l) := fun σ =>
    ArtinGaloisNs700.artin_galois_eq_lem_9176 (((τ σ : L ≃ₐ[E] L) : L →ₐ[E] L).restrictScalars k) hη
  have sumDef_264 : ∀ (absDef_460 : Derivation E L L) a, ω.value_2 a o' (fun l => algebraMap K L (schemesCurvesDef_414 l)) absDef_460 =
      ∑ σ : K₁ →ₐ[K] L, ω.value_2 a h_step_hyp_44458 (fun l => τ σ (η l)) absDef_460 := by
    intro absDef_460 a
    have h1 := G.zmod_eq_lem_400 hρ a (absDef_460.restrictScalars k) (G.polynomial_rings_eq_lem_3870 hρ (IsScalarTower.toAlgHom k K L) h_step_hyp_38968)
      (ArtinGaloisNs700.artin_galois_eq_lem_9176 _ h_step_hyp_17542)
    rw [hQ, map_sum] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun σ _ => ?_)
    exact G.zmod_eq_lem_400 hρ a (absDef_460.restrictScalars k) (h_eq_hyp_4096 σ) (h_step_hyp_260 σ)
  have hsum : ∀ (absDef_460 : Derivation E L L) i, ∑ a, lam i a • ω.value_2 a o' (fun l => algebraMap K L (schemesCurvesDef_414 l)) absDef_460 =
      Fintype.card (K₁ →ₐ[K] L) • ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 (fun l => algebraMap K L (x l)) absDef_460 := by
    intro absDef_460 i
    calc _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.value_2 a h_step_hyp_44458 (fun l => τ σ (η l)) absDef_460 := by
          simp only [sumDef_264, Finset.smul_sum]; exact Finset.sum_comm
      _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 (fun l => algebraMap K L (x l)) absDef_460 :=
          Finset.sum_congr rfl fun σ _ => (hconj σ absDef_460).1 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ]
  have h_step_hyp_36306 : ∀ l, schemesCurvesDef_414 l ∈ (algebraMap C K).range := by
    intro l
    refine hC _ fun v => ?_
    obtain ⟨zmodDef_206, h_step_hyp_16782⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (E := E) (C := K) (K := L) (v.restrictScalars E)
    have hvx : ∀ i, ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 (fun l => algebraMap K L (x l)) zmodDef_206 = 0 := fun i => by
      rw [← sum_eq_lem_284 ω lam h_eq_hyp_7248 x v zmodDef_206 h_step_hyp_16782 i, hxv v i, map_zero]
    have zmodDef_48 : ∀ a, ω.value_2 a o' schemesCurvesDef_414 v = 0 := fun a => by
      apply (algebraMap K L).injective
      rw [map_zero, ← ArtinGaloisNs700.artin_galois_eq_lem_1346 ω a o' schemesCurvesDef_414 v zmodDef_206 h_step_hyp_16782, sumDef_264 zmodDef_206 a]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun l _ => ?_
      rw [(hconj σ zmodDef_206).2 hvx l, mul_zero]
    exact mvpoly_poly_submodule_exists_lem_6 K o' schemesCurvesDef_414 h_step_hyp_17542 (v.restrictScalars k) zmodDef_48 l
  choose y hy using h_step_hyp_36306
  have h_step_hyp_19990 : (fun l => algebraMap C K (y l)) = schemesCurvesDef_414 := funext hy
  refine ⟨Fintype.card (K₁ →ₐ[K] L), o', y, Fintype.card_pos, ⟨h_step_hyp_17542.1, ?_, fun i => ?_⟩, ?_, ?_⟩
  · exact (algebraMap C K).injective (by rw [map_one, hy]; exact h_step_hyp_17542.2.1)
  · have e := artin_galois_eq_of_mvpoly_poly_lem_32 (IsScalarTower.toAlgHom k C K) y (ρ i)
    refine (map_eq_zero_iff (algebraMap C K) (algebraMap C K).injective).1 (e.symm.trans ?_)
    exact (congrArg (fun z => aeval z (ρ i)) h_step_hyp_19990).trans (h_step_hyp_17542.2.2 i)
  · intro D D' h_step_hyp_45000 i
    obtain ⟨absDef_460, hDL⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (E := E) (C := K) (K := L) D
    apply (algebraMap K L).injective
    have e1 : algebraMap C K (∑ a, lam i a • ω.value_2 a o' y D') =
        ∑ a, lam i a • ω.value_2 a o' (fun l => algebraMap C K (y l)) D :=
      sum_eq_lem_284 ω lam o' y D' D h_step_hyp_45000 i
    rw [e1, h_step_hyp_19990, sum_eq_lem_284 ω lam o' schemesCurvesDef_414 D absDef_460 hDL i, hsum absDef_460 i, map_nsmul,
      sum_eq_lem_284 ω lam h_eq_hyp_7248 x D absDef_460 hDL i]
  · intro O hE h_eq_hyp_5250 hc
    obtain ⟨O', h_eq_hyp_4800⟩ := matrix_linear_eq_lem_11304 (L := L) O
    have hmem : ∀ z : K, z ∈ O → algebraMap K L z ∈ O' := fun z hz => by
      rw [← h_eq_hyp_4800] at hz
      exact ValuationSubring.mem_comap.1 hz
    obtain ⟨T, hT⟩ := hIS k r ι ρ hρ ω G
    obtain ⟨H, hH⟩ := hT L O' fun t _ => by
      rw [IsScalarTower.algebraMap_apply k K L, IsScalarTower.algebraMap_apply k E K]
      exact hmem _ (hE _)
    have h_step_hyp_22 : ∀ σ : K₁ →ₐ[K] L, G.map hρ (σ.restrictScalars k) P₁ ∈ H := by
      intro σ
      refine (hH _ _ (h_eq_hyp_4096 σ)).2 ⟨h_step_hyp_44458, hη.1, ?_, fun l => ?_⟩
      · rw [(h_step_hyp_260 σ).2.1]; exact one_ne_zero
      · rw [(h_step_hyp_260 σ).2.1, div_one]
        have := h_mem_hyp_1348 (O'.comap ((τ σ : L →ₐ[E] L) : L →+* L)) (fun c => ?_) (fun l => ?_) ?_ l
        · exact ValuationSubring.mem_comap.1 this
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap E L c) ∈ O'
          rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply E K L]
          exact hmem _ (hE c)
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap K L (x l)) ∈ O'
          rw [h_mem_hyp_3770]
          exact hmem _ (h_eq_hyp_5250 l)
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap K L c)⁻¹ ∈ O'
          rw [map_inv₀, h_mem_hyp_3770, ← map_inv₀]
          exact hmem _ hc
    have h_eq_hyp_4530 : G.map hρ (IsScalarTower.toAlgHom k K L) Q ∈ H := by
      rw [hQ]
      exact H.sum_mem fun σ _ => h_step_hyp_22 σ
    obtain ⟨b, hb, polynomial_rings_eq_lem_496, hbl⟩ := (hH _ _ (G.polynomial_rings_eq_lem_3870 hρ _ h_step_hyp_38968)).1 h_eq_hyp_4530
    rw [h_step_hyp_19990]
    refine ⟨b, hb, fun h => polynomial_rings_eq_lem_496 (by simp [h]), fun l => ?_⟩
    have := hbl l
    rw [← h_eq_hyp_4800, ValuationSubring.mem_comap, map_div₀]
    exact this

end Corollaries.LogCotangent.PolynomialRingsNs1182
