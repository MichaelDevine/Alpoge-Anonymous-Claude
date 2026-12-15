module
public import Proofs.PolynomialRings.ArtinGaloisNs266PolynomialRingsNs694

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs266
open MvPolynomial

private theorem artin_galois_prop_of_mvpoly_poly_lem_298 {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous2 ρ) {ω : PolynomialRingsNs1216 ρ} (G : ω.PolynomialRingsNs1508)
    (mvpoly_poly_submodule_exists_lem_6 : ω.IsMvpolyPolySumExistsPred) {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
    [IsScalarTower k E K] {p : ℕ} (lam : Fin p → Fin ω.g → E) {h_eq_hyp_7248 : Fin (r + 1)} {x : Fin (r + 1) → K}
    {h_step_hyp_44458 : Fin (r + 1)} {η : Fin (r + 1) → AlgebraicClosure K} (hη : ω.IsAbelianHeightsEqZeroPred8 h_step_hyp_44458 η)
    (h_eq_hyp_2760 : ∀ D : Derivation E (AlgebraicClosure K) (AlgebraicClosure K),
      (∀ i, ∑ a, lam i a • ω.value_2 a h_step_hyp_44458 η D =
        ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D = 0) →
        ∀ l, D (η l) = 0)) :
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → K) (Q : G.CoreArithmeticNs62 K), 0 < n ∧ ω.IsAbelianHeightsEqZeroPred8 o' y ∧ Q.ConvexMeasureNs74 y ∧
      (∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.value_2 a o' y D = n • ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 x D) ∧
      ∀ D : Derivation E K K, (∀ i, ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 x D = 0) → ∀ l, D (y l) = 0 := by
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
    have e := PolynomialRingsNs1182.artin_galois_eq_of_mvpoly_poly_lem_32 (IsScalarTower.toAlgHom k K₁ L) η₁ (ρ i)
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
  have hconj := fun σ D => PolynomialRingsNs1182.artin_galois_prop_of_sum_lem_58 ω lam h_eq_hyp_2760 (τ σ) (h_mem_hyp_3770 σ) D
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
  refine ⟨Fintype.card (K₁ →ₐ[K] L), o', schemesCurvesDef_414, Q, Fintype.card_pos, h_step_hyp_17542, h_step_hyp_38968, fun D i => ?_, fun D hD l => ?_⟩
  · obtain ⟨absDef_460, hDL⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (E := E) (C := K) (K := L) D
    apply (algebraMap K L).injective
    rw [PolynomialRingsNs1182.sum_eq_lem_284 ω lam o' schemesCurvesDef_414 D absDef_460 hDL i, hsum absDef_460 i, map_nsmul,
      PolynomialRingsNs1182.sum_eq_lem_284 ω lam h_eq_hyp_7248 x D absDef_460 hDL i]
  · obtain ⟨absDef_460, hDL⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (E := E) (C := K) (K := L) D
    have hvx : ∀ i, ∑ a, lam i a • ω.value_2 a h_eq_hyp_7248 (fun l => algebraMap K L (x l)) absDef_460 = 0 := fun i => by
      rw [← PolynomialRingsNs1182.sum_eq_lem_284 ω lam h_eq_hyp_7248 x D absDef_460 hDL i, hD i, map_zero]
    have zmodDef_48 : ∀ a, ω.value_2 a o' schemesCurvesDef_414 D = 0 := fun a => by
      apply (algebraMap K L).injective
      rw [map_zero, ← ArtinGaloisNs700.artin_galois_eq_lem_1346 ω a o' schemesCurvesDef_414 D absDef_460 hDL, sumDef_264 absDef_460 a]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun l _ => ?_
      rw [(hconj σ absDef_460).2 hvx l, mul_zero]
    exact mvpoly_poly_submodule_exists_lem_6 K o' schemesCurvesDef_414 h_step_hyp_17542 (D.restrictScalars k) zmodDef_48 l

variable (S : MatrixLinearNs708)

private theorem artin_galois_eq_lem_4148 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (D : Derivation S.E L L) {P : S.G.CoreArithmeticNs62 L} {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → L} (h : P.ConvexMeasureNs74 x)
    (ho : S.ω.IsAbelianHeightsEqZeroPred8 o x) (a : Fin S.ω.g) : S.artinGaloisDef_1510 D P a = S.ω.value_2 a o x D :=
  S.G.zmod_eq_lem_400 S.homogeneous a _ h ho

variable {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

theorem separable_sum_mem_of_ncard_lem (SL : ConvexMeasureNs80) (Y : S.G.CoreArithmeticNs62 K) (hY : S.CoreArithmeticNs18 Y) (h_step_hyp_18690 : S.CoreArithmeticNs3258 Y Y) (Z : S.G.CoreArithmeticNs62 K₀)
    (IsConvexMeasureExistsPred82 : S.CoreArithmeticNs18 Z) :
    ∃ (n : ℕ) (Ψ : S.G.CoreArithmeticNs62 K₀), n ≠ 0 ∧ S.CoreArithmeticNs3258 Y (Ψ - n • Z) ∧
      ∃ (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → K₀), Ψ.ConvexMeasureNs74 y ∧ y b = 1 ∧
        ∀ D : Derivation S.E K₀ K₀, PolynomialRingsNs694 S Y D Z → ∀ l, D (y l) = 0 := by
  classical
  obtain ⟨m, p, e, lam, -, h_mem_hyp_2074, det_exists_lem_30⟩ := S.lin_indep_submodule_sum_iff_lem Y
  have h_step_hyp_45848 : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, lam i a * t a = 0) ↔ t ∈ Submodule.span S.E (Set.range e) := by
    intro t
    have h := det_exists_lem_30 S.E t
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at h
    exact h
  have h_exp_le_hyp_16 : ∀ v : Fin S.ω.g → S.E, (∃ D, S.artinGaloisDef_1510 D Y = fun a => algebraMap S.E K (v a)) →
      ∀ i, ∑ a, lam i a * v a = 0 := fun v core_arithmetic_eq_lem_15176 => (h_step_hyp_45848 v).2 ((h_mem_hyp_2074 v).1 core_arithmetic_eq_lem_15176)
  obtain ⟨h_step_hyp_28960, β, hβ, h_step_hyp_21052⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous (Y : S.ω.CoreArithmeticNs62 K)
  obtain ⟨o, ξ, hξ, h_step_hyp_41830, hadj⟩ := IsConvexMeasureExistsPred82
  obtain ⟨q, hq, polynomial_rings_eq_lem_5442⟩ := SL S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.E K K₀ m p e lam
    (fun t ht => (h_step_hyp_45848 t).1 ht) h_step_hyp_28960 β hβ
    (fun D i => by
      have h := h_step_hyp_18690 (lam i) (fun v core_arithmetic_eq_lem_15176 => h_exp_le_hyp_16 v core_arithmetic_eq_lem_15176 i) D
      simpa only [artin_galois_eq_lem_4148 S D h_step_hyp_21052 hβ] using h)
    (fun j => by
      obtain ⟨D, hD⟩ := (h_mem_hyp_2074 (e j)).2 (Submodule.subset_span ⟨j, rfl⟩)
      exact ⟨D, fun a => (artin_galois_eq_lem_4148 S D h_step_hyp_21052 hβ a).symm.trans (congrFun hD a)⟩)
    o ξ hξ hadj
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ q' : MvPolynomial (Fin (S.r + 1)) S.E,
      aeval (fun l => algebraMap K₀ (AlgebraicClosure K₀) (ξ l)) q' =
        algebraMap K₀ (AlgebraicClosure K₀) (aeval ξ q') := fun q' =>
    PolynomialRingsNs1182.artin_galois_eq_of_mvpoly_poly_lem_32 (IsScalarTower.toAlgHom S.E K₀ (AlgebraicClosure K₀)) ξ q'
  obtain ⟨h_step_hyp_44458, η, hη, -, h_eq_hyp_2760⟩ := polynomial_rings_eq_lem_5442 (AlgebraicClosure K₀) (fun l => algebraMap K₀ _ (ξ l))
    (fun q' h => by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, h, map_zero]) (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact (map_ne_zero _).2 hq)
  obtain ⟨n, o', y, Q, hn, hy, h_step_hyp_38968, hsum, h_step_hyp_14332⟩ := artin_galois_prop_of_mvpoly_poly_lem_298 S.homogeneous S.G S.spanning lam hη h_eq_hyp_2760
  refine ⟨n, Q, hn.ne', fun h_step_hyp_60558 h_norm_lt_hyp_6 D => ?_, o', y, h_step_hyp_38968, hy.2.1, fun D hD l => h_step_hyp_14332 D (fun i => ?_) l⟩
  · have hw : ∀ a, S.artinGaloisDef_1510 D (Q - n • Z) a = S.ω.value_2 a o' y D - n • S.ω.value_2 a o ξ D := fun a => by
      show S.G.sum_eq_lem_32 S.homogeneous a _ (Q - n • Z) = _
      rw [map_sub, map_nsmul]
      exact congrArg₂ (· - ·) (artin_galois_eq_lem_4148 S D h_step_hyp_38968 hy a) (congrArg _ (artin_galois_eq_lem_4148 S D h_step_hyp_41830 hξ a))
    have h_sum_hyp_140 : ∀ i, ∑ a, lam i a • S.artinGaloisDef_1510 D (Q - n • Z) a = 0 := fun i => by
      rw [Finset.sum_congr rfl fun a _ => by rw [hw a, smul_sub, smul_comm (lam i a) n], Finset.sum_sub_distrib,
        ← Finset.smul_sum, hsum D i, sub_self]
    have h_eq_hyp_8874 := (det_exists_lem_30 K₀ _).1 h_sum_hyp_140
    generalize S.artinGaloisDef_1510 D (Q - n • Z) = w₀ at h_eq_hyp_8874 ⊢
    induction h_eq_hyp_8874 using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      have h := h_norm_lt_hyp_6 (e j) ((h_mem_hyp_2074 (e j)).2 (Submodule.subset_span ⟨j, rfl⟩))
      simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
    | zero => simp
    | add w w' _ _ h h' => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, h, h', add_zero]
    | smul c w _ h => simp only [Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, h, smul_zero]
  · have h := hD (lam i) (fun v core_arithmetic_eq_lem_15176 => h_exp_le_hyp_16 v core_arithmetic_eq_lem_15176 i)
    simpa only [artin_galois_eq_lem_4148 S D h_step_hyp_41830 hξ] using h

end Corollaries.LogCotangent.ArtinGaloisNs266
