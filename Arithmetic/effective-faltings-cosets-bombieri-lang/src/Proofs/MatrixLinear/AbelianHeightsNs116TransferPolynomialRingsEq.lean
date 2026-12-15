module
public import Proofs.WittSubspace.AbelianHeightsNs116LawsProdEq8
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyEq
public import Proofs.MatrixLinear.LogCotangentMatrixLinearLePart2
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.AbelianHeightsNs116
open MvPolynomial TensorProduct

variable (S : MatrixLinearNs708) {m n : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
  {law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
  {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

section Transfer

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R T τ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype τ] {p : MvPolynomial τ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : τ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_194 {q : MvPolynomial (Fin (S.r + 1)) S.E}
    (hq : ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → aeval y q = 0)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) : aeval x q = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, ho⟩ : ∃ o, x o ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  let I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E) :=
    Ideal.span (Set.range fun i => map (algebraMap S.k S.E) (σ i))
  have hmem : X o * q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [mem_zeroLocus_iff] at hy
    have h_step_hyp_1906 : ∀ i, aeval y (σ i) = 0 := fun i => by
      have := hy _ (Ideal.subset_span ⟨i, rfl⟩)
      rwa [aeval_map_algebraMap] at this
    by_cases hy0 : y = 0
    · simp [hy0]
    · rw [map_mul, hq y hy0 h_step_hyp_1906, mul_zero]
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨N, hN⟩ := hmem
  have det_exists_lem_30 : I ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    rw [aeval_map_algebraMap]
    exact hx i
  have h := det_exists_lem_30 hN
  rw [RingHom.mem_ker] at h
  erw [map_pow, map_mul, aeval_X] at h
  exact (mul_eq_zero.mp (pow_eq_zero_iff'.mp h).1).resolve_left ho

private theorem supp_coeff_mem_of_mvpoly_poly_lem_48 {A B : Type} [Fintype A] [Fintype B] {T : Type} [CommRing T] [Algebra S.E T]
    (F : MvPolynomial (A ⊕ B) S.E) (v : A → T) (w : B → T) :
    aeval (Sum.elim v w) F =
      ∑ γ ∈ F.support, (∏ a, v a ^ γ (Sum.inl a)) * (F.coeff γ • ∏ b, w b ^ γ (Sum.inr b)) := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Algebra.smul_def]
  ring

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_40 {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E}
    (hF : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) F = 0)
    {x y : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (hy0 : y ≠ 0)
    (hy : ∀ i, aeval y (σ i) = 0) :
    aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] y l) F = 0 := by
  classical
  let prodDef_40 : F.support → L := fun γ => F.coeff γ.1 • ∏ b, y b ^ γ.1 (Sum.inr b)
  let W : Submodule S.E L := Submodule.span S.E (Set.range prodDef_40)
  have h_step_hyp_56996 : ∀ γ, prodDef_40 γ ∈ W := fun γ => Submodule.subset_span ⟨γ, rfl⟩
  have : Module.Finite S.E W := Module.Finite.span_of_finite S.E (Set.finite_range _)
  let combinatoricsGraphDef_180 := Module.finBasis S.E W
  let lam : F.support → Fin (Module.finrank S.E W) → S.E := fun γ u => combinatoricsGraphDef_180.repr ⟨prodDef_40 γ, h_step_hyp_56996 γ⟩ u
  have hrep : ∀ γ, prodDef_40 γ = ∑ u, lam γ u • (combinatoricsGraphDef_180 u : L) := fun γ => by
    have := congrArg Subtype.val (combinatoricsGraphDef_180.sum_repr ⟨prodDef_40 γ, h_step_hyp_56996 γ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  let H : Fin (Module.finrank S.E W) → MvPolynomial (Fin (S.r + 1)) S.E := fun u =>
    ∑ γ : F.support, C (lam γ u) * ∏ a, X a ^ γ.1 (Sum.inl a)
  have hH : ∀ u, aeval x (H u) = 0 := by
    intro u
    refine polynomial_rings_eq_zero_of_mvpoly_poly_lem_194 S ?_ hx0 hx
    intro a ha0 ha
    have hFa : aeval (Sum.elim (fun l => algebraMap S.E L (a l)) y) F = 0 := by
      have hq : ∀ b : Fin (S.r + 1) → S.E, b ≠ 0 → (∀ i, aeval b (σ i) = 0) →
          aeval b (aeval (Sum.elim (fun l => C (a l)) X) F) = 0 := by
        intro b polynomial_rings_eq_lem_496 hb
        rw [← AlgHom.comp_apply, comp_aeval]
        have h_eq_hyp_9734 : (fun s => aeval b (Sum.elim (fun l => C (a l)) X s)) = Sum.elim a b := by
          funext s
          cases s <;> simp
        rw [h_eq_hyp_9734]
        exact hF a b ha0 polynomial_rings_eq_lem_496 ha hb
      have := polynomial_rings_eq_zero_of_mvpoly_poly_lem_194 S hq hy0 hy
      rw [← AlgHom.comp_apply, comp_aeval] at this
      have h_eq_hyp_9734 : (fun s => aeval y (Sum.elim (fun l => C (a l)) X s)) =
          Sum.elim (fun l => algebraMap S.E L (a l)) y := by
        funext s
        cases s <;> simp
      rw [h_eq_hyp_9734] at this
      exact this
    rw [supp_coeff_mem_of_mvpoly_poly_lem_48] at hFa
    have hsum : (∑ γ : F.support, (∏ l, a l ^ γ.1 (Sum.inl l)) • (⟨prodDef_40 γ, h_step_hyp_56996 γ⟩ : W)) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hFa, ← Finset.sum_coe_sort F.support]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [Submodule.coe_smul, Algebra.smul_def, map_prod, map_pow, prodDef_40]
    have := congrArg (fun w => combinatoricsGraphDef_180.repr w u) hsum
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [← this]
    simp only [H, map_sum, map_mul, aeval_C, map_prod, map_pow, aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, lam]
    exact Finset.sum_congr rfl fun γ _ => mul_comm _ _
  rw [supp_coeff_mem_of_mvpoly_poly_lem_48, ← Finset.sum_coe_sort F.support]
  have h_abs_hyp_36 : ∀ γ : F.support, (∏ a, (x a ⊗ₜ[S.E] (1 : L)) ^ γ.1 (Sum.inl a)) *
      (F.coeff γ • ∏ b, ((1 : L) ⊗ₜ[S.E] y b) ^ γ.1 (Sum.inr b)) =
      ∑ u, (lam γ u • ∏ a, x a ^ γ.1 (Sum.inl a)) ⊗ₜ[S.E] (combinatoricsGraphDef_180 u : L) := by
    intro γ
    have h1 : (∏ a, (x a ⊗ₜ[S.E] (1 : L)) ^ γ.1 (Sum.inl a)) =
        (∏ a, x a ^ γ.1 (Sum.inl a)) ⊗ₜ[S.E] (1 : L) := by
      have := map_prod (Algebra.TensorProduct.includeLeft : L →ₐ[S.E] L ⊗[S.E] L)
        (fun a => x a ^ γ.1 (Sum.inl a)) Finset.univ
      simp only [Algebra.TensorProduct.includeLeft_apply, map_pow] at this
      exact this.symm
    have h2 : F.coeff γ • ∏ b, ((1 : L) ⊗ₜ[S.E] y b) ^ γ.1 (Sum.inr b) = (1 : L) ⊗ₜ[S.E] prodDef_40 γ := by
      have := map_prod (Algebra.TensorProduct.includeRight : L →ₐ[S.E] L ⊗[S.E] L)
        (fun b => y b ^ γ.1 (Sum.inr b)) Finset.univ
      simp only [Algebra.TensorProduct.includeRight_apply, map_pow] at this
      rw [← this, ← tmul_smul]
    rw [h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hrep, tmul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [tmul_smul, smul_tmul']
  simp only [h_abs_hyp_36]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← sum_tmul]
  have := hH u
  simp only [H, map_sum, map_mul, aeval_C, map_prod, map_pow, aeval_X] at this
  have h0 : ∑ γ : F.support, lam γ u • ∏ a, x a ^ γ.1 (Sum.inl a) = 0 := by
    rw [← this]
    exact Finset.sum_congr rfl fun γ _ => by rw [Algebra.smul_def]
  rw [h0, zero_tmul]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_538 {K2 : Type} [Field K2] [Algebra S.E K2] (i i' : L →ₐ[S.E] K2) {A B : Type}
    (v : A → L) (w : B → L) (p : MvPolynomial (A ⊕ B) S.E) :
    Algebra.TensorProduct.productMap i i'
        (aeval (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] w l) p) =
      aeval (Sum.elim (fun l => i (v l)) fun l => i' (w l)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun s => Algebra.TensorProduct.productMap i i'
      (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) (fun l => (1 : L) ⊗ₜ[S.E] w l) s)) =
      Sum.elim (fun l => i (v l)) fun l => i' (w l) := by
    funext s
    cases s <;> simp
  rw [h]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_174 {A B : Type} (v : A → L) (w : B → L) (p : MvPolynomial (A ⊕ B) S.E) :
    Algebra.TensorProduct.lmul' S.E
        (aeval (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] w l) p) =
      aeval (Sum.elim v w) p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun s => Algebra.TensorProduct.lmul' S.E
      (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) (fun l => (1 : L) ⊗ₜ[S.E] w l) s)) = Sum.elim v w := by
    funext s
    cases s <;> simp
  rw [h]

theorem matrix_linear_eq_zero_lem_770 (hσ : Homogeneous2 σ) (IsConvexMeasureExistsPred82 : IsMvpolyPolyMvpolyExistsPred6 S σ) {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0)
    (hx : ∀ i, aeval x (σ i) = 0) (i : S.ι) : aeval x (S.ρ i) = 0 := by
  have := polynomial_rings_eq_zero_of_mvpoly_poly_lem_194 S (q := map (algebraMap S.k S.E) (S.ρ i)) (fun y hy0 hy => by
    obtain ⟨P, hP⟩ := IsConvexMeasureExistsPred82 y hy0 hy
    rw [aeval_map_algebraMap]
    exact PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 S.homogeneous hP i) hx0 hx
  rwa [aeval_map_algebraMap] at this

end Transfer

section Laws

private theorem core_arithmetic_le_lem_1182 (D : Derivation S.E L L) :
    ∃ (K2 : Type) (_ : Field K2) (_ : Algebra S.k K2) (_ : Algebra S.E K2) (_ : IsScalarTower S.k S.E K2)
      (i i' : L →ₐ[S.E] K2) (D' : Derivation S.E K2 K2), Function.Injective (Algebra.TensorProduct.productMap i i') ∧
        (∀ a, D' (i a) = i (D a)) ∧ ∀ c, D' (i' c) = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨K2, _, _, _, _, i, i', hi⟩ := MatrixLinearNs2620.InjStruct32 S.k S.E L L
  obtain ⟨D', h1, h2⟩ := MatrixLinearNs1694.matrix_linear_eq_of_inj_lem_50 i i' hi D 0
  exact ⟨K2, inferInstance, inferInstance, inferInstance, inferInstance, i, i', D', hi, h1, fun c => by
    rw [h2, Derivation.zero_apply, map_zero]⟩

private def mvpolyPolyDef_1308 (p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) (x : Fin (S.r + 1) → L) (D : L → L) :
    L :=
  ∑ m, aeval x (prod_eq_lem_8 (pderiv (Sum.inl m) p)) * D (x m)

private theorem matrix_linear_eq_of_mvpoly_poly_lem_536 (lam : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (o i : Fin (S.r + 1)) (x : Fin (S.r + 1) → L) (D : L → L) :
    mvpolyPolyDef_214 lam o i x D =
      aeval x (prod_eq_lem_8 (lam o)) * mvpolyPolyDef_1308 S (lam i) x D - aeval x (prod_eq_lem_8 (lam i)) * mvpolyPolyDef_1308 S (lam o) x D := by
  simp only [mvpolyPolyDef_214, mvpolyPolyMvpolyDef_120, mvpolyPolyDef_1308, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring

private theorem deriv_sum_eq_of_mvpoly_poly_lem_148 (p q : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) (x : Fin (S.r + 1) → L)
    (D : L → L) :
    ∑ m, aeval (Sum.elim x x) (pderiv (Sum.inl m) (map (algebraMap S.k S.E) p * map (algebraMap S.k S.E) q)) *
        D (x m) = aeval x (prod_eq_lem_8 p) * mvpolyPolyDef_1308 S q x D + aeval x (prod_eq_lem_8 q) * mvpolyPolyDef_1308 S p x D := by
  simp only [Derivation.leibniz, pderiv_map, smul_eq_mul, map_add, map_mul, aeval_map_algebraMap, mvpolyPolyDef_1308,
    ← witt_subspace_eq_of_mvpoly_poly_lem_202, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring

private theorem matrix_linear_eq_lem_9616 (hσ : Homogeneous2 σ) (IsConvexMeasureExistsPred82 : IsMvpolyPolyMvpolyExistsPred6 S σ) (hL : IsMvpolyPolyPropPred110 S σ law)
    {e : Fin (S.r + 1) → S.E} {h_eq_hyp_7248 : Fin (S.r + 1)} (he : (0 : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 e) (he₀ : e h_eq_hyp_7248 = 1)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (j : Fin n) (l : Fin (S.r + 1)) :
    aeval x (prod_eq_lem_8 (law j l)) = algebraMap S.E L (e l) * aeval x (prod_eq_lem_8 (law j h_eq_hyp_7248)) := by
  have := polynomial_rings_eq_zero_of_mvpoly_poly_lem_194 S (q := map (algebraMap S.k S.E) (prod_eq_lem_8 (law j l)) -
    C (e l) * map (algebraMap S.k S.E) (prod_eq_lem_8 (law j h_eq_hyp_7248))) ?_ hx0 hx
  · rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, sub_eq_zero] at this
    exact this
  · intro y hy0 hy
    obtain ⟨P, hP⟩ := IsConvexMeasureExistsPred82 y hy0 hy
    have h_step_hyp_23300 : P.ArtinGaloisNs2186 σ := (PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ideal_iff_lem_104 hσ hP).2 hy
    obtain ⟨-, hs⟩ := hL P P y y h_step_hyp_23300 h_step_hyp_23300 hP hP
    rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, witt_subspace_eq_of_mvpoly_poly_lem_202, witt_subspace_eq_of_mvpoly_poly_lem_202,
      Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hz : ∀ l', aeval (Sum.elim y y) (law j l') = 0
    · rw [hz l, hz h_eq_hyp_7248, mul_zero, sub_zero]
    · push Not at hz
      obtain ⟨l1, val_fld_1682⟩ := hz
      have h0 := hs j l1 val_fld_1682
      rw [sub_self] at h0
      obtain ⟨u, -, hu⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 he h0
      have h1 := congrFun hu l
      have h2 := congrFun hu h_eq_hyp_7248
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2, he₀]
      ring

private theorem deriv_sum_eq_zero_of_mvpoly_poly_lem_18 {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E}
    (hF : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) F = 0)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (D : Derivation S.E L L) :
    ∑ m, aeval (Sum.elim x x) (pderiv (Sum.inl m) F) * D (x m) = 0 := by
  obtain ⟨K2, _, _, _, _, i, i', D', hi, hD1, val_fld_5152⟩ := core_arithmetic_le_lem_1182 S D
  have hT := matrix_linear_eq_zero_of_mvpoly_poly_lem_40 S hF hx0 hx hx0 hx
  have hK : aeval (Sum.elim (fun l => i (x l)) fun l => i' (x l)) F = 0 := by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_538 S i i', hT, map_zero]
  have h_ne_zero_hyp_1494 := congrArg D' hK
  rw [MatrixLinearNs1930.mvpoly_poly_eq_lem_6, map_zero, Fintype.sum_sum_type] at h_ne_zero_hyp_1494
  simp only [Sum.elim_inl, Sum.elim_inr, hD1, val_fld_5152, smul_zero, smul_eq_mul, mul_zero, Finset.sum_const_zero,
    add_zero] at h_ne_zero_hyp_1494
  let tt : L ⊗[S.E] L := ∑ m, aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
    (pderiv (Sum.inl m) F) * (D (x m) ⊗ₜ[S.E] (1 : L))
  have h_ne_hyp_304 : Algebra.TensorProduct.productMap i i' tt = 0 := by
    simp only [tt, map_sum, map_mul, matrix_linear_eq_of_mvpoly_poly_lem_538, Algebra.TensorProduct.productMap_apply_tmul, map_one,
      mul_one]
    exact h_ne_zero_hyp_1494
  have h0 : tt = 0 := hi (h_ne_hyp_304.trans (map_zero _).symm)
  have := congrArg (Algebra.TensorProduct.lmul' S.E) h0
  simp only [tt, map_sum, map_mul, matrix_linear_eq_of_mvpoly_poly_lem_174, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, map_zero] at this
  exact this

end Laws

theorem sum_eq_lem_2446 (hΛ : ∀ b, S.ω.Λ b = ∅) (hσ : Homogeneous2 σ) (IsConvexMeasureExistsPred82 : IsMvpolyPolyMvpolyExistsPred6 S σ) (hL : IsMvpolyPolyPropPred110 S σ law)
    {e : Fin (S.r + 1) → S.E} {h_eq_hyp_7248 : Fin (S.r + 1)} (he : (0 : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 e) (he₀ : e h_eq_hyp_7248 = 1)
    {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → L} (hxo : x o = 1) (hx : ∀ i, aeval x (σ i) = 0)
    (D : Derivation S.E L L) (j : Fin n) (a : Fin S.ω.g) :
    aeval x (prod_eq_lem_8 (law j h_eq_hyp_7248)) ^ 2 * S.ω.value_2 a o x D =
      ∑ i, algebraMap S.E L (aeval e (S.ω.c a h_eq_hyp_7248 i)) * mvpolyPolyDef_214 (law j) h_eq_hyp_7248 i x D := by
  classical
  have hx0 : x ≠ 0 := fun h => by simp [h] at hxo
  set g := aeval x (prod_eq_lem_8 (law j h_eq_hyp_7248)) with h_step_hyp_44526
  have val_fld_4140 : ∀ l, aeval x (prod_eq_lem_8 (law j l)) = algebraMap S.E L (e l) * g := fun l =>
    matrix_linear_eq_lem_9616 S hσ IsConvexMeasureExistsPred82 hL he he₀ hx0 hx j l
  have hqv : ∀ l, mvpolyPolyDef_214 (law j) h_eq_hyp_7248 l x D =
      g * (mvpolyPolyDef_1308 S (law j l) x D - algebraMap S.E L (e l) * mvpolyPolyDef_1308 S (law j h_eq_hyp_7248) x D) := fun l => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_536, val_fld_4140 l, ← h_step_hyp_44526]
    ring
  by_cases hg : g = 0
  · simp only [hqv, hg]
    simp
  obtain ⟨K2, _, _, _, _, i, i', D', hi, hD1, val_fld_5152⟩ := core_arithmetic_le_lem_1182 S D
  obtain ⟨Z, h_step_hyp_40460⟩ : ∃ Z : Fin (S.r + 1) → L ⊗[S.E] L, Z = fun l =>
      aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
        (map (algebraMap S.k S.E) (law j l)) := ⟨_, rfl⟩
  obtain ⟨v, h_step_hyp_56988⟩ : ∃ v : Fin (S.r + 1) → K2, v = fun l => i (x l) := ⟨_, rfl⟩
  obtain ⟨v', h_step_hyp_51560⟩ : ∃ v' : Fin (S.r + 1) → K2, v' = fun l => i' (x l) := ⟨_, rfl⟩
  obtain ⟨z, h_step_hyp_18292⟩ : ∃ z : Fin (S.r + 1) → K2, z = fun l => Algebra.TensorProduct.productMap i i' (Z l) :=
    ⟨_, rfl⟩
  have hz : ∀ l, z l = aeval (Sum.elim v v') (law j l) := fun l => by
    rw [h_step_hyp_18292, h_step_hyp_40460, h_step_hyp_56988, h_step_hyp_51560]
    show Algebra.TensorProduct.productMap i i' (aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L))
      fun l => (1 : L) ⊗ₜ[S.E] x l) (map (algebraMap S.k S.E) (law j l))) = _
    rw [matrix_linear_eq_of_mvpoly_poly_lem_538 S i i' x x, aeval_map_algebraMap]
  have h_val_lt_hyp_10 : ∀ l, aeval v (S.ρ l) = 0 := fun l => by
    have := congrArg (i.restrictScalars S.k) (matrix_linear_eq_zero_lem_770 S hσ IsConvexMeasureExistsPred82 hx0 hx l)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at this
    rw [h_step_hyp_56988]
    exact this
  have h_step_hyp_18466 : ∀ l, aeval v' (S.ρ l) = 0 := fun l => by
    have := congrArg (i'.restrictScalars S.k) (matrix_linear_eq_zero_lem_770 S hσ IsConvexMeasureExistsPred82 hx0 hx l)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at this
    rw [h_step_hyp_51560]
    exact this
  have hvo : v o = 1 := by simp [h_step_hyp_56988, hxo]
  have h_step_hyp_45190 : v' o = 1 := by simp [h_step_hyp_51560, hxo]
  obtain ⟨ArtinGaloisNs1088, h_step_hyp_29500⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous h_val_lt_hyp_10 ⟨o, hΛ o, by rw [hvo]; exact one_ne_zero⟩
  obtain ⟨MatrixLinearNs972, h_step_hyp_45786⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous h_step_hyp_18466 ⟨o, hΛ o, by rw [h_step_hyp_45190]; exact one_ne_zero⟩
  have h_coeff_ne_hyp : z h_eq_hyp_7248 ≠ 0 := by
    intro h0
    apply hg
    have h1 : Z h_eq_hyp_7248 = 0 := hi ((congrFun h_step_hyp_18292 h_eq_hyp_7248).symm.trans h0 |>.trans (map_zero _).symm)
    have := congrArg (Algebra.TensorProduct.lmul' S.E) h1
    rw [h_step_hyp_40460, map_zero] at this
    beta_reduce at this
    rw [matrix_linear_eq_of_mvpoly_poly_lem_174, aeval_map_algebraMap] at this
    rw [h_step_hyp_44526, witt_subspace_eq_of_mvpoly_poly_lem_202]
    exact this
  obtain ⟨j', l', hjl⟩ := S.G.complete K2 ArtinGaloisNs1088 MatrixLinearNs972 v v' h_step_hyp_29500 h_step_hyp_45786
  let w : Fin (S.r + 1) → K2 := fun l => aeval (Sum.elim v v') (S.G.law j' l)
  have hw : ((S.G.group K2).sub ArtinGaloisNs1088 MatrixLinearNs972).ConvexMeasureNs74 w := S.G.sound K2 ArtinGaloisNs1088 MatrixLinearNs972 v v' h_step_hyp_29500 h_step_hyp_45786 j' l' hjl
  have artin_galois_exists_of_submodule_matrix_lem : ∀ a b, z a * w b = z b * w a := by
    intro a b
    let N : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
      map (algebraMap S.k S.E) (law j a) * map (algebraMap S.k S.E) (S.G.law j' b) -
        map (algebraMap S.k S.E) (law j b) * map (algebraMap S.k S.E) (S.G.law j' a)
    have hN : ∀ a0 matrix_linear_eq_lem_4104 : Fin (S.r + 1) → S.E, a0 ≠ 0 → matrix_linear_eq_lem_4104 ≠ 0 → (∀ i, aeval a0 (σ i) = 0) →
        (∀ i, aeval matrix_linear_eq_lem_4104 (σ i) = 0) → aeval (Sum.elim a0 matrix_linear_eq_lem_4104) N = 0 := by
      intro a0 matrix_linear_eq_lem_4104 ha0 polynomial_rings_eq_lem_496 ha hb
      obtain ⟨P, hP⟩ := IsConvexMeasureExistsPred82 a0 ha0 ha
      obtain ⟨Q, hQ⟩ := IsConvexMeasureExistsPred82 matrix_linear_eq_lem_4104 polynomial_rings_eq_lem_496 hb
      obtain ⟨-, hs⟩ := hL P Q a0 matrix_linear_eq_lem_4104 ((PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ideal_iff_lem_104 hσ hP).2 ha)
        ((PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ideal_iff_lem_104 hσ hQ).2 hb) hP hQ
      simp only [N, map_sub, map_mul, aeval_map_algebraMap]
      by_cases matrix_linear_eq_lem_13028 : ∀ l, aeval (Sum.elim a0 matrix_linear_eq_lem_4104) (law j l) = 0
      · rw [matrix_linear_eq_lem_13028 a, matrix_linear_eq_lem_13028 b]
        ring
      by_cases hz2 : ∀ l, aeval (Sum.elim a0 matrix_linear_eq_lem_4104) (S.G.law j' l) = 0
      · rw [hz2 a, hz2 b]
        ring
      push Not at matrix_linear_eq_lem_13028 hz2
      obtain ⟨l1, val_fld_1682⟩ := matrix_linear_eq_lem_13028
      obtain ⟨sqrtNormIntegralDef, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := hz2
      obtain ⟨u, -, hu⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 (hs j l1 val_fld_1682) (S.G.sound S.E P Q a0 matrix_linear_eq_lem_4104 hP hQ j' sqrtNormIntegralDef polynomial_rings_mem_of_mvpoly_poly_lem_170)
      have h1 := congrFun hu a
      have h2 := congrFun hu b
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2]
      ring
    have hT := matrix_linear_eq_zero_of_mvpoly_poly_lem_40 S hN hx0 hx hx0 hx
    have hK := congrArg (Algebra.TensorProduct.productMap i i') hT
    rw [matrix_linear_eq_of_mvpoly_poly_lem_538, map_zero] at hK
    simp only [N, map_sub, map_mul, aeval_map_algebraMap] at hK
    rw [hz a, hz b]
    rw [← h_step_hyp_56988, ← h_step_hyp_51560] at hK
    exact sub_eq_zero.mp hK
  have hwo : w h_eq_hyp_7248 ≠ 0 := by
    intro h0
    apply hw.matrix_linear_ne_zero_lem_18
    funext b
    have := artin_galois_exists_of_submodule_matrix_lem h_eq_hyp_7248 b
    rw [h0, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left h_coeff_ne_hyp
  let core_arithmetic_eq_lem_5790 : Fin (S.r + 1) → K2 := fun l => z l / z h_eq_hyp_7248
  have h_step_hyp_27524 : core_arithmetic_eq_lem_5790 = (w h_eq_hyp_7248)⁻¹ • w := funext fun l => by
    simp only [core_arithmetic_eq_lem_5790, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_iff h_coeff_ne_hyp]
    have := artin_galois_exists_of_submodule_matrix_lem h_eq_hyp_7248 l
    field_simp
    linear_combination -this
  have h_step_hyp_22656 : ((S.G.group K2).sub ArtinGaloisNs1088 MatrixLinearNs972).ConvexMeasureNs74 core_arithmetic_eq_lem_5790 := by
    rw [h_step_hyp_27524]
    exact hw.smul (inv_ne_zero hwo)
  have h_step_hyp_38422 : S.ω.IsAbelianHeightsEqZeroPred8 h_eq_hyp_7248 core_arithmetic_eq_lem_5790 := ⟨hΛ h_eq_hyp_7248, div_self h_coeff_ne_hyp, PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 S.homogeneous h_step_hyp_22656⟩
  have h_step_hyp_25646 : S.ω.IsAbelianHeightsEqZeroPred8 o v := ⟨hΛ o, hvo, h_val_lt_hyp_10⟩
  have h_step_hyp_27546 : S.ω.IsAbelianHeightsEqZeroPred8 o v' := ⟨hΛ o, h_step_hyp_45190, h_step_hyp_18466⟩
  let D2 : Derivation S.k K2 K2 := D'.restrictScalars S.k
  have sumDef_264 := (PolynomialRingsNs1216.PolynomialRingsNs1508.sum_eq_lem_32 S.G S.homogeneous a D2).map_sub ArtinGaloisNs1088 MatrixLinearNs972
  rw [PolynomialRingsNs1216.PolynomialRingsNs1508.zmod_eq_lem_400 S.G S.homogeneous a D2 h_step_hyp_29500 h_step_hyp_25646,
    PolynomialRingsNs1216.PolynomialRingsNs1508.zmod_eq_lem_400 S.G S.homogeneous a D2 h_step_hyp_45786 h_step_hyp_27546] at sumDef_264
  erw [PolynomialRingsNs1216.PolynomialRingsNs1508.zmod_eq_lem_400 S.G S.homogeneous a D2 h_step_hyp_22656 h_step_hyp_38422] at sumDef_264
  have h_step_hyp_27636 : S.ω.value_2 a o v' D2 = 0 := by
    unfold PolynomialRingsNs1216.value_2
    refine Finset.sum_eq_zero fun l _ => ?_
    show aeval v' (S.ω.c a o l) * D' (v' l) = 0
    simp only [h_step_hyp_51560, val_fld_5152, mul_zero]
  have hcomm : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval v q = i (aeval x q) := fun q => by
    have := (AlgHom.comp_apply (i.restrictScalars S.k) (aeval x) q).symm
    rw [comp_aeval] at this
    rw [h_step_hyp_56988]
    exact this.symm
  have h_step_hyp_51798 : S.ω.value_2 a o v D2 = i (S.ω.value_2 a o x D) := by
    unfold PolynomialRingsNs1216.value_2
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show aeval v (S.ω.c a o l) * D' (v l) = _
    rw [hcomm, map_mul]
    congr 1
    simp only [h_step_hyp_56988, hD1]
  rw [h_step_hyp_27636, sub_zero, h_step_hyp_51798] at sumDef_264
  set ζ := z h_eq_hyp_7248 with hζ
  have h_step_hyp_41624 : core_arithmetic_eq_lem_5790 = ζ⁻¹ • z := funext fun l => by
    simp only [core_arithmetic_eq_lem_5790, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, hζ]
  have val_fld_1674 : ζ ^ (S.ω.M + 2) * i (S.ω.value_2 a o x D) =
      ∑ l, aeval z (S.ω.c a h_eq_hyp_7248 l) * (ζ * D' (z l) - z l * D' ζ) := by
    rw [← sumDef_264]
    unfold PolynomialRingsNs1216.value_2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show ζ ^ (S.ω.M + 2) * (aeval core_arithmetic_eq_lem_5790 (S.ω.c a h_eq_hyp_7248 l) * D' (core_arithmetic_eq_lem_5790 l)) = _
    have hA : aeval core_arithmetic_eq_lem_5790 (S.ω.c a h_eq_hyp_7248 l) = (ζ⁻¹) ^ S.ω.M * aeval z (S.ω.c a h_eq_hyp_7248 l) := by
      rw [h_step_hyp_41624, polynomial_rings_eq_of_mvpoly_poly_lem_662 (S.ω.homogeneous a h_eq_hyp_7248 l)]
    have hC : core_arithmetic_eq_lem_5790 l * ζ = z l := div_mul_cancel₀ (z l) h_coeff_ne_hyp
    have hB : ζ * D' (core_arithmetic_eq_lem_5790 l) = D' (z l) - core_arithmetic_eq_lem_5790 l * D' ζ := by
      have h := D'.leibniz (core_arithmetic_eq_lem_5790 l) ζ
      rw [hC, smul_eq_mul, smul_eq_mul] at h
      rw [h]
      ring
    have hP : ζ ^ (S.ω.M + 2) * (ζ⁻¹) ^ S.ω.M = ζ ^ 2 := by
      rw [pow_add, mul_comm (ζ ^ S.ω.M), mul_assoc, ← mul_pow, mul_inv_cancel₀ h_coeff_ne_hyp, one_pow, mul_one]
    linear_combination (ζ ^ (S.ω.M + 2) * D' (core_arithmetic_eq_lem_5790 l)) * hA + (aeval z (S.ω.c a h_eq_hyp_7248 l) * D' (core_arithmetic_eq_lem_5790 l)) * hP +
      (aeval z (S.ω.c a h_eq_hyp_7248 l) * ζ) * hB - (aeval z (S.ω.c a h_eq_hyp_7248 l) * D' ζ) * hC
  rw [hζ] at val_fld_1674
  obtain ⟨IsMvpolyPolyDerivEventuallyPred2, h_step_hyp_53188⟩ : ∃ IsMvpolyPolyDerivEventuallyPred2 : Fin (S.r + 1) → L ⊗[S.E] L, IsMvpolyPolyDerivEventuallyPred2 = fun l => ∑ m,
      aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
        (pderiv (Sum.inl m) (map (algebraMap S.k S.E) (law j l))) * (D (x m) ⊗ₜ[S.E] (1 : L)) := ⟨_, rfl⟩
  have val_fld_5042 : ∀ l, Algebra.TensorProduct.productMap i i' (IsMvpolyPolyDerivEventuallyPred2 l) = D' (z l) := fun l => by
    rw [hz l, (aeval_map_algebraMap S.E _ _).symm, MatrixLinearNs1930.mvpoly_poly_eq_lem_6, Fintype.sum_sum_type, h_step_hyp_53188]
    simp only [Sum.elim_inl, Sum.elim_inr, h_step_hyp_56988, h_step_hyp_51560, hD1, val_fld_5152, smul_zero, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, add_zero, map_sum, map_mul, matrix_linear_eq_of_mvpoly_poly_lem_538,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  have h_step_hyp_12868 : ∀ l, Algebra.TensorProduct.productMap i i' (Z l) = z l := fun l => by rw [h_step_hyp_18292]
  have h_step_hyp_9172 : ∀ l, Algebra.TensorProduct.productMap i i' (aeval Z (map (algebraMap S.k S.E) (S.ω.c a h_eq_hyp_7248 l))) =
      aeval z (S.ω.c a h_eq_hyp_7248 l) := fun l => by
    rw [← AlgHom.comp_apply, comp_aeval, aeval_map_algebraMap, h_step_hyp_18292]
  have zmodDef_48 : Algebra.TensorProduct.productMap i i' (S.ω.value_2 a o x D ⊗ₜ[S.E] (1 : L)) =
      i (S.ω.value_2 a o x D) := by
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  obtain ⟨polynomialRingsDef_896, h_tendsto_hyp_58⟩ : ∃ polynomialRingsDef_896 : L ⊗[S.E] L, polynomialRingsDef_896 = Z h_eq_hyp_7248 ^ (S.ω.M + 2) * (S.ω.value_2 a o x D ⊗ₜ[S.E] (1 : L)) -
      ∑ l, aeval Z (map (algebraMap S.k S.E) (S.ω.c a h_eq_hyp_7248 l)) * (Z h_eq_hyp_7248 * IsMvpolyPolyDerivEventuallyPred2 l - Z l * IsMvpolyPolyDerivEventuallyPred2 h_eq_hyp_7248) := ⟨_, rfl⟩
  have val_fld_2864 : polynomialRingsDef_896 = 0 := by
    apply hi
    rw [map_zero, h_tendsto_hyp_58, map_sub, map_mul, map_pow, map_sum, zmodDef_48, h_step_hyp_12868]
    simp only [map_mul, map_sub, h_step_hyp_9172, val_fld_5042, h_step_hyp_12868]
    linear_combination val_fld_1674
  have h_step_hyp_59316 : ∀ l, Algebra.TensorProduct.lmul' S.E (Z l) = algebraMap S.E L (e l) * g := fun l => by
    rw [h_step_hyp_40460]
    beta_reduce
    rw [matrix_linear_eq_of_mvpoly_poly_lem_174, aeval_map_algebraMap, ← witt_subspace_eq_of_mvpoly_poly_lem_202, val_fld_4140 l]
  have h_step_hyp_21360 : ∀ l, Algebra.TensorProduct.lmul' S.E (IsMvpolyPolyDerivEventuallyPred2 l) = mvpolyPolyDef_1308 S (law j l) x D := fun l => by
    rw [h_step_hyp_53188]
    beta_reduce
    rw [map_sum]
    unfold mvpolyPolyDef_1308
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_174, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, pderiv_map, aeval_map_algebraMap,
      witt_subspace_eq_of_mvpoly_poly_lem_202]
  have hcx : ∀ l, Algebra.TensorProduct.lmul' S.E (aeval Z (map (algebraMap S.k S.E) (S.ω.c a h_eq_hyp_7248 l))) =
      g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a h_eq_hyp_7248 l)) := fun l => by
    rw [← AlgHom.comp_apply, comp_aeval, aeval_map_algebraMap]
    simp only [h_step_hyp_59316]
    rw [show (fun l => algebraMap S.E L (e l) * g) = g • (algebraMap S.E L ∘ e) from
      funext fun l => by simp [mul_comm], polynomial_rings_eq_of_mvpoly_poly_lem_662 (S.ω.homogeneous a h_eq_hyp_7248 l),
      aeval_algebraMap_apply L e]
  have val_fld_5668 : Algebra.TensorProduct.lmul' S.E polynomialRingsDef_896 = g ^ (S.ω.M + 2) * S.ω.value_2 a o x D -
      ∑ l, (g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a h_eq_hyp_7248 l))) *
        (g * mvpolyPolyDef_1308 S (law j l) x D - (algebraMap S.E L (e l) * g) * mvpolyPolyDef_1308 S (law j h_eq_hyp_7248) x D) := by
    rw [h_tendsto_hyp_58, map_sub, map_mul, map_pow, map_sum, h_step_hyp_59316, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, he₀,
      map_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, hcx, map_sub, map_mul, map_mul, h_step_hyp_59316, h_step_hyp_59316, h_step_hyp_21360, h_step_hyp_21360, he₀, map_one, one_mul]
  have hfin := val_fld_5668.symm.trans ((congrArg (Algebra.TensorProduct.lmul' S.E) val_fld_2864).trans (map_zero _))
  simp only [hqv]
  apply mul_left_cancel₀ (pow_ne_zero S.ω.M hg)
  rw [Finset.mul_sum]
  have hsum : ∑ l, g ^ S.ω.M * (algebraMap S.E L (aeval e (S.ω.c a h_eq_hyp_7248 l)) *
      (g * (mvpolyPolyDef_1308 S (law j l) x D - algebraMap S.E L (e l) * mvpolyPolyDef_1308 S (law j h_eq_hyp_7248) x D))) =
      ∑ l, (g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a h_eq_hyp_7248 l))) *
        (g * mvpolyPolyDef_1308 S (law j l) x D - (algebraMap S.E L (e l) * g) * mvpolyPolyDef_1308 S (law j h_eq_hyp_7248) x D) :=
    Finset.sum_congr rfl fun l _ => by ring
  rw [hsum]
  linear_combination hfin

theorem matrix_linear_eq_lem_2372 (hσ : Homogeneous2 σ) (IsConvexMeasureExistsPred82 : IsMvpolyPolyMvpolyExistsPred6 S σ) (hL : IsMvpolyPolyPropPred110 S σ law)
    {e : Fin (S.r + 1) → S.E} {h_eq_hyp_7248 : Fin (S.r + 1)} (he : (0 : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 e) (he₀ : e h_eq_hyp_7248 = 1)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (D : Derivation S.E L L) (j j' : Fin n)
    (i : Fin (S.r + 1)) :
    aeval x (prod_eq_lem_8 (law j' h_eq_hyp_7248)) ^ 2 * mvpolyPolyDef_214 (law j) h_eq_hyp_7248 i x D =
      aeval x (prod_eq_lem_8 (law j h_eq_hyp_7248)) ^ 2 * mvpolyPolyDef_214 (law j') h_eq_hyp_7248 i x D := by
  let M : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
    map (algebraMap S.k S.E) (law j i) * map (algebraMap S.k S.E) (law j' h_eq_hyp_7248) -
      map (algebraMap S.k S.E) (law j' i) * map (algebraMap S.k S.E) (law j h_eq_hyp_7248)
  have hM : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) M = 0 := by
    intro a b ha0 polynomial_rings_eq_lem_496 ha hb
    obtain ⟨P, hP⟩ := IsConvexMeasureExistsPred82 a ha0 ha
    obtain ⟨Q, hQ⟩ := IsConvexMeasureExistsPred82 b polynomial_rings_eq_lem_496 hb
    obtain ⟨-, hs⟩ := hL P Q a b ((PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ideal_iff_lem_104 hσ hP).2 ha) ((PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ideal_iff_lem_104 hσ hQ).2 hb)
      hP hQ
    simp only [M, map_sub, map_mul, aeval_map_algebraMap]
    by_cases hz : ∀ l, aeval (Sum.elim a b) (law j l) = 0
    · rw [hz i, hz h_eq_hyp_7248]
      ring
    by_cases hz' : ∀ l, aeval (Sum.elim a b) (law j' l) = 0
    · rw [hz' i, hz' h_eq_hyp_7248]
      ring
    push Not at hz hz'
    obtain ⟨l1, val_fld_1682⟩ := hz
    obtain ⟨sqrtNormIntegralDef, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := hz'
    obtain ⟨u, -, hu⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 (hs j l1 val_fld_1682) (hs j' sqrtNormIntegralDef polynomial_rings_mem_of_mvpoly_poly_lem_170)
    have h1 := congrFun hu i
    have h2 := congrFun hu h_eq_hyp_7248
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2]
    ring
  have hd := deriv_sum_eq_zero_of_mvpoly_poly_lem_18 S hM hx0 hx D
  simp only [M, map_sub, Finset.sum_sub_distrib, sub_mul] at hd
  rw [deriv_sum_eq_of_mvpoly_poly_lem_148, deriv_sum_eq_of_mvpoly_poly_lem_148] at hd
  rw [matrix_linear_eq_of_mvpoly_poly_lem_536, matrix_linear_eq_of_mvpoly_poly_lem_536, matrix_linear_eq_lem_9616 S hσ IsConvexMeasureExistsPred82 hL he he₀ hx0 hx j i,
    matrix_linear_eq_lem_9616 S hσ IsConvexMeasureExistsPred82 hL he he₀ hx0 hx j' i]
  rw [matrix_linear_eq_lem_9616 S hσ IsConvexMeasureExistsPred82 hL he he₀ hx0 hx j i, matrix_linear_eq_lem_9616 S hσ IsConvexMeasureExistsPred82 hL he he₀ hx0 hx j' i] at hd
  linear_combination (aeval x (prod_eq_lem_8 (law j h_eq_hyp_7248)) * aeval x (prod_eq_lem_8 (law j' h_eq_hyp_7248))) * hd

end Corollaries.LogCotangent.AbelianHeightsNs116
