module
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.ArtinGalois.LogCotangentLinearArtinGalois1012

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs1372
open MvPolynomial ArtinGaloisLinearNs

variable (S : MatrixLinearNs708) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem artin_galois_eq_lem_8978 {P : S.G.CoreArithmeticNs62 K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h_step_hyp_44974 : P.ConvexMeasureNs74 ξ)
    (h_step_hyp_59752 : ξ o = 1) (hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) {f g : K →ₐ[S.E] K}
    (hfg : S.G.map S.homogeneous (f.restrictScalars S.k) P = S.G.map S.homogeneous (g.restrictScalars S.k) P) :
    f = g := by
  have h1 := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (f.restrictScalars S.k) h_step_hyp_44974
  have h2 := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (g.restrictScalars S.k) h_step_hyp_44974
  rw [hfg] at h1
  obtain ⟨u, -, h_step_hyp_61118⟩ := h2.artin_galois_ne_zero_lem_280 h1
  have hu1 : u = 1 := by simpa [h_step_hyp_59752] using (congrFun h_step_hyp_61118 o).symm
  have h_step_hyp_46074 : (fun i => f (ξ i)) = fun i => g (ξ i) := by
    funext i
    simpa [hu1] using congrFun h_step_hyp_61118 i
  ext z
  have hmem : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  obtain ⟨a, b, rfl⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ z).1 hmem
  have hq : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, f (aeval ξ q) = g (aeval ξ q) := fun q => by
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval, h_step_hyp_46074]
  rw [map_div₀, map_div₀, hq a, hq b]

private theorem convex_measure_eq_lem_6604 (τ : K ≃ₐ[S.E] K) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E K K, ∀ t, D' (τ t) = τ (D t) := by
  refine ⟨Derivation.mk' (τ.toLinearMap.comp (D.toLinearMap.comp τ.symm.toLinearMap)) fun a b => ?_, fun t => ?_⟩
  · show τ (D (τ.symm (a * b))) = a • τ (D (τ.symm b)) + b • τ (D (τ.symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]
  · show τ (D (τ.symm (τ t))) = τ (D t)
    rw [AlgEquiv.symm_apply_apply]

private theorem artin_galois_eq_lem_1096 {P : S.G.CoreArithmeticNs62 K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.IsAbelianHeightsEqZeroPred8 o ξ)
    (h_step_hyp_44974 : P.ConvexMeasureNs74 ξ) {b : S.G.CoreArithmeticNs62 S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b)
    (D D' : Derivation S.E K K) (hD : ∀ t, D' (τ t) = τ (D t)) (a : Fin S.ω.g) :
    S.ω.value_2 a o ξ D' = τ (S.ω.value_2 a o ξ D) := by
  have h1 := S.G.abelian_heights_eq_lem_336 S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) (fun t => hD t) P
  have h2 := congrFun (S.submodule_iff_lem_166 D' b) a
  change S.G.sum_eq_lem_32 S.homogeneous a (D'.restrictScalars S.k) (S.const K b) = 0 at h2
  have e1 := S.G.zmod_eq_lem_400 S.homogeneous a (D'.restrictScalars S.k) h_step_hyp_44974 h
  have e2 := S.G.zmod_eq_lem_400 S.homogeneous a (D.restrictScalars S.k) h_step_hyp_44974 h
  rw [hτ, map_add, h2, add_zero, e1, e2] at h1
  exact h1

theorem artin_galois_prop_lem_900 {P : S.G.CoreArithmeticNs62 K}
    (hP : S.CoreArithmeticNs18 P) {S₀ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)} (h_eq_hyp_2056 : S₀ ≤ S.artinGaloisDef_1462 P) (log_height_le_lem_26 : MatrixLinearNs18 S₀)
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.IsAbelianHeightsEqZeroPred8 o ξ) (h_step_hyp_44974 : P.ConvexMeasureNs74 ξ) (C : IntermediateField S.E K)
    (hN : ∀ D : Derivation S.E K K,
      MatrixLinearNs836 (fun (D : Derivation S.E K K) a => S.ω.value_2 a o ξ D) D ↔ ∀ f ∈ C, D f = 0)
    {s : S.G.CoreArithmeticNs62 S.E} (hs : s ∈ S₀) (τ : K →ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s) (f : K) (hf : f ∈ C) : τ f = f := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  have hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := MatrixLinearNs708.CoreArithmeticNs18.artin_galois_eq_lem_5068 S hP h_step_hyp_44974 h.2.1
  obtain ⟨T, hT⟩ := MatrixLinearNs708.CoreArithmeticNs18.core_arithmetic_prop_lem_1742 S hP
  obtain ⟨m, e', σ, h_step_hyp_18106, h_step_hyp_24244, h_step_hyp_38482⟩ :=
    MatrixLinearNs1930.submodule_exists_lem_8 (LinearMap.range (artinGaloisDef_1012 (E := S.E) S.ω o ξ))
  have h_step_hyp_26190 : ∀ (b : S.artinGaloisDef_1462 P) s' a, T (.ofAdd b) (e' s' a) = e' s' a := by
    intro b s' a
    set TensorLiouvilleStruct34 := T (.ofAdd b)
    have hV : ∀ v ∈ LinearMap.range (artinGaloisDef_1012 (E := S.E) S.ω o ξ),
        (fun a => TensorLiouvilleStruct34 (v a)) ∈ LinearMap.range (artinGaloisDef_1012 (E := S.E) S.ω o ξ) := by
      rintro _ ⟨D, rfl⟩
      obtain ⟨D', hD'⟩ := convex_measure_eq_lem_6604 S TensorLiouvilleStruct34 D
      exact ⟨D', funext fun a => artin_galois_eq_lem_1096 S h h_step_hyp_44974 TensorLiouvilleStruct34 (hT b) D D' hD' a⟩
    have h1 := h_step_hyp_38482 _ (hV _ (h_step_hyp_18106 s'))
    have h3 : ∀ t, TensorLiouvilleStruct34 (e' s' (σ t)) = if s' = t then 1 else 0 := fun t => by
      rw [h_step_hyp_24244]
      split_ifs <;> simp
    have h4 : (∑ t, TensorLiouvilleStruct34 (e' s' (σ t)) • e' t) = e' s' := by
      simp only [h3, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (congrFun h1 a).trans (congrFun h4 a)
  have h_scheme_eq_hyp_10 : ∀ D : Derivation S.E K K, (∀ s' a, D (e' s' a) = 0) →
      MatrixLinearNs836 (fun (D : Derivation S.E K K) a => S.ω.value_2 a o ξ D) D := by
    intro D hD u
    have hu := h_step_hyp_38482 _ (LinearMap.mem_range_self (artinGaloisDef_1012 (E := S.E) S.ω o ξ) u)
    have h_step_hyp_36800 : (fun a => D (artinGaloisDef_1012 S.ω o ξ u a)) = ∑ t, D (artinGaloisDef_1012 S.ω o ξ u (σ t)) • e' t := by
      funext a
      conv_lhs => rw [hu]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Derivation.leibniz, hD, mul_zero,
        smul_zero, zero_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    obtain ⟨s₁, hs₁⟩ := (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (h_step_hyp_18106 t) :
      ∑ t, D (artinGaloisDef_1012 S.ω o ξ u (σ t)) • e' t ∈ LinearMap.range (artinGaloisDef_1012 (E := S.E) S.ω o ξ))
    exact ⟨s₁, h_step_hyp_36800.trans hs₁.symm⟩
  set τ' : Multiplicative S₀ →* (K ≃ₐ[S.E] K) :=
    T.comp (AddMonoidHom.toMultiplicative (AddSubgroup.inclusion h_eq_hyp_2056)) with hτ'
  set L := IntermediateField.fixedField τ'.range
  have hL : ∀ (y : L) (b : Multiplicative S₀), τ' b y = y := fun y b => by
    have hy := y.2
    rw [IntermediateField.mem_fixedField_iff] at hy
    exact hy _ ⟨b, rfl⟩
  have h_le_hyp_12244 : ∀ s' a, e' s' a ∈ L := fun s' a => by
    rw [IntermediateField.mem_fixedField_iff]
    rintro g ⟨b, rfl⟩
    exact h_step_hyp_26190 (AddSubgroup.inclusion h_eq_hyp_2056 (Multiplicative.toAdd b)) s' a
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap S.E L).injective
  have halg : IsAlgebraic L f := by
    refine MatrixLinearNs1930.matrix_linear_prop_lem_2136 fun D => ?_
    have hst := h_scheme_eq_hyp_10 (D.restrictScalars S.E) fun s' a => D.map_algebraMap ⟨e' s' a, h_le_hyp_12244 s' a⟩
    exact (hN _).1 hst f hf
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ b : Multiplicative S₀, τ' b • f ∈ (minpoly L f).rootSet K := by
    intro b
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero halg.isIntegral, ?_⟩
    let h_step_hyp_36816 : K →ₐ[L] K := { ((τ' b : K ≃ₐ[S.E] K) : K →+* K) with commutes' := fun y => hL y b }
    have h1 := Polynomial.aeval_algHom_apply h_step_hyp_36816 f (minpoly L f)
    rw [minpoly.aeval, map_zero] at h1
    exact h1
  have hfin : (Set.range fun b : Multiplicative S₀ => τ' b • f).Finite :=
    (Polynomial.rootSet_finite (minpoly L f) K).subset (Set.range_subset_iff.2 witt_subspace_prop_of_mvpoly_poly_lem_138)
  set b₀ : S.artinGaloisDef_1462 P := AddSubgroup.inclusion h_eq_hyp_2056 ⟨s, hs⟩
  have h_mem_hyp_4058 : τ = (T (.ofAdd b₀) : K →ₐ[S.E] K) := artin_galois_eq_lem_8978 S h_step_hyp_44974 h.2.1 hξ (by rw [hτ, hT b₀]; rfl)
  have h0 := log_height_le_lem_26.prime_eq_lem_4 τ' hfin (.ofAdd ⟨s, hs⟩)
  rw [h_mem_hyp_4058]
  exact h0

end Corollaries.LogCotangent.ArtinGaloisNs1372
