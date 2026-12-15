import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

section h_step_hyp_14938

variable {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀]
  [Algebra F ArtinGaloisStruct462] [Algebra K₀ K] [Algebra ArtinGaloisStruct462 K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F ArtinGaloisStruct462 K]

lemma galois_eq_lem_16 [NumberField F] : IsGalois F ArtinGaloisStruct462 := by
  have : Algebra.IsAlgebraic F ArtinGaloisStruct462 := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F ArtinGaloisStruct462 := ⟨inferInstance, this⟩
  exact {}

def schemesCurvesDef_84 [Algebra.IsPushout F K₀ ArtinGaloisStruct462 K] (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) : K ≃ₐ[F] K :=
  ((Algebra.IsPushout.equiv F K₀ ArtinGaloisStruct462 K).symm.restrictScalars F).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := K₀)) γ).trans
      ((Algebra.IsPushout.equiv F K₀ ArtinGaloisStruct462 K).restrictScalars F))

lemma schemes_curves_prop_lem_484 [Algebra.IsPushout F K₀ ArtinGaloisStruct462 K] (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462)
    (t : K₀ ⊗[F] ArtinGaloisStruct462) :
    schemesCurvesDef_84 (K₀ := K₀) γ (Algebra.IsPushout.equiv F K₀ ArtinGaloisStruct462 K t) =
      Algebra.IsPushout.equiv F K₀ ArtinGaloisStruct462 K
        (Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := K₀)) γ t) := by
  simp [schemesCurvesDef_84]

lemma schemes_curves_prop_lem_748 [Algebra.IsPushout F K₀ ArtinGaloisStruct462 K] (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) (a : K₀)
    (c : ArtinGaloisStruct462) :
    schemesCurvesDef_84 (K₀ := K₀) γ (algebraMap K₀ K a * algebraMap ArtinGaloisStruct462 K c) =
      algebraMap K₀ K a * algebraMap ArtinGaloisStruct462 K (γ c) := by
  rw [← Algebra.IsPushout.equiv_tmul F K₀ ArtinGaloisStruct462 K a c, schemes_curves_prop_lem_484,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    Algebra.IsPushout.equiv_tmul]
  rfl

lemma schemes_curves_prop_lem_226 [Algebra.IsPushout F K₀ ArtinGaloisStruct462 K] (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) (c : ArtinGaloisStruct462) :
    schemesCurvesDef_84 (K₀ := K₀) γ (algebraMap ArtinGaloisStruct462 K c) = algebraMap ArtinGaloisStruct462 K (γ c) := by
  have h := schemes_curves_prop_lem_748 (K₀ := K₀) (K := K) γ 1 c
  simpa only [map_one, one_mul] using h

lemma schemes_curves_prop_lem_274 [Algebra.IsPushout F K₀ ArtinGaloisStruct462 K] (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) (a : K₀) :
    schemesCurvesDef_84 (K₀ := K₀) γ (algebraMap K₀ K a) = algebraMap K₀ K a := by
  have h := schemes_curves_prop_lem_748 (K₀ := K₀) (K := K) γ a 1
  simpa only [map_one, mul_one] using h

lemma schemes_curves_eq_lem_1952 [Algebra.IsPushout F K₀ ArtinGaloisStruct462 K] (f g : K →ₐ[F] K)
    (h₁ : ∀ c, f (algebraMap ArtinGaloisStruct462 K c) = g (algebraMap ArtinGaloisStruct462 K c))
    (h₂ : ∀ a, f (algebraMap K₀ K a) = g (algebraMap K₀ K a)) (x : K) : f x = g x := by
  have : f = g := Algebra.IsPushout.algHom_ext (R := F) (S := K₀) (R' := ArtinGaloisStruct462)
    (S' := K) (h₁ := AlgHom.ext h₁) (h₂ := AlgHom.ext h₂)
  rw [this]

def schemesCurvesDef_120 [Algebra.IsPushout F K₀ ArtinGaloisStruct462 K] : (ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) →* (K ≃+* K) where
  toFun γ := (schemesCurvesDef_84 (K₀ := K₀) γ).toRingEquiv
  map_one' := by
    ext x
    change schemesCurvesDef_84 (K₀ := K₀) 1 x = x
    exact schemes_curves_eq_lem_1952 (K₀ := K₀) (schemesCurvesDef_84 (K₀ := K₀) 1).toAlgHom (AlgHom.id F K)
      (fun c => by rw [AlgEquiv.toAlgHom_apply, schemes_curves_prop_lem_226]; rfl)
      (fun a => by rw [AlgEquiv.toAlgHom_apply, schemes_curves_prop_lem_274]; rfl) x
  map_mul' γ δ := by
    ext x
    change schemesCurvesDef_84 (K₀ := K₀) (γ * δ) x =
      schemesCurvesDef_84 (K₀ := K₀) γ (schemesCurvesDef_84 (K₀ := K₀) δ x)
    exact schemes_curves_eq_lem_1952 (K₀ := K₀) (schemesCurvesDef_84 (K₀ := K₀) (γ * δ)).toAlgHom
      ((schemesCurvesDef_84 (K₀ := K₀) γ).toAlgHom.comp (schemesCurvesDef_84 (K₀ := K₀) δ).toAlgHom)
      (fun c => by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
          AlgEquiv.toAlgHom_apply, schemes_curves_prop_lem_226, schemes_curves_prop_lem_226, schemes_curves_prop_lem_226]
        rfl)
      (fun a => by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
          AlgEquiv.toAlgHom_apply, schemes_curves_prop_lem_274, schemes_curves_prop_lem_274, schemes_curves_prop_lem_274]) x

end h_step_hyp_14938

theorem galois_eq_lem_8 : IsSchemesCurvesEqPred350 := by
  intro scheme_eq_lem_210 F K₀ _ _ _ _ h_mem_hyp_2840 K _ _ _ _ _ _ _ _ X d hadj hx hD
  have h_eq_hyp_8870 : IsGalois F ArtinGaloisStruct462 := galois_eq_lem_16
  have halg : Algebra.IsAlgebraic F ArtinGaloisStruct462 := inferInstance
  have hpo : Algebra.IsPushout F K₀ ArtinGaloisStruct462 K := (scheme_eq_lem_210.val_fld_90 F K₀ ArtinGaloisStruct462 K h_mem_hyp_2840 halg hadj).1
  have hbc : IsBaseChange ArtinGaloisStruct462 (IsScalarTower.toAlgHom F K₀ K).toLinearMap := hpo.symm.out
  refine ⟨⟨schemesCurvesDef_120 (K₀ := K₀), fun γ c => schemes_curves_prop_lem_226 γ c,
    fun γ a => schemes_curves_prop_lem_274 γ a⟩, ?_, ?_⟩
  · intro φ hφ
    let b := Module.Basis.ofVectorSpace F K₀
    let B := hbc.basis b
    have hB : ∀ i, B i = algebraMap K₀ K (b i) := fun i => by
      simp [B, IsBaseChange.basis_apply]
    have hfix : ∀ (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) i, γ (B.repr φ i) = B.repr φ i := by
      intro γ i
      have h1 : schemesCurvesDef_84 (K₀ := K₀) γ φ = φ :=
        hφ (schemesCurvesDef_120 (K₀ := K₀) γ) (fun a => schemes_curves_prop_lem_274 γ a)
      set c := B.repr φ with hc
      have hsum : φ = Finsupp.linearCombination ArtinGaloisStruct462 B c := (B.linearCombination_repr φ).symm
      have h2 : schemesCurvesDef_84 (K₀ := K₀) γ φ =
          Finsupp.linearCombination ArtinGaloisStruct462 B (c.mapRange γ (map_zero γ)) := by
        conv_lhs => rw [hsum]
        rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
          Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB, Algebra.smul_def, Algebra.smul_def, mul_comm, mul_comm (algebraMap ArtinGaloisStruct462 K _)]
        exact schemes_curves_prop_lem_748 γ (b j) (c j)
      have h3 := congrArg (fun y => B.repr y i) (h2.symm.trans h1)
      simpa [Module.Basis.repr_linearCombination] using h3
    have hmem : φ ∈ (IsScalarTower.toAlgHom F K₀ K).range := by
      rw [← B.linearCombination_repr φ, Finsupp.linearCombination_apply]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      obtain ⟨f, hf⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed (B.repr φ i)).2 (fun γ => hfix γ i)
      have matrix_linear_eq_lem_7622 : B i ∈ (IsScalarTower.toAlgHom F K₀ K).range := by
        rw [hB]; exact AlgHom.mem_range_self (IsScalarTower.toAlgHom F K₀ K) (b i)
      beta_reduce
      rw [← hf, algebraMap_smul]
      exact Subalgebra.smul_mem _ matrix_linear_eq_lem_7622 f
    obtain ⟨y, hy⟩ := hmem
    exact ⟨y, by simpa using hy⟩
  · intro N e he
    have hs : LinearIndepOn F id (Set.range e) := he.linearIndepOn_id
    let b := Module.Basis.extend hs
    let B := hbc.basis b
    let g : Fin N → hs.extend (Set.subset_univ _) :=
      fun i => ⟨e i, hs.subset_extend _ ⟨i, rfl⟩⟩
    have hg : Function.Injective g := fun i j h => he.injective (congrArg Subtype.val h)
    have := B.linearIndependent.comp g hg
    convert this using 1
    funext i
    simp [B, g, IsBaseChange.basis_apply, b, Module.Basis.coe_extend]

end Arithmetic2.Parshin.Scheme
