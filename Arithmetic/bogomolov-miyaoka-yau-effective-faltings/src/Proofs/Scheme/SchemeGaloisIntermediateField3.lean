import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

section h_step_13179

variable {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀]
  [Algebra F aux_sym_7787] [Algebra K₀ K] [Algebra aux_sym_7787 K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F aux_sym_7787 K]

lemma galois_of_number_field_lem [NumberField F] : IsGalois F aux_sym_7787 := by
  have : Algebra.IsAlgebraic F aux_sym_7787 := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F aux_sym_7787 := ⟨inferInstance, this⟩
  exact {}

def algHomDef_29 [Algebra.IsPushout F K₀ aux_sym_7787 K] (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) : K ≃ₐ[F] K :=
  ((Algebra.IsPushout.equiv F K₀ aux_sym_7787 K).symm.restrictScalars F).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := K₀)) γ).trans
      ((Algebra.IsPushout.equiv F K₀ aux_sym_7787 K).restrictScalars F))

lemma alg_hom_lem_69 [Algebra.IsPushout F K₀ aux_sym_7787 K] (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787)
    (t : K₀ ⊗[F] aux_sym_7787) :
    algHomDef_29 (K₀ := K₀) γ (Algebra.IsPushout.equiv F K₀ aux_sym_7787 K t) =
      Algebra.IsPushout.equiv F K₀ aux_sym_7787 K
        (Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := K₀)) γ t) := by
  simp [algHomDef_29]

lemma alg_hom_lem_103 [Algebra.IsPushout F K₀ aux_sym_7787 K] (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) (a : K₀)
    (c : aux_sym_7787) :
    algHomDef_29 (K₀ := K₀) γ (algebraMap K₀ K a * algebraMap aux_sym_7787 K c) =
      algebraMap K₀ K a * algebraMap aux_sym_7787 K (γ c) := by
  rw [← Algebra.IsPushout.equiv_tmul F K₀ aux_sym_7787 K a c, alg_hom_lem_69,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    Algebra.IsPushout.equiv_tmul]
  rfl

lemma alg_hom_eq_lem_55 [Algebra.IsPushout F K₀ aux_sym_7787 K] (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) (c : aux_sym_7787) :
    algHomDef_29 (K₀ := K₀) γ (algebraMap aux_sym_7787 K c) = algebraMap aux_sym_7787 K (γ c) := by
  have h := alg_hom_lem_103 (K₀ := K₀) (K := K) γ 1 c
  simpa only [map_one, one_mul] using h

lemma alg_hom_eq_lem_69 [Algebra.IsPushout F K₀ aux_sym_7787 K] (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) (a : K₀) :
    algHomDef_29 (K₀ := K₀) γ (algebraMap K₀ K a) = algebraMap K₀ K a := by
  have h := alg_hom_lem_103 (K₀ := K₀) (K := K) γ a 1
  simpa only [map_one, mul_one] using h

lemma eq_of_alg_hom_lem_152 [Algebra.IsPushout F K₀ aux_sym_7787 K] (f g : K →ₐ[F] K)
    (h₁ : ∀ c, f (algebraMap aux_sym_7787 K c) = g (algebraMap aux_sym_7787 K c))
    (h₂ : ∀ a, f (algebraMap K₀ K a) = g (algebraMap K₀ K a)) (x : K) : f x = g x := by
  have : f = g := Algebra.IsPushout.algHom_ext (R := F) (S := K₀) (R' := aux_sym_7787)
    (S' := K) (h₁ := AlgHom.ext h₁) (h₂ := AlgHom.ext h₂)
  rw [this]

def ringHomAlgHomDef_11 [Algebra.IsPushout F K₀ aux_sym_7787 K] : (aux_sym_7787 ≃ₐ[F] aux_sym_7787) →* (K ≃+* K) where
  toFun γ := (algHomDef_29 (K₀ := K₀) γ).toRingEquiv
  map_one' := by
    ext x
    change algHomDef_29 (K₀ := K₀) 1 x = x
    exact eq_of_alg_hom_lem_152 (K₀ := K₀) (algHomDef_29 (K₀ := K₀) 1).toAlgHom (AlgHom.id F K)
      (fun c => by rw [AlgEquiv.toAlgHom_apply, alg_hom_eq_lem_55]; rfl)
      (fun a => by rw [AlgEquiv.toAlgHom_apply, alg_hom_eq_lem_69]; rfl) x
  map_mul' γ δ := by
    ext x
    change algHomDef_29 (K₀ := K₀) (γ * δ) x =
      algHomDef_29 (K₀ := K₀) γ (algHomDef_29 (K₀ := K₀) δ x)
    exact eq_of_alg_hom_lem_152 (K₀ := K₀) (algHomDef_29 (K₀ := K₀) (γ * δ)).toAlgHom
      ((algHomDef_29 (K₀ := K₀) γ).toAlgHom.comp (algHomDef_29 (K₀ := K₀) δ).toAlgHom)
      (fun c => by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
          AlgEquiv.toAlgHom_apply, alg_hom_eq_lem_55, alg_hom_eq_lem_55, alg_hom_eq_lem_55]
        rfl)
      (fun a => by
        rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
          AlgEquiv.toAlgHom_apply, alg_hom_eq_lem_69, alg_hom_eq_lem_69, alg_hom_eq_lem_69]) x

end h_step_13179

theorem aux_lem_24122 : auxDef_12654 := by
  intro aux_sym_6791 F K₀ _ _ _ _ h_step_36822 K _ _ _ _ _ _ _ _ X d hadj hx hD
  have h_step_50758 : IsGalois F aux_sym_7787 := galois_of_number_field_lem
  have halg : Algebra.IsAlgebraic F aux_sym_7787 := inferInstance
  have hpo : Algebra.IsPushout F K₀ aux_sym_7787 K := (aux_sym_6791.fld_39 F K₀ aux_sym_7787 K h_step_36822 halg hadj).1
  have hbc : IsBaseChange aux_sym_7787 (IsScalarTower.toAlgHom F K₀ K).toLinearMap := hpo.symm.out
  refine ⟨⟨ringHomAlgHomDef_11 (K₀ := K₀), fun γ c => alg_hom_eq_lem_55 γ c,
    fun γ a => alg_hom_eq_lem_69 γ a⟩, ?_, ?_⟩
  · intro φ hφ
    let b := Module.Basis.ofVectorSpace F K₀
    let B := hbc.basis b
    have hB : ∀ i, B i = algebraMap K₀ K (b i) := fun i => by
      simp [B, IsBaseChange.basis_apply]
    have hfix : ∀ (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) i, γ (B.repr φ i) = B.repr φ i := by
      intro γ i
      have h1 : algHomDef_29 (K₀ := K₀) γ φ = φ :=
        hφ (ringHomAlgHomDef_11 (K₀ := K₀) γ) (fun a => alg_hom_eq_lem_69 γ a)
      set c := B.repr φ with hc
      have hsum : φ = Finsupp.linearCombination aux_sym_7787 B c := (B.linearCombination_repr φ).symm
      have h2 : algHomDef_29 (K₀ := K₀) γ φ =
          Finsupp.linearCombination aux_sym_7787 B (c.mapRange γ (map_zero γ)) := by
        conv_lhs => rw [hsum]
        rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
          Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB, Algebra.smul_def, Algebra.smul_def, mul_comm, mul_comm (algebraMap aux_sym_7787 K _)]
        exact alg_hom_lem_103 γ (b j) (c j)
      have h3 := congrArg (fun y => B.repr y i) (h2.symm.trans h1)
      simpa [Module.Basis.repr_linearCombination] using h3
    have hmem : φ ∈ (IsScalarTower.toAlgHom F K₀ K).range := by
      rw [← B.linearCombination_repr φ, Finsupp.linearCombination_apply]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      obtain ⟨f, hf⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed (B.repr φ i)).2 (fun γ => hfix γ i)
      have aux_sym_6026 : B i ∈ (IsScalarTower.toAlgHom F K₀ K).range := by
        rw [hB]; exact AlgHom.mem_range_self (IsScalarTower.toAlgHom F K₀ K) (b i)
      beta_reduce
      rw [← hf, algebraMap_smul]
      exact Subalgebra.smul_mem _ aux_sym_6026 f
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

end aux_sym_5167.AuxNs6225.Scheme
