module
public import Proofs.General.AuxLemmas259

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs126

section Group
variable {E H : Type} [Field E] [Algebra aux_sym_7787 E] [AddCommGroup H] (Θ : AuxNs3784 E H)

theorem aux_eq_lem_10778 (x : E) : Θ.t 0 x = x := by
  have h := Θ.aux_sym_5575 0 0 x
  rw [add_zero] at h
  exact ((Θ.t 0).injective h).symm

theorem alg_hom_eq_lem_280 : ∃ c : aux_sym_7787, algebraMap aux_sym_7787 E c = Θ.r 0 :=
  Θ.const 0 (zero_mem _)

theorem aux_le_lem_1177 {G₀ G₁ G₀' aux_sym_3778 : AddSubgroup H} (h₀ : Θ.auxDef_5329 G₀ G₀') (h₁ : Θ.auxDef_5329 G₁ aux_sym_3778)
    (hle : G₀ ≤ G₁) : aux_sym_3778 ≤ G₀' := fun m hm =>
  (h₀.2 m).2 fun l hl => (h₁.2 m).1 hm l (hle hl)

end Group

section Restrict
variable {Φ A : Type} [Field Φ] [Algebra aux_sym_7787 Φ] [Field A] [Algebra aux_sym_7787 A]

def intermediateFieldAlgHomDef_2 (F : IntermediateField aux_sym_7787 Φ) (f : A →ₐ[aux_sym_7787] Φ) (h : ∀ x, f x ∈ F) : A →ₐ[aux_sym_7787] F where
  toFun x := ⟨f x, h x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
  commutes' c := Subtype.ext (by simp)

end Restrict

theorem lin_indep_sum_iff_of_ring_hom_lem {K A : Type} [Field K] [Field A] (f : K →+* A) {n : ℕ}
    (x : Fin n → A) :
    (letI := f.toAlgebra; LinearIndependent K x) ↔ ∀ g : Fin n → K, ∑ i, f (g i) * x i = 0 → ∀ i, g i = 0 := by
  letI := f.toAlgebra
  rw [Fintype.linearIndependent_iff]
  simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]

theorem of_intermediate_field_alg_hom_lem_20 {E Φ F₁ F₂ : Type} [Field E] [Algebra aux_sym_7787 E] [Field Φ] [Algebra aux_sym_7787 Φ] [Field F₁]
    [Algebra aux_sym_7787 F₁] [Field F₂] [Algebra aux_sym_7787 F₂] (i₁ i₂ : E →ₐ[aux_sym_7787] Φ) (j₁ : F₁ →ₐ[aux_sym_7787] E)
    (j₂ : F₂ →ₐ[aux_sym_7787] E) (aux_sym_8200 : ringHomAlgHomDef_68 i₁ i₂) (F : IntermediateField aux_sym_7787 Φ)
    (hF : F = IntermediateField.adjoin aux_sym_7787 (Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂)))
    (h₁ : ∀ x, i₁.comp j₁ x ∈ F) (h₂ : ∀ x, i₂.comp j₂ x ∈ F) :
    ringHomAlgHomDef_68 (intermediateFieldAlgHomDef_2 F (i₁.comp j₁) h₁) (intermediateFieldAlgHomDef_2 F (i₂.comp j₂) h₂) := by
  subst hF
  obtain ⟨-, hind, -⟩ := aux_sym_8200
  refine ⟨RingHom.ext fun c => by
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.coe_toRingHom, AlgHom.commutes,
      AlgHom.commutes], ?_, ?_⟩
  · intro n x hx
    have hx₁ := (lin_indep_sum_iff_of_ring_hom_lem _ x).1 hx
    have hE : ∀ g : Fin n → aux_sym_7787, ∑ i, algebraMap aux_sym_7787 E (g i) * j₁ (x i) = 0 → ∀ i, g i = 0 := by
      intro g hg
      refine hx₁ g (j₁.toRingHom.injective ?_)
      simpa [map_sum] using hg
    have h := (lin_indep_sum_iff_of_ring_hom_lem _ _).1
      (hind n (j₁ ∘ x) ((lin_indep_sum_iff_of_ring_hom_lem _ _).2 hE))
    refine (lin_indep_sum_iff_of_ring_hom_lem _ _).2 fun g hg i => ?_
    have hg' := congrArg Subtype.val hg
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_zero] at hg'
    have := h (j₂ ∘ g) hg'
    simpa using this i
  · rw [eq_top_iff]
    rintro ⟨z, hz⟩ -
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Subfield.subset_closure (Or.inr ⟨w, rfl⟩)
      · exact Subfield.subset_closure (Or.inl ⟨w, rfl⟩)
    | algebraMap c =>
      exact Subfield.subset_closure (Or.inr ⟨algebraMap aux_sym_7787 F₁ c, Subtype.ext ((i₁.comp j₁).commutes c)⟩)
    | add x y hx hy ihx ihy => exact Subfield.add_mem _ ihx ihy
    | inv x hx ih => exact Subfield.inv_mem _ ih
    | mul x y hx hy ihx ihy => exact Subfield.mul_mem _ ihx ihy

end AuxNs126

open AuxNs126 in
public theorem aux_lem_1236 : auxDef_10008 := by
  intro h_step_31127 h_step_50015 h_step_32314 E H _ _ _ _ Θ h_step_25479 F₁ F₂ _ _ _ _ j₁ j₂ G₀ G₁ G₀' aux_sym_3778 a b ζ σ₁ σ₂ hp₀ hp₁ hle ha hb hab
    hj₁ hj₂ h_step_13932 h_step_49230
  obtain ⟨Φ, _, _, i₁, i₂, μ, h_step_25479⟩ := h_step_25479
  have aux_sym_8200 : ringHomAlgHomDef_68 i₁ i₂ := h_step_25479.1
  have hle' : aux_sym_3778 ≤ G₀' := aux_le_lem_1177 Θ hp₀ hp₁ hle
  obtain ⟨β₀, hβ₀, h_step_21552⟩ := h_step_32314 E H Θ Φ i₁ i₂ μ G₀ G₀' h_step_25479 hp₀
  obtain ⟨β₁, hβ₁, h_step_30353⟩ := h_step_32314 E H Θ Φ i₁ i₂ μ G₁ aux_sym_3778 h_step_25479 hp₁
  have h_step_33373 : ∀ m, μ (Θ.r m) ≠ 0 := fun m => by simpa using Θ.aux_sym_3787 m
  have h_step_22355 : ∀ m, i₂ (Θ.r m) ≠ 0 := fun m => by simpa using Θ.aux_sym_3787 m
  set y : Φ := β₁ / β₀ with hy
  have hy0 : y ≠ 0 := div_ne_zero hβ₁ hβ₀
  have hfix : ∀ (τ : Φ ≃ₐ[aux_sym_7787] Φ), ∀ a ∈ G₀, ∀ b ∈ aux_sym_3778, (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) →
      (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) → τ y = y := by
    intro τ a' ha' b' hb' h₁ h₂
    have e₀ := h_step_21552 τ a' ha' b' (hle' hb') h₁ h₂
    have e₁ := h_step_30353 τ a' (hle ha') b' hb' h₁ h₂
    have h_step_16188 : τ β₀ ≠ 0 := by simpa using hβ₀
    rw [hy, map_div₀, div_eq_div_iff h_step_16188 hβ₀]
    apply mul_right_cancel₀ (h_step_33373 b')
    linear_combination β₀ * e₁ - β₁ * e₀
  have hyS := h_step_50015 E H Θ Φ i₁ i₂ G₀ aux_sym_3778 y aux_sym_8200 hfix
  set F : IntermediateField aux_sym_7787 Φ :=
    IntermediateField.adjoin aux_sym_7787 (Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂)) with hF
  have hS : i₁ '' {x | ∀ a ∈ G₀, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ aux_sym_3778, Θ.t b x = x} =
      Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂) := by
    have e₁ : {x | ∀ a ∈ G₀, Θ.t a x = x} = Set.range j₁ := Set.ext fun x => (hj₁ x).symm
    have e₂ : {x | ∀ b ∈ aux_sym_3778, Θ.t b x = x} = Set.range j₂ := Set.ext fun x => (hj₂ x).symm
    rw [e₁, e₂, AlgHom.coe_comp, AlgHom.coe_comp, Set.range_comp, Set.range_comp]
  rw [hS] at hyS
  have h₁ : ∀ x, i₁.comp j₁ x ∈ F := fun x =>
    IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
  have h₂ : ∀ x, i₂.comp j₂ x ∈ F := fun x =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨x, rfl⟩)
  set k₁ := intermediateFieldAlgHomDef_2 F (i₁.comp j₁) h₁
  set k₂ := intermediateFieldAlgHomDef_2 F (i₂.comp j₂) h₂
  have h_step_1598 : ringHomAlgHomDef_68 k₁ k₂ := of_intermediate_field_alg_hom_lem_20 i₁ i₂ j₁ j₂ aux_sym_8200 F hF h₁ h₂
  obtain ⟨σ', ⟨hσ'₁, h_step_16430⟩, -⟩ := h_step_31127 E E Φ i₁ i₂ aux_sym_8200 (Θ.t a) (AlgEquiv.refl)
  obtain ⟨τ', ⟨h_step_32400, h_step_32658⟩, -⟩ := h_step_31127 E E Φ i₁ i₂ aux_sym_8200 (AlgEquiv.refl) (Θ.t b)
  obtain ⟨ρ, -, hρ⟩ := h_step_31127 E E Φ i₁ i₂ aux_sym_8200 (Θ.t a) (Θ.t b)
  have hcomm : ∀ z, σ' (τ' z) = τ' (σ' z) := by
    have e₁ := hρ (τ'.trans σ') ⟨fun x => by simp [h_step_32400, hσ'₁], fun x => by simp [h_step_32658, h_step_16430]⟩
    have e₂ := hρ (σ'.trans τ') ⟨fun x => by simp [h_step_32400, hσ'₁], fun x => by simp [h_step_32658, h_step_16430]⟩
    intro z
    have := congrArg (fun e : Φ ≃ₐ[aux_sym_7787] Φ => e z) (e₁.trans e₂.symm)
    simpa using this
  obtain ⟨σ, ⟨h_step_27343, h_step_12250⟩, -⟩ := h_step_31127 F₁ F₂ F k₁ k₂ h_step_1598 σ₁ AlgEquiv.refl
  obtain ⟨τ, ⟨h_step_35889, h_step_25644⟩, -⟩ := h_step_31127 F₁ F₂ F k₁ k₂ h_step_1598 AlgEquiv.refl σ₂
  have hk₁ : ∀ w, ((k₁ w : F) : Φ) = i₁ (j₁ w) := fun w => rfl
  have hk₂ : ∀ w, ((k₂ w : F) : Φ) = i₂ (j₂ w) := fun w => rfl
  have hσσ' : ∀ z : F, (σ z : Φ) = σ' z := by
    have e := IntermediateField.algHom_ext_of_eq_adjoin aux_sym_7787 hF (φ₁ := F.val.comp σ.toAlgHom)
      (φ₂ := σ'.toAlgHom.comp F.val) (by
        rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · change ((σ (k₁ w) : F) : Φ) = σ' (i₁ (j₁ w))
          rw [h_step_27343, hk₁, h_step_13932, hσ'₁]
        · change ((σ (k₂ w) : F) : Φ) = σ' (i₂ (j₂ w))
          rw [h_step_12250, hk₂, h_step_16430]
          simp only [AlgEquiv.coe_refl, id_eq])
    exact fun z => congrArg (fun f => f z) e
  have hττ' : ∀ z : F, (τ z : Φ) = τ' z := by
    have e := IntermediateField.algHom_ext_of_eq_adjoin aux_sym_7787 hF (φ₁ := F.val.comp τ.toAlgHom)
      (φ₂ := τ'.toAlgHom.comp F.val) (by
        rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · change ((τ (k₁ w) : F) : Φ) = τ' (i₁ (j₁ w))
          rw [h_step_35889, hk₁, h_step_32400]
          simp only [AlgEquiv.coe_refl, id_eq]
        · change ((τ (k₂ w) : F) : Φ) = τ' (i₂ (j₂ w))
          rw [h_step_25644, hk₂, h_step_49230, h_step_32658])
    exact fun z => congrArg (fun f => f z) e
  obtain ⟨c, hc⟩ := alg_hom_eq_lem_280 Θ
  have hr₀ : μ (Θ.r 0) = i₂ (Θ.r 0) := by rw [← hc, AlgHom.commutes, AlgHom.commutes]
  have h_step_32950 : σ' β₁ = β₁ := by
    have e := h_step_30353 σ' a ha 0 (zero_mem _) hσ'₁ (fun x => by rw [h_step_16430, AlgEquiv.coe_refl, id_eq, aux_eq_lem_10778])
    rw [hr₀] at e
    exact mul_right_cancel₀ (h_step_22355 0) e
  have h_step_16188 : τ' β₀ * μ (Θ.r b) = β₀ * i₂ (Θ.r b) :=
    h_step_21552 τ' 0 (zero_mem _) b hb (fun x => by rw [h_step_32400, AlgEquiv.coe_refl, id_eq, aux_eq_lem_10778]) h_step_32658
  have hζ : ζ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hab
    exact Θ.aux_sym_3787 b ((Θ.t a).injective (hab.trans (map_zero _).symm))
  have hζ' : algebraMap aux_sym_7787 Φ ζ ≠ 0 := (map_ne_zero _).mpr hζ
  have h_step_42434 : σ' (μ (Θ.r b)) = algebraMap aux_sym_7787 Φ ζ * μ (Θ.r b) := by
    rw [h_step_25479.2 σ' a 0 hσ'₁ (fun x => by rw [h_step_16430, AlgEquiv.coe_refl, id_eq, aux_eq_lem_10778]), add_zero, hab,
      map_smul, Algebra.smul_def]
  have hσi : σ' (i₂ (Θ.r b)) = i₂ (Θ.r b) := by rw [h_step_16430, AlgEquiv.coe_refl, id_eq]
  have hQ : σ' (τ' β₀) * (algebraMap aux_sym_7787 Φ ζ * μ (Θ.r b)) = σ' β₀ * i₂ (Θ.r b) := by
    rw [← h_step_42434, ← hσi, ← map_mul, ← map_mul, h_step_16188]
  have hT : τ' β₀ = β₀ * i₂ (Θ.r b) / μ (Θ.r b) := eq_div_of_mul_eq (h_step_33373 b) h_step_16188
  have hQ' : σ' (τ' β₀) = σ' β₀ * i₂ (Θ.r b) / (algebraMap aux_sym_7787 Φ ζ * μ (Θ.r b)) :=
    eq_div_of_mul_eq (mul_ne_zero hζ' (h_step_33373 b)) hQ
  have hP : σ' β₀ ≠ 0 := (map_ne_zero _).mpr hβ₀
  have hX : τ' β₁ ≠ 0 := (map_ne_zero _).mpr hβ₁
  have key : σ' (τ' y) * y = algebraMap aux_sym_7787 Φ ζ * (σ' y * τ' y) := by
    rw [hy, map_div₀, map_div₀, map_div₀, hcomm β₁, h_step_32950, hQ', hT]
    have := h_step_22355 b
    have := h_step_33373 b
    field_simp
  refine ⟨F, inferInstance, inferInstance, k₁, k₂, σ, τ, ⟨y, hyS⟩, h_step_1598, h_step_27343,
    fun x => by rw [h_step_12250, AlgEquiv.coe_refl, id_eq], fun x => by rw [h_step_35889, AlgEquiv.coe_refl, id_eq], h_step_25644, ?_, ?_⟩
  · intro h
    exact hy0 (congrArg Subtype.val h)
  · apply Subtype.ext
    have hA : ((algebraMap aux_sym_7787 F ζ : F) : Φ) = algebraMap aux_sym_7787 Φ ζ := rfl
    have hM : ∀ u v : F, ((u * v : F) : Φ) = (u : Φ) * v := fun _ _ => rfl
    rw [hM, hM, hM, hA, hσσ', hσσ', hττ']
    exact key

end aux_sym_5167.aux_sym_6953.Dual
