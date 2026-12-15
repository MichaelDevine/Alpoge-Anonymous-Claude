module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace ArtinGaloisGroupNs

section Group
variable {E H : Type} [Field E] [Algebra ArtinGaloisStruct462 E] [AddCommGroup H] (Θ : CoreArithmeticNs2220 E H)

theorem artin_galois_eq_lem_6776 (x : E) : Θ.t 0 x = x := by
  have h := Θ.combinatorics_graph_eq_lem_3012 0 0 x
  rw [add_zero] at h
  exact ((Θ.t 0).injective h).symm

theorem artin_galois_le_lem_2644 : ∃ c : ArtinGaloisStruct462, algebraMap ArtinGaloisStruct462 E c = Θ.r 0 :=
  Θ.const 0 (zero_mem _)

theorem artin_galois_le_lem_396 {G₀ G₁ G₀' val_fld_2232 : AddSubgroup H} (h₀ : Θ.IsArtinGaloisIffPred54 G₀ G₀') (h₁ : Θ.IsArtinGaloisIffPred54 G₁ val_fld_2232)
    (hle : G₀ ≤ G₁) : val_fld_2232 ≤ G₀' := fun m hm =>
  (h₀.2 m).2 fun l hl => (h₁.2 m).1 hm l (hle hl)

end Group

section Restrict
variable {Φ A : Type} [Field Φ] [Algebra ArtinGaloisStruct462 Φ] [Field A] [Algebra ArtinGaloisStruct462 A]

def artinGaloisDef_36 (F : IntermediateField ArtinGaloisStruct462 Φ) (f : A →ₐ[ArtinGaloisStruct462] Φ) (h : ∀ x, f x ∈ F) : A →ₐ[ArtinGaloisStruct462] F where
  toFun x := ⟨f x, h x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
  commutes' c := Subtype.ext (by simp)

end Restrict

theorem artin_galois_prop_lem_592 {K A : Type} [Field K] [Field A] (f : K →+* A) {n : ℕ}
    (x : Fin n → A) :
    (letI := f.toAlgebra; LinearIndependent K x) ↔ ∀ g : Fin n → K, ∑ i, f (g i) * x i = 0 → ∀ i, g i = 0 := by
  letI := f.toAlgebra
  rw [Fintype.linearIndependent_iff]
  simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]

theorem artin_galois_prop_lem_3046 {E Φ F₁ F₂ : Type} [Field E] [Algebra ArtinGaloisStruct462 E] [Field Φ] [Algebra ArtinGaloisStruct462 Φ] [Field F₁]
    [Algebra ArtinGaloisStruct462 F₁] [Field F₂] [Algebra ArtinGaloisStruct462 F₂] (i₁ i₂ : E →ₐ[ArtinGaloisStruct462] Φ) (j₁ : F₁ →ₐ[ArtinGaloisStruct462] E)
    (j₂ : F₂ →ₐ[ArtinGaloisStruct462] E) (mvpoly_poly_tot_deg_le_lem_206 : IsArtinGaloisPropPred150 i₁ i₂) (F : IntermediateField ArtinGaloisStruct462 Φ)
    (hF : F = IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂)))
    (h₁ : ∀ x, i₁.comp j₁ x ∈ F) (h₂ : ∀ x, i₂.comp j₂ x ∈ F) :
    IsArtinGaloisPropPred150 (artinGaloisDef_36 F (i₁.comp j₁) h₁) (artinGaloisDef_36 F (i₂.comp j₂) h₂) := by
  subst hF
  obtain ⟨-, hind, -⟩ := mvpoly_poly_tot_deg_le_lem_206
  refine ⟨RingHom.ext fun c => by
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.coe_toRingHom, AlgHom.commutes,
      AlgHom.commutes], ?_, ?_⟩
  · intro n x hx
    have hx₁ := (artin_galois_prop_lem_592 _ x).1 hx
    have hE : ∀ g : Fin n → ArtinGaloisStruct462, ∑ i, algebraMap ArtinGaloisStruct462 E (g i) * j₁ (x i) = 0 → ∀ i, g i = 0 := by
      intro g hg
      refine hx₁ g (j₁.toRingHom.injective ?_)
      simpa [map_sum] using hg
    have h := (artin_galois_prop_lem_592 _ _).1
      (hind n (j₁ ∘ x) ((artin_galois_prop_lem_592 _ _).2 hE))
    refine (artin_galois_prop_lem_592 _ _).2 fun g hg i => ?_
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
      exact Subfield.subset_closure (Or.inr ⟨algebraMap ArtinGaloisStruct462 F₁ c, Subtype.ext ((i₁.comp j₁).commutes c)⟩)
    | add x y hx hy ihx ihy => exact Subfield.add_mem _ ihx ihy
    | inv x hx ih => exact Subfield.inv_mem _ ih
    | mul x y hx hy ihx ihy => exact Subfield.mul_mem _ ihx ihy

end ArtinGaloisGroupNs

open ArtinGaloisGroupNs in
public theorem artin_galois_eq_lem_324 : IsCoreArithmeticEqPred2104 := by
  intro h_eq_hyp_5400 h_step_hyp_56518 h_step_hyp_36616 E H _ _ _ _ Θ h_step_hyp_28838 F₁ F₂ _ _ _ _ j₁ j₂ G₀ G₁ G₀' val_fld_2232 a b ζ σ₁ σ₂ hp₀ hp₁ hle ha hb hab
    hj₁ hj₂ h_step_hyp_15786 h_lt_hyp_2044
  obtain ⟨Φ, _, _, i₁, i₂, μ, h_step_hyp_28838⟩ := h_step_hyp_28838
  have mvpoly_poly_tot_deg_le_lem_206 : IsArtinGaloisPropPred150 i₁ i₂ := h_step_hyp_28838.1
  have hle' : val_fld_2232 ≤ G₀' := artin_galois_le_lem_396 Θ hp₀ hp₁ hle
  obtain ⟨β₀, hβ₀, h_step_hyp_24314⟩ := h_step_hyp_36616 E H Θ Φ i₁ i₂ μ G₀ G₀' h_step_hyp_28838 hp₀
  obtain ⟨β₁, hβ₁, h_step_hyp_34434⟩ := h_step_hyp_36616 E H Θ Φ i₁ i₂ μ G₁ val_fld_2232 h_step_hyp_28838 hp₁
  have h_step_hyp_37794 : ∀ m, μ (Θ.r m) ≠ 0 := fun m => by simpa using Θ.artin_galois_exists_lem_342 m
  have h_step_hyp_25260 : ∀ m, i₂ (Θ.r m) ≠ 0 := fun m => by simpa using Θ.artin_galois_exists_lem_342 m
  set y : Φ := β₁ / β₀ with hy
  have hy0 : y ≠ 0 := div_ne_zero hβ₁ hβ₀
  have hfix : ∀ (τ : Φ ≃ₐ[ArtinGaloisStruct462] Φ), ∀ a ∈ G₀, ∀ b ∈ val_fld_2232, (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) →
      (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) → τ y = y := by
    intro τ a' ha' b' hb' h₁ h₂
    have e₀ := h_step_hyp_24314 τ a' ha' b' (hle' hb') h₁ h₂
    have e₁ := h_step_hyp_34434 τ a' (hle ha') b' hb' h₁ h₂
    have h_ne_zero_hyp_578 : τ β₀ ≠ 0 := by simpa using hβ₀
    rw [hy, map_div₀, div_eq_div_iff h_ne_zero_hyp_578 hβ₀]
    apply mul_right_cancel₀ (h_step_hyp_37794 b')
    linear_combination β₀ * e₁ - β₁ * e₀
  have hyS := h_step_hyp_56518 E H Θ Φ i₁ i₂ G₀ val_fld_2232 y mvpoly_poly_tot_deg_le_lem_206 hfix
  set F : IntermediateField ArtinGaloisStruct462 Φ :=
    IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂)) with hF
  have hS : i₁ '' {x | ∀ a ∈ G₀, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ val_fld_2232, Θ.t b x = x} =
      Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂) := by
    have e₁ : {x | ∀ a ∈ G₀, Θ.t a x = x} = Set.range j₁ := Set.ext fun x => (hj₁ x).symm
    have e₂ : {x | ∀ b ∈ val_fld_2232, Θ.t b x = x} = Set.range j₂ := Set.ext fun x => (hj₂ x).symm
    rw [e₁, e₂, AlgHom.coe_comp, AlgHom.coe_comp, Set.range_comp, Set.range_comp]
  rw [hS] at hyS
  have h₁ : ∀ x, i₁.comp j₁ x ∈ F := fun x =>
    IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
  have h₂ : ∀ x, i₂.comp j₂ x ∈ F := fun x =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨x, rfl⟩)
  set k₁ := artinGaloisDef_36 F (i₁.comp j₁) h₁
  set k₂ := artinGaloisDef_36 F (i₂.comp j₂) h₂
  have h_step_hyp_1836 : IsArtinGaloisPropPred150 k₁ k₂ := artin_galois_prop_lem_3046 i₁ i₂ j₁ j₂ mvpoly_poly_tot_deg_le_lem_206 F hF h₁ h₂
  obtain ⟨σ', ⟨hσ'₁, h_step_hyp_18590⟩, -⟩ := h_eq_hyp_5400 E E Φ i₁ i₂ mvpoly_poly_tot_deg_le_lem_206 (Θ.t a) (AlgEquiv.refl)
  obtain ⟨τ', ⟨h_step_hyp_36704, h_step_hyp_36976⟩, -⟩ := h_eq_hyp_5400 E E Φ i₁ i₂ mvpoly_poly_tot_deg_le_lem_206 (AlgEquiv.refl) (Θ.t b)
  obtain ⟨ρ, -, hρ⟩ := h_eq_hyp_5400 E E Φ i₁ i₂ mvpoly_poly_tot_deg_le_lem_206 (Θ.t a) (Θ.t b)
  have hcomm : ∀ z, σ' (τ' z) = τ' (σ' z) := by
    have e₁ := hρ (τ'.trans σ') ⟨fun x => by simp [h_step_hyp_36704, hσ'₁], fun x => by simp [h_step_hyp_36976, h_step_hyp_18590]⟩
    have e₂ := hρ (σ'.trans τ') ⟨fun x => by simp [h_step_hyp_36704, hσ'₁], fun x => by simp [h_step_hyp_36976, h_step_hyp_18590]⟩
    intro z
    have := congrArg (fun e : Φ ≃ₐ[ArtinGaloisStruct462] Φ => e z) (e₁.trans e₂.symm)
    simpa using this
  obtain ⟨σ, ⟨h_step_hyp_30982, h_step_hyp_13890⟩, -⟩ := h_eq_hyp_5400 F₁ F₂ F k₁ k₂ h_step_hyp_1836 σ₁ AlgEquiv.refl
  obtain ⟨τ, ⟨h_step_hyp_40610, h_step_hyp_29010⟩, -⟩ := h_eq_hyp_5400 F₁ F₂ F k₁ k₂ h_step_hyp_1836 AlgEquiv.refl σ₂
  have hk₁ : ∀ w, ((k₁ w : F) : Φ) = i₁ (j₁ w) := fun w => rfl
  have hk₂ : ∀ w, ((k₂ w : F) : Φ) = i₂ (j₂ w) := fun w => rfl
  have hσσ' : ∀ z : F, (σ z : Φ) = σ' z := by
    have e := IntermediateField.algHom_ext_of_eq_adjoin ArtinGaloisStruct462 hF (φ₁ := F.val.comp σ.toAlgHom)
      (φ₂ := σ'.toAlgHom.comp F.val) (by
        rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · change ((σ (k₁ w) : F) : Φ) = σ' (i₁ (j₁ w))
          rw [h_step_hyp_30982, hk₁, h_step_hyp_15786, hσ'₁]
        · change ((σ (k₂ w) : F) : Φ) = σ' (i₂ (j₂ w))
          rw [h_step_hyp_13890, hk₂, h_step_hyp_18590]
          simp only [AlgEquiv.coe_refl, id_eq])
    exact fun z => congrArg (fun f => f z) e
  have hττ' : ∀ z : F, (τ z : Φ) = τ' z := by
    have e := IntermediateField.algHom_ext_of_eq_adjoin ArtinGaloisStruct462 hF (φ₁ := F.val.comp τ.toAlgHom)
      (φ₂ := τ'.toAlgHom.comp F.val) (by
        rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · change ((τ (k₁ w) : F) : Φ) = τ' (i₁ (j₁ w))
          rw [h_step_hyp_40610, hk₁, h_step_hyp_36704]
          simp only [AlgEquiv.coe_refl, id_eq]
        · change ((τ (k₂ w) : F) : Φ) = τ' (i₂ (j₂ w))
          rw [h_step_hyp_29010, hk₂, h_lt_hyp_2044, h_step_hyp_36976])
    exact fun z => congrArg (fun f => f z) e
  obtain ⟨c, hc⟩ := artin_galois_le_lem_2644 Θ
  have hr₀ : μ (Θ.r 0) = i₂ (Θ.r 0) := by rw [← hc, AlgHom.commutes, AlgHom.commutes]
  have h_step_hyp_37328 : σ' β₁ = β₁ := by
    have e := h_step_hyp_34434 σ' a ha 0 (zero_mem _) hσ'₁ (fun x => by rw [h_step_hyp_18590, AlgEquiv.coe_refl, id_eq, artin_galois_eq_lem_6776])
    rw [hr₀] at e
    exact mul_right_cancel₀ (h_step_hyp_25260 0) e
  have h_ne_zero_hyp_578 : τ' β₀ * μ (Θ.r b) = β₀ * i₂ (Θ.r b) :=
    h_step_hyp_24314 τ' 0 (zero_mem _) b hb (fun x => by rw [h_step_hyp_36704, AlgEquiv.coe_refl, id_eq, artin_galois_eq_lem_6776]) h_step_hyp_36976
  have hζ : ζ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hab
    exact Θ.artin_galois_exists_lem_342 b ((Θ.t a).injective (hab.trans (map_zero _).symm))
  have hζ' : algebraMap ArtinGaloisStruct462 Φ ζ ≠ 0 := (map_ne_zero _).mpr hζ
  have h_step_hyp_47972 : σ' (μ (Θ.r b)) = algebraMap ArtinGaloisStruct462 Φ ζ * μ (Θ.r b) := by
    rw [h_step_hyp_28838.2 σ' a 0 hσ'₁ (fun x => by rw [h_step_hyp_18590, AlgEquiv.coe_refl, id_eq, artin_galois_eq_lem_6776]), add_zero, hab,
      map_smul, Algebra.smul_def]
  have hσi : σ' (i₂ (Θ.r b)) = i₂ (Θ.r b) := by rw [h_step_hyp_18590, AlgEquiv.coe_refl, id_eq]
  have hQ : σ' (τ' β₀) * (algebraMap ArtinGaloisStruct462 Φ ζ * μ (Θ.r b)) = σ' β₀ * i₂ (Θ.r b) := by
    rw [← h_step_hyp_47972, ← hσi, ← map_mul, ← map_mul, h_ne_zero_hyp_578]
  have hT : τ' β₀ = β₀ * i₂ (Θ.r b) / μ (Θ.r b) := eq_div_of_mul_eq (h_step_hyp_37794 b) h_ne_zero_hyp_578
  have hQ' : σ' (τ' β₀) = σ' β₀ * i₂ (Θ.r b) / (algebraMap ArtinGaloisStruct462 Φ ζ * μ (Θ.r b)) :=
    eq_div_of_mul_eq (mul_ne_zero hζ' (h_step_hyp_37794 b)) hQ
  have hP : σ' β₀ ≠ 0 := (map_ne_zero _).mpr hβ₀
  have hX : τ' β₁ ≠ 0 := (map_ne_zero _).mpr hβ₁
  have key : σ' (τ' y) * y = algebraMap ArtinGaloisStruct462 Φ ζ * (σ' y * τ' y) := by
    rw [hy, map_div₀, map_div₀, map_div₀, hcomm β₁, h_step_hyp_37328, hQ', hT]
    have := h_step_hyp_25260 b
    have := h_step_hyp_37794 b
    field_simp
  refine ⟨F, inferInstance, inferInstance, k₁, k₂, σ, τ, ⟨y, hyS⟩, h_step_hyp_1836, h_step_hyp_30982,
    fun x => by rw [h_step_hyp_13890, AlgEquiv.coe_refl, id_eq], fun x => by rw [h_step_hyp_40610, AlgEquiv.coe_refl, id_eq], h_step_hyp_29010, ?_, ?_⟩
  · intro h
    exact hy0 (congrArg Subtype.val h)
  · apply Subtype.ext
    have hA : ((algebraMap ArtinGaloisStruct462 F ζ : F) : Φ) = algebraMap ArtinGaloisStruct462 Φ ζ := rfl
    have hM : ∀ u v : F, ((u * v : F) : Φ) = (u : Φ) * v := fun _ _ => rfl
    rw [hM, hM, hM, hA, hσσ', hσσ', hττ']
    exact key

end Arithmetic2.AbelianHeights.Dual
