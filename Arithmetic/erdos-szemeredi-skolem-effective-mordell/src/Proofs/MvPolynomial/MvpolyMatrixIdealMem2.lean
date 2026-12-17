module
public import Proofs.Derivation.DerivationMvpolyMatrix47

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2540

open MvPolynomial AuxNs60 Matrix aux_sym_5167.AuxNs256 AuxNs1443

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : AuxNs4083 R K g}
  {k : Type} [Field k] {ρ : F.AuxNs353 k}

theorem alg_hom_mem_of_localization_prod_lem [CharZero K] [Fintype (AuxNs1859 ρ)] (h₁ : localizationAlgHomDef_4)
    (h₂ : submoduleRingHomAlgHomDef_2) (h₃ : localizationRingHomAlgHomDef_3) (h₄ : detAlgHomDef_2) (h₅ : localizationAlgHomDef)
    (h₆ : auxDef_1866) (hg : 0 < g)
    (G : AuxNs6725 ρ (∏ a : AuxNs1859 ρ, a.auxDef_9878) (FractionRing ρ.Red))
    (h0 : ∏ a : AuxNs1859 ρ, a.auxDef_9878 ≠ 0) : ∃ Γ : G.aux_decl_200.aux_sym_3970.RingHomAlgHomIUnionStruct,
      (letI := G.algebra; algHomDef_148 (𝒟 := G.aux_sym_3970) Γ) ∧
      (∀ f i, algebraMap R (aux_decl_45 K _) (F.frame f i) ∈ Γ.fld_600 1) ∧
        ∀ t, Nonempty (G.aux_decl_200.AuxNs6431 Γ t) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, F.scale (algebraMap R K (∏ a : AuxNs1859 ρ, a.auxDef_9878)) =
      2 ^ e * algebraMap R K (∏ a : AuxNs1859 ρ, a.auxDef_9878) := by
    refine Finset.prod_induction _ (fun r => ∃ e : ℕ,
      F.scale (algebraMap R K r) = 2 ^ e * algebraMap R K r) ?_ ⟨0, by simp⟩ fun a _ => ?_
    · rintro a b ⟨d, hd⟩ ⟨e, he⟩
      exact ⟨d + e, by rw [map_mul, map_mul, hd, he]; ring⟩
    · obtain ⟨d, hd⟩ := F.alg_hom_fld_3 a.1.1
      refine ⟨d + (F.fld_1433 + g * F.fld_2171), ?_⟩
      rw [AuxNs1859.auxDef_9878, map_mul, map_mul, hd, (h₆ R K g F _ G.patch).1]
      ring
  let := G.algebra
  have := (h₁ R K F.injective _ h0).1
  obtain ⟨Γ, hΓ⟩ := h₅ R K g F _ _ G.patch G.aux_sym_3970 _ e he G.standard
  exact ⟨Γ, hΓ, fun f i => (hΓ.1 1 _).2 (by rw [zpow_one]; exact F.alg_hom_fld_29 f i),
    nonempty_of_localization_lem h₁ h₂ h₃ h₄ hg G h0 Γ hΓ⟩

theorem aux_lem_16480 (h₁ : localizationAlgHomDef_4) (h₂ : localizationAlgHomDef_3) (h₃ : ringHomAlgHomDef_14)
    (h₄ : algHomDef_142) (h₅ : detAlgHomDef) (h₆ : submoduleRingHomAlgHomDef_2)
    (h₇ : localizationRingHomAlgHomDef_3) (h₈ : detAlgHomDef_2) (h₉ : idealDef_21) (h₁₀ : algHomDef_184)
    (h₁₁ : auxDef_5216) (h₁₂ : linIndepRingHomAlgHomDef) (h₁₃ : localizationAlgHomDef) (h_step_2575 : auxDef_1866)
    (c₁ : auxDef_7631) (c₂ : auxDef_7155) (c₃ : localizationDef_8) :
    AuxNs6656.AuxNs2540 := by
  intro R K E Θ _ _ _ _ _ _ g hg F ι Λ k _ ρ ⟨i₀⟩ h_step_45031
  classical
  obtain ⟨E₀, h_step_35869⟩ := aux_ne_zero_lem_465 h₉ ρ.red i₀ (ρ.fld_2237 i₀)
  let H : R := ∏ a : AuxNs1859 ρ, a.auxDef_9878
  have hH : ρ.red H ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => a.aux_ne_zero_lem_206
  have h_step_8519 : H ≠ 0 := fun h => hH (by rw [h, map_zero])
  have hunit : ∀ w : ρ.Red, w ≠ 0 → IsUnit (algebraMap ρ.Red (FractionRing ρ.Red) w) :=
    fun w hw => IsUnit.mk0 _ (by simpa using hw)
  have hdvd : ∀ a : AuxNs1859 ρ, a.auxDef_9878 ∣ H :=
    fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  obtain ⟨G⟩ := h₂ R K g F k ρ i₀ E₀ H (FractionRing ρ.Red) (AlgHom.id _ _) Function.injective_id
    (hdvd ⟨(i₀, E₀), h_step_35869⟩) (hunit _ hH)
  obtain ⟨Loc, _, _, _, _, _⟩ : ∃ (Loc : AuxNs1859 ρ → Type) (_ : ∀ a, CommRing (Loc a))
      (_ : ∀ a, Algebra ρ.Red (Loc a)) (_ : ∀ a, Algebra k (Loc a))
      (_ : ∀ a, IsScalarTower k ρ.Red (Loc a)),
      ∀ a, IsLocalization.Away (ρ.red a.auxDef_9878) (Loc a) :=
    ⟨fun a => Localization.Away (ρ.red a.auxDef_9878), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  let j : ∀ a : AuxNs1859 ρ, Loc a →ₐ[ρ.Red] FractionRing ρ.Red :=
    fun a => ⟨IsLocalization.Away.lift (ρ.red a.auxDef_9878) (hunit _ a.aux_ne_zero_lem_206),
      IsLocalization.Away.lift_eq _ _⟩
  have hj : ∀ a, Function.Injective (j a) := fun a =>
    (IsLocalization.lift_injective_iff _).2 fun x y => by
      rw [(IsFractionRing.injective ρ.Red (FractionRing ρ.Red)).eq_iff,
        (IsLocalization.injective (Loc a)
          (powers_le_nonZeroDivisors_of_noZeroDivisors a.aux_ne_zero_lem_206)).eq_iff]
  have hP := fun a : AuxNs1859 ρ => h₂ R K g F k ρ a.1.1 a.1.2 a.auxDef_9878 _ (j a) (hj a) dvd_rfl
    (IsLocalization.Away.algebraMap_isUnit (ρ.red a.auxDef_9878))
  have P := fun a => (hP a).some
  choose res hres using fun a => eq_of_alg_hom_lem_82 h₁ h₃ h₄ h₅ hg (P a) G (j a) (hj a) h_step_8519
    (hdvd a)
  obtain ⟨Γ, h_step_39600, hΓ, hs⟩ := alg_hom_mem_of_localization_prod_lem h₁ h₆ h₇ h₈ h₁₃ h_step_2575 hg G h_step_8519
  have h_step_16791 : ∃ o, F.den o ∣ H := ⟨i₀, (dvd_mul_right _ _).trans (hdvd ⟨(i₀, E₀), h_step_35869⟩)⟩
  have h_step_11211 : ∀ a : AuxNs1859 ρ, ∃ o, F.den o ∣ a.auxDef_9878 := fun a => ⟨a.1.1, dvd_mul_right _ _⟩
  have h_step_6343 : ∀ a : AuxNs1859 ρ, a.auxDef_9878 ≠ 0 := fun a h => a.aux_ne_zero_lem_206 (by rw [h, map_zero])
  obtain ⟨cG, aux_sym_4071⟩ := c₁ R K E Θ g F ι Λ k ρ H _ G hg h_step_8519 h_step_16791 h_step_45031
  choose aux_sym_6792 h_step_48520 using fun a => c₁ R K E Θ g F ι Λ k ρ a.auxDef_9878 _ (P a) hg (h_step_6343 a) (h_step_11211 a) h_step_45031
  have hex : ∀ z : FractionRing ρ.Red, (∀ a, ∃ w, (res a).aux_sym_9295 w = z) →
      ∃ w, G.aux_decl_200.coord w = z := fun z hz => h₁₀ R K g F k ρ _ z fun i E hE => by
    obtain ⟨w, rfl⟩ := hz ⟨(i, E), hE⟩
    obtain ⟨n, v, aux_sym_6589⟩ := IsLocalization.Away.surj (ρ.red (AuxNs1859.auxDef_9878 ⟨(i, E), hE⟩)) w
    refine ⟨n, v, ?_⟩
    have := congrArg (j ⟨(i, E), hE⟩) aux_sym_6589
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, mul_comm] at this
    rw [hres]
    exact this
  let 𝒜 : AuxStruct20 (F.aux_sym_4228 ρ) := {
    Gen := FractionRing ρ.Red
    Index := AuxNs1859 ρ
    Loc := Loc
    gen := G.aux_decl_200
    loc := fun a => (P a).aux_decl_200
    res := res
    aux_sym_10295 := IsFractionRing.injective ρ.Red _
    aux_sym_7249 := hex
    fld_2763 := fun f => hunit _ (ρ.fld_1211 f)
    split := fun a => (P a).split h₁₁
    aux_sym_3532 := Γ
    alg_hom_fld_2 := hΓ
    aux_sym_930 := fun t => (hs t).some }
  have hcov : AuxStruct270 𝒜 Λ := {
    gen := cG
    loc := aux_sym_6792
    res := fun a e => by
      change (res a).matrix *ᵥ _ = _
      rw [aux_sym_4071, h_step_48520 a]
      exact c₂ R K E g F ι k ρ _ _ _ _ (P a) G (res a) e
    aux_sym_930 := fun t e => by
      change ((hs t).some).matrix *ᵥ _ = _
      rw [aux_sym_4071]
      exact c₃ R K E g F ι k ρ H G Γ h_step_39600 h_step_45031.1 t (hs t).some e }
  refine ⟨𝒜, ⟨hcov⟩, ?_, ?_⟩
  · intro A _ x i E hx hE
    refine ⟨Set.univ, Ideal.span_univ, fun c _ => ?_⟩
    let a : AuxNs1859 ρ := ⟨(i, E), hE⟩
    have ha : IsUnit (x (ρ.red a.auxDef_9878)) := hx
    obtain ⟨y, hy⟩ := ring_hom_alg_hom_eq_of_localization_lem (Loc a) ((algebraMap A (Localization.Away c)).comp x)
      (ρ.red a.auxDef_9878) (by rw [RingHom.comp_apply]; exact ha.map _)
    exact ⟨a, y, hy⟩
  · intro A _ x i hx
    obtain ⟨E, hE⟩ := aux_ne_zero_lem_465 h₉ (x.comp ρ.red) i hx
    let a : AuxNs1859 ρ := ⟨(i, E), fun h => hE (by rw [RingHom.comp_apply, h, map_zero])⟩
    have ha : IsUnit (x (ρ.red a.auxDef_9878)) := IsUnit.mk0 _ (by
      rw [AuxNs1859.auxDef_9878, map_mul, map_mul]
      exact mul_ne_zero hx hE)
    obtain ⟨y, hy⟩ := ring_hom_alg_hom_eq_of_localization_lem (Loc a) x _ ha
    exact ⟨a, y, hy, (P a).aux_decl_46 h₁₂ y⟩

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2540
