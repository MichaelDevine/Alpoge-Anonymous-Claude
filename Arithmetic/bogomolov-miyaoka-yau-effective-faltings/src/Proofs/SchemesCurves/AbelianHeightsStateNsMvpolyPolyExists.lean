import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace SchemesCurvesNs62
open CategoryTheory AlgebraicGeometry KaehlerDifferential SchemesCurvesNs914

theorem mvpoly_poly_exists_lem_126 {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) {y : X} (hy : y ∈ U)
    (a : X.presheaf.stalk y) : ∃ b₁ b₂ : Γ(X, U), IsUnit (X.presheaf.germ U y hy b₂) ∧
      a * X.presheaf.germ U y hy b₂ = X.presheaf.germ U y hy b₁ := by
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hy⟩ : U)
  have := hU.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨⟨b₁, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl a
  exact ⟨b₁, s, IsLocalization.map_units _ s, IsLocalization.mk'_spec _ _ _⟩

theorem schemes_curves_prop_of_scheme_lem_94 {X : Scheme.{0}} [IsIntegral X] {y : X} {g : X.presheaf.stalk y}
    (hg : IsUnit g) : IsUnitAt y (algebraMap _ X.functionField g) := by
  obtain ⟨v, rfl⟩ := hg
  refine ⟨(v.isUnit.map (algebraMap (X.presheaf.stalk y) X.functionField)).ne_zero,
    ⟨v, rfl⟩, ⟨↑v⁻¹, ?_⟩⟩
  exact map_units_inv (algebraMap (X.presheaf.stalk y) X.functionField) v

section
variable {A B E L : Type} [CommRing A] [CommRing B] [Algebra A B] [Field E] [Field L] [Algebra E L]

theorem MatrixLinearNs66 (hC : MatrixLinearNs724) (t : A →+* E) (ρ : B →+* L)
    (h : ρ.comp (algebraMap A B) = (algebraMap E L).comp t) {δ : Derivation A B B}
    (hδ : IsDualising δ) (u f : B) : ρ (δ u) • D E L (ρ f) = ρ (δ f) • D E L (ρ u) := by
  let _ : Module B Ω[L⁄E] := Module.compHom _ ρ
  let _ : Module A Ω[L⁄E] := Module.compHom _ (ρ.comp (algebraMap A B))
  have : IsScalarTower A B Ω[L⁄E] := ⟨fun a b m => by
    change ρ (a • b) • m = ρ (algebraMap A B a) • ρ b • m
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  let d : Derivation A B Ω[L⁄E] :=
    { toFun := fun b => D E L (ρ b)
      map_add' := fun a b => by simp
      map_smul' := fun a b => by
        change D E L (ρ (a • b)) = ρ (algebraMap A B a) • D E L (ρ b)
        have ht : ρ (algebraMap A B a) = algebraMap E L (t a) := RingHom.congr_fun h a
        rw [Algebra.smul_def, map_mul, Derivation.leibniz, ht, Derivation.map_algebraMap,
          smul_zero, add_zero]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        change D E L (ρ (a * b)) = ρ a • D E L (ρ b) + ρ b • D E L (ρ a)
        rw [map_mul, Derivation.leibniz] }
  exact hC A B δ hδ Ω[L⁄E] d u f

theorem polynomial_rings_le_lem_78 (ρ : B →+* L) (hadj : IntermediateField.adjoin E (Set.range ρ) = ⊤)
    (h : ∀ b, D E L (ρ b) = 0) (x : L) : D E L x = 0 := by
  let S : IntermediateField E L :=
    { carrier := {x | D E L x = 0}
      mul_mem' := fun {a b} (ha : D E L a = 0) (hb : D E L b = 0) => by
        change D E L (a * b) = 0
        rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      add_mem' := fun {a b} (ha : D E L a = 0) (hb : D E L b = 0) => by
        change D E L (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      algebraMap_mem' := fun c => Derivation.map_algebraMap _ c
      inv_mem' := fun a (ha : D E L a = 0) => by
        change D E L a⁻¹ = 0
        rcases eq_or_ne a 0 with rfl | h0
        · simp
        · have h1 := congrArg (D E L) (mul_inv_cancel₀ h0)
          rw [Derivation.leibniz, ha, smul_zero, add_zero, Derivation.map_one_eq_zero] at h1
          exact (smul_eq_zero.1 h1).resolve_left h0 }
  have hle : IntermediateField.adjoin E (Set.range ρ) ≤ S :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨b, rfl⟩; exact h b)
  rw [hadj] at hle
  exact hle (IntermediateField.mem_top (x := x))

end

theorem polynomial_rings_exists_lem_8 (G : CoreArithmeticStruct36) {E : Type} [Field E] [CharZero E] (C : SmoothCurve E) :
    ∃ x : C.field, D E C.field x ≠ 0 := by
  have core_arithmetic_eq_lem_15176 := (G.words' E C).1.1
  obtain ⟨τ, hτ⟩ := (G.val_fld_3932 E C.field core_arithmetic_eq_lem_15176).2.1
  have hb := (G.val_fld_3932 E C.field core_arithmetic_eq_lem_15176).2.2 τ hτ
  refine ⟨τ, fun h0 => one_ne_zero (hb.1 ?_ : (1 : C.field) = 0)⟩
  change (1 : C.field) • D E C.field τ = (0 : C.field) • D E C.field τ
  rw [h0, smul_zero, smul_zero]

end SchemesCurvesNs62

theorem schemes_curves_eq_lem_848 : IsCoreArithmeticEqPred2648 := by
  intro G h_mem_hyp_258 h_step_hyp_53834 h_subset_hyp_122 h_step_hyp_13192 val_fld_5846 hCS h_step_hyp_46990 h_le_hyp_12420 Φ E _ _ φ
  obtain ⟨χ, hyU⟩ := Φ.convex_measure_exists_lem_112 (sum_eq_lem_44 φ.q)
  obtain ⟨t, ρ, hR⟩ := (h_step_hyp_46990 Φ E φ χ.toArtinGaloisNs1844).1 hyU
  have h_step_hyp_20206 := ((h_step_hyp_46990 Φ E φ χ.toArtinGaloisNs1844).2 t ρ hR).1
  have hy : sum_eq_lem_44 φ.q = φ.i (genericPoint φ.C.X) := (h_step_hyp_13192 φ.C.X Φ.X φ.i).1
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : Φ.IsSchemesCurvesExistsPred2 (sum_eq_lem_44 φ.q) := hy ▸ (h_le_hyp_12420 Φ E φ).1 _
  obtain ⟨a₀, ha₀⟩ := ((hCS Φ).2.2 χ _ hyU).1 polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨ψ, hψ, h_ne_zero_hyp_1598⟩ := (h_subset_hyp_122 Φ.X φ.C.field φ.q).1
  have zmodDef_48 : ∀ f z, Value2 φ.q f z → ∃ h, ψ ⟨f, h⟩ = z := fun f z => (hψ f z).1
  have hρ : ∀ b, ∃ h, ψ ⟨χ.ι b, h⟩ = ρ b := fun b => zmodDef_48 _ _ (hR.2.2 b)
  have hu := χ.unit _ hyU
  have hu' : ψ ⟨χ.e / Φ.c (sum_eq_lem_44 φ.q), hu.2.1⟩ ≠ 0 := (h_ne_zero_hyp_1598 _).2 hu
  have hc : Φ.c (sum_eq_lem_44 φ.q) ≠ 0 := (val_fld_5846 Φ _).1
  have hδ₀ : ρ (χ.δ a₀) ≠ 0 := by
    obtain ⟨h, e⟩ := hρ (χ.δ a₀)
    rw [← e]
    exact (h_ne_zero_hyp_1598 _).2 (((h_step_hyp_53834 Φ.X).2.2 χ.U χ.mem (χ.δ a₀) _ hyU).2.2 ha₀)
  set ω := (ρ (χ.δ a₀))⁻¹ • KaehlerDifferential.D E φ.C.field (ρ a₀) with hω
  have hD : ∀ b, KaehlerDifferential.D E φ.C.field (ρ b) = ρ (χ.δ b) • ω := fun b => by
    rw [hω, smul_comm, ← SchemesCurvesNs62.MatrixLinearNs66 h_mem_hyp_258 t ρ h_step_hyp_20206.1 χ.val_fld_5656 a₀ b, smul_smul,
      inv_mul_cancel₀ hδ₀, one_smul]
  have h_step_hyp_2520 : ω ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := SchemesCurvesNs62.polynomial_rings_exists_lem_8 G φ.C
    exact hx (SchemesCurvesNs62.polynomial_rings_le_lem_78 ρ h_step_hyp_20206.2 (fun b => by rw [hD, h0, smul_zero]) x)
  set u' := ψ ⟨χ.e / Φ.c (sum_eq_lem_44 φ.q), hu.2.1⟩ with h_step_hyp_26194
  refine ⟨u'⁻¹ • ω, smul_ne_zero (inv_ne_zero hu') h_step_hyp_2520, ?_⟩
  intro f e f' e' hS hf he
  obtain ⟨hfm, h_step_hyp_10642⟩ := zmodDef_48 f f' hf
  obtain ⟨hem, h_norm_mem_hyp_6⟩ := zmodDef_48 e e' he
  obtain ⟨a, ha, -⟩ := hf
  obtain ⟨b₁, b₂, hb₂, hab⟩ := SchemesCurvesNs62.mvpoly_poly_exists_lem_126 χ.affine hyU a
  have : Nonempty χ.U := ⟨⟨_, hyU⟩⟩
  have h_eq_hyp_7502 : f * χ.ι b₂ = χ.ι b₁ := by
    have h1 := congrArg (algebraMap (Φ.X.presheaf.stalk (sum_eq_lem_44 φ.q)) Φ.X.functionField) hab
    rw [map_mul, ha, AlgebraicGeometry.Scheme.algebraMap_germ_eq_germToFunctionField,
      AlgebraicGeometry.Scheme.algebraMap_germ_eq_germToFunctionField] at h1
    exact h1
  have hu₂ : IsUnitAt (sum_eq_lem_44 φ.q) (χ.ι b₂) := by
    have h1 := SchemesCurvesNs62.schemes_curves_prop_of_scheme_lem_94 hb₂
    rwa [AlgebraicGeometry.Scheme.algebraMap_germ_eq_germToFunctionField] at h1
  obtain ⟨h₁, hψ₁⟩ := hρ b₁
  obtain ⟨h₂, hψ₂⟩ := hρ b₂
  obtain ⟨h₁', h_step_hyp_54686⟩ := hρ (χ.δ b₁)
  obtain ⟨h₂', h_step_hyp_43866⟩ := hρ (χ.δ b₂)
  have h_le_hyp_13762 : ρ b₂ ≠ 0 := by
    rw [← hψ₂]
    exact (h_ne_zero_hyp_1598 _).2 hu₂
  have hS' : KaehlerDifferential.D (Base Φ.π) Φ.K f = (e * Φ.c (sum_eq_lem_44 φ.q)) • Φ.θ := hS
  have hs : ∀ b, KaehlerDifferential.D (Base Φ.π) Φ.K (χ.ι b) = (χ.ι (χ.δ b) * χ.e) • Φ.θ :=
    fun b => χ.slope b
  have hK : f * χ.ι (χ.δ b₂) * (χ.e / Φ.c (sum_eq_lem_44 φ.q)) + χ.ι b₂ * e =
      χ.ι (χ.δ b₁) * (χ.e / Φ.c (sum_eq_lem_44 φ.q)) := by
    have h1 := congrArg (KaehlerDifferential.D (Base Φ.π) Φ.K) h_eq_hyp_7502
    rw [Derivation.leibniz, hS', hs b₂, hs b₁, smul_smul, smul_smul, ← add_smul, ← sub_eq_zero,
      ← sub_smul] at h1
    have h2 := (smul_eq_zero.1 h1).resolve_right Φ.ne
    have h3 : χ.e / Φ.c (sum_eq_lem_44 φ.q) * Φ.c (sum_eq_lem_44 φ.q) = χ.e := div_mul_cancel₀ _ hc
    apply mul_right_cancel₀ hc
    linear_combination h2 + (f * χ.ι (χ.δ b₂) - χ.ι (χ.δ b₁)) * h3
  have val_fld_5668 : f' * ρ (χ.δ b₂) * u' + ρ b₂ * e' = ρ (χ.δ b₁) * u' := by
    have h1 := congrArg ψ (Subtype.ext hK : (⟨f, hfm⟩ * ⟨_, h₂'⟩ * ⟨_, hu.2.1⟩ +
      ⟨_, h₂⟩ * ⟨e, hem⟩ : localRing (sum_eq_lem_44 φ.q)) = ⟨_, h₁'⟩ * ⟨_, hu.2.1⟩)
    simpa only [map_add, map_mul, h_step_hyp_10642, h_norm_mem_hyp_6, hψ₁, hψ₂, h_step_hyp_54686, h_step_hyp_43866, ← h_step_hyp_26194] using h1
  have hL2 : f' * ρ b₂ = ρ b₁ := by
    have h1 := congrArg ψ
      (Subtype.ext h_eq_hyp_7502 : (⟨f, hfm⟩ * ⟨_, h₂⟩ : localRing (sum_eq_lem_44 φ.q)) = ⟨_, h₁⟩)
    simpa only [map_mul, h_step_hyp_10642, hψ₁, hψ₂] using h1
  have h3 := congrArg (KaehlerDifferential.D E φ.C.field) hL2
  rw [Derivation.leibniz, hD b₂, hD b₁] at h3
  have hc' : ρ (χ.δ b₁) - f' * ρ (χ.δ b₂) = ρ b₂ * e' * u'⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hu']
    linear_combination -val_fld_5668
  apply smul_right_injective _ h_le_hyp_13762
  change ρ b₂ • _ = ρ b₂ • _
  rw [smul_smul, smul_smul, ← hc', sub_smul, ← h3, mul_smul]
  abel

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
