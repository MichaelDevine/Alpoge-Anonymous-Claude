import Proofs.SchemesCurves.SchemeSettingArtinGaloisNs206

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurve TopologicalSpace
open scoped TensorProduct

namespace SchemesCurvesNs354
open IntermediateField

variable {E : Type} [Field E] [NumberField E] {C : SmoothCurve E} {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
  {i : C.X ⟶ 𝒳} {d : Derivation E C.field C.field} {t : C.field}

theorem convex_measure_eq_of_bij_lem (matrix_linear_eq_lem_7804 : ArtinGaloisNs206) (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field => s • power_2 E m (D E _ t) := by
  have hf : IsFunctionField E C.field := (matrix_linear_eq_lem_7804.IsCombinatoricsGraphIffPred16 E C).1
  have : FiniteDimensional E⟮t⟯ C.field := (matrix_linear_eq_lem_7804.IsMvpolyPolyExistsPred114 E C.field hf.1).1 t ht
  exact (matrix_linear_eq_lem_7804.powers E C.field hf.1 t m ⟨ht, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩).1

omit [NumberField E] in
theorem schemes_curves_eq_lem_836 (m : ℕ) (c : C.field) (ω : Ω[C.field⁄E]) : power_2 E m (c • ω) = c ^ m • power_2 E m ω := by
  simpa [power_2] using (PiTensorProduct.tprod C.field).map_smul_univ (fun _ : Fin m => c) fun _ => ω

theorem generic (hI : Integral) (hM : IsModel C f i) {U : 𝒳.Opens} {y : 𝒳} (hy : y ∈ U) :
    genericPoint C.X ∈ i ⁻¹ᵁ U := by
  obtain ⟨_, e, hg, -⟩ := hI E (𝓞 E) C 𝒳 f i hM
  change i (genericPoint C.X) ∈ U
  rw [hg]
  exact ((genericPoint_spec 𝒳).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hy⟩

theorem artin_galois_eq_lem_7100 (hP : ArtinGaloisNs1844) (hM : IsModel C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {U δ} (h)
    (hU : IsChart f U δ) : ∃ (B : Subalgebra (𝓞 E) C.field) (θ : C.field),
      (B : Set C.field) = .range (core_arithmetic_prop_of_inj_lem C i U h) ∧ SchemesCurvesStruct12 d B θ ∧ ∀ ϑ : Ω[C.field⁄E],
        (∀ a, D E C.field (core_arithmetic_prop_of_inj_lem C i U h a) = core_arithmetic_prop_of_inj_lem C i U h (δ a) • ϑ) ↔ ϑ = θ • D E _ t := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp at h1
  obtain ⟨B, θ, hB, hp, hθ⟩ := hP E (𝓞 E) C 𝒳 f i hM d hd U δ h hU
  refine ⟨B, θ, hB, hp, fun ϑ => ⟨fun val_fld_2606 => ?_, ?_⟩⟩
  · obtain ⟨z, hz, h_step_hyp_21172, -⟩ := hp.gen ⊤ (fun _ => trivial) fun _ _ => trivial
    have hz' : z ∈ (B : Set C.field) := hz
    rw [hB] at hz'
    obtain ⟨a, rfl⟩ := hz'
    have h2 := val_fld_2606 a
    rw [hθ] at h_step_hyp_21172
    rw [hD, hθ, mul_smul] at h2
    exact (smul_right_injective _ (left_ne_zero_of_mul h_step_hyp_21172) h2).symm
  · rintro rfl a
    rw [hD, hθ, mul_smul]

theorem artinGaloisDef_22 (hP : ArtinGaloisNs1844) (hM : IsModel C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {U h ϑ}
    (hU : IsDerivMvpolyPolyNeZeroPred C f i U h ϑ) : ∃ (B : Subalgebra (𝓞 E) C.field) (θ : C.field),
      (B : Set C.field) = .range (core_arithmetic_prop_of_inj_lem C i U h) ∧ SchemesCurvesStruct12 d B θ ∧ ϑ = θ • D E _ t := by
  obtain ⟨δ, hδ, val_fld_2606⟩ := hU
  obtain ⟨B, θ, hB, hp, hθ⟩ := artin_galois_eq_lem_7100 hP hM h1 hD h hδ
  exact ⟨B, θ, hB, hp, (hθ ϑ).mp val_fld_2606⟩

theorem artin_galois_mem_of_mvpoly_poly_lem (hI : Integral) (hP : ArtinGaloisNs1844) (hM : IsModel C f i) (h1 : d t = 1)
    (hD : ∀ u, D E _ u = d u • D E _ t) (y : 𝒳) : ∃ U h ϑ, y ∈ U ∧ IsDerivMvpolyPolyNeZeroPred C f i U h ϑ := by
  obtain ⟨U, δ, hy, hU⟩ := hM.nodes y
  obtain ⟨B, θ, -, -, hθ⟩ := artin_galois_eq_lem_7100 hP hM h1 hD (generic hI hM hy) hU
  exact ⟨U, _, _, hy, δ, hU, (hθ _).mpr rfl⟩

theorem mvpoly_poly_weighted_homog_iff_lem (hP : ArtinGaloisNs1844) (hM : IsModel C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) (m : ℕ) (ω) :
    ω ∈ CardStruct C f i m ↔ ∀ U h ϑ, IsDerivMvpolyPolyNeZeroPred C f i U h ϑ → ∃ a, ω = core_arithmetic_prop_of_inj_lem C i U h a • power_2 E m ϑ := by
  simp only [CardStruct, Submodule.mem_iInf]
  refine forall₄_congr fun U h ϑ hU => ⟨fun hω => ?_, ?_⟩
  · obtain ⟨B, θ, hB, -⟩ := artinGaloisDef_22 hP hM h1 hD hU
    induction hω using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact ⟨a, rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by rw [map_add, add_smul]⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      have ha : core_arithmetic_prop_of_inj_lem C i U h a ∈ (B : Set C.field) := hB ▸ ⟨a, rfl⟩
      have hc : c • core_arithmetic_prop_of_inj_lem C i U h a ∈ (B : Set C.field) := B.smul_mem ha c
      rw [hB] at hc
      obtain ⟨b, hb⟩ := hc
      exact ⟨b, by rw [hb, smul_assoc]⟩
  · rintro ⟨a, rfl⟩
    exact Submodule.subset_span ⟨a, rfl⟩

theorem matrixLinearDef_8 (hP : ArtinGaloisNs1844) (hC : CombinatoricsGraphNs30) (hM : IsModel C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t)
    (U : 𝒳 → 𝒳.Opens) (h : ∀ y, genericPoint C.X ∈ i ⁻¹ᵁ U y) (ϑ : 𝒳 → Ω[C.field⁄E]) (hy : ∀ y, y ∈ U y)
    (hU : ∀ y, IsDerivMvpolyPolyNeZeroPred C f i (U y) (h y) (ϑ y)) : ∃ (n : ℕ) (y : Fin n → 𝒳)
      (B : Fin n → Subalgebra (𝓞 E) C.field) (θ : Fin n → C.field), IsAbsExistsPred288 d B θ ∧
        ∀ j, (B j : Set C.field) = .range (core_arithmetic_prop_of_inj_lem C i _ (h (y j))) ∧ ϑ (y j) = θ j • D E _ t := by
  choose B θ hB hp hθ using fun y => artinGaloisDef_22 hP hM h1 hD (hU y)
  obtain ⟨n, y, hn⟩ := hC E (𝓞 E) C 𝒳 f i hM U hy
  refine ⟨n, y, fun j => B (y j), fun j => θ (y j), ⟨fun j => hp _, fun W hW => ?_⟩, fun j => ⟨hB _, hθ _⟩⟩
  obtain ⟨j, hj⟩ := hn W hW
  refine ⟨j, ?_⟩
  rw [hB]
  rintro _ ⟨a, rfl⟩
  exact hj _ a

theorem matrix_linear_eq_lem_3896 (matrix_linear_eq_lem_7804 : ArtinGaloisNs206) (hP : ArtinGaloisNs1844) (hC : CombinatoricsGraphNs30) (hS : IsWeightedHomogPrimeTotDegExistsPred) (hM : IsModel C f i)
    (ht : Transcendental E t) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {m : ℕ} (hm : 0 < m) (φ : C.field)
    (H : ∀ y : 𝒳, ∃ U h ϑ a, y ∈ U ∧ IsDerivMvpolyPolyNeZeroPred C f i U h ϑ ∧
      φ • power_2 E m (D E _ t) = core_arithmetic_prop_of_inj_lem C i U h a • power_2 E m ϑ) : φ ∈ submodule_eq_lem_8 d m := by
  choose U h ϑ a hy hU ha using H
  obtain ⟨n, y, B, θ, hA, hB⟩ := matrixLinearDef_8 hP hC hM h1 hD U h ϑ hy hU
  refine (hS E C.field (matrix_linear_eq_lem_7804.IsCombinatoricsGraphIffPred16 E C).1 d t m ht h1 hD hm φ).1 n B θ hA fun j => ?_
  have h2 := ha (y j)
  rw [(hB j).2, schemes_curves_eq_lem_836, smul_smul] at h2
  have h3 : φ = _ := (convex_measure_eq_of_bij_lem matrix_linear_eq_lem_7804 ht m).1 h2
  rw [h3, mul_div_cancel_right₀ _ (pow_ne_zero m (hA.1 j).ne)]
  change _ ∈ (B j : Set C.field)
  rw [(hB j).1]
  exact ⟨_, rfl⟩

end SchemesCurvesNs354

open SchemesCurvesNs354 in
theorem SchemesCurvesNs354 : IsSchemesCurvesEqPred210 := by
  intro matrix_linear_eq_lem_7804 hI hP hC hS E _ _ C 𝒳 f i m hM hm d t ht h1 hD
  choose U h ϑ hy hU using artin_galois_mem_of_mvpoly_poly_lem hI hP hM h1 hD
  obtain ⟨n, y, B, θ, hA, -⟩ := matrixLinearDef_8 hP hC hM h1 hD U h ϑ hy hU
  refine ⟨⟨n, B, θ, hA⟩, fun φ => ?_⟩
  rw [mvpoly_poly_weighted_homog_iff_lem hP hM h1 hD]
  constructor
  · intro H
    refine matrix_linear_eq_lem_3896 matrix_linear_eq_lem_7804 hP hC hS hM ht h1 hD hm φ fun y => ?_
    obtain ⟨a, ha⟩ := H _ _ _ (hU y)
    exact ⟨_, _, _, a, hy y, hU y, ha⟩
  · intro H U h ϑ hU
    obtain ⟨B, θ, hB, hp, rfl⟩ := artinGaloisDef_22 hP hM h1 hD hU
    have h2 : _ ∈ (B : Set C.field) := (hS E C.field (matrix_linear_eq_lem_7804.IsCombinatoricsGraphIffPred16 E C).1 d t m ht h1 hD hm φ).2 B θ hp H
    rw [hB] at h2
    obtain ⟨a, ha⟩ := h2
    exact ⟨a, by rw [ha, schemes_curves_eq_lem_836, smul_smul, div_mul_cancel₀ _ (pow_ne_zero m hp.ne)]⟩

end Arithmetic2.Parshin.SchemeSetting
