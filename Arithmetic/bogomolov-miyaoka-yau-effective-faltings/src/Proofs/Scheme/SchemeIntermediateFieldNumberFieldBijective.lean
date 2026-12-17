import Proofs.Scheme.MeasureSchemeNumberFieldDefs

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential AuxNs2369 TopologicalSpace
open scoped TensorProduct

namespace AuxNs2544
open IntermediateField

variable {E : Type} [Field E] [NumberField E] {C : AuxNs2369 E} {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
  {i : C.X ⟶ 𝒳} {d : Derivation E C.field C.field} {t : C.field}

theorem aux_lem_472 (aux_sym_6199 : AuxStruct41) (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field => s • aux_decl_196 E m (D E _ t) := by
  have hf : auxDef_3164 E C.field := (aux_sym_6199.aux_sym_4681 E C).1
  have : FiniteDimensional E⟮t⟯ C.field := (aux_sym_6199.aux_sym_4098 E C.field hf.1).1 t ht
  exact (aux_sym_6199.powers E C.field hf.1 t m ⟨ht, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩).1

omit [NumberField E] in
theorem aux_eq_lem_3543 (m : ℕ) (c : C.field) (ω : Ω[C.field⁄E]) : aux_decl_196 E m (c • ω) = c ^ m • aux_decl_196 E m ω := by
  simpa [aux_decl_196] using (PiTensorProduct.tprod C.field).map_smul_univ (fun _ : Fin m => c) fun _ => ω

theorem aux_sym_7162 (hI : Integral) (hM : AuxNs6188 C f i) {U : 𝒳.Opens} {y : 𝒳} (hy : y ∈ U) :
    genericPoint C.X ∈ i ⁻¹ᵁ U := by
  obtain ⟨_, e, hg, -⟩ := hI E (𝓞 E) C 𝒳 f i hM
  change i (genericPoint C.X) ∈ U
  rw [hg]
  exact ((genericPoint_spec 𝒳).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hy⟩

theorem aux_sym_7565 (hP : AuxStruct203) (hM : AuxNs6188 C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {U δ} (h)
    (hU : AuxStruct170 f U δ) : ∃ (B : Subalgebra (𝓞 E) C.field) (θ : C.field),
      (B : Set C.field) = .range (aux_decl_105 C i U h) ∧ SubalgebraLogStruct d B θ ∧ ∀ ϑ : Ω[C.field⁄E],
        (∀ a, D E C.field (aux_decl_105 C i U h a) = aux_decl_105 C i U h (δ a) • ϑ) ↔ ϑ = θ • D E _ t := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp at h1
  obtain ⟨B, θ, hB, hp, hθ⟩ := hP E (𝓞 E) C 𝒳 f i hM d hd U δ h hU
  refine ⟨B, θ, hB, hp, fun ϑ => ⟨fun aux_sym_4395 => ?_, ?_⟩⟩
  · obtain ⟨z, hz, h_step_18726, -⟩ := hp.gen ⊤ (fun _ => trivial) fun _ _ => trivial
    have hz' : z ∈ (B : Set C.field) := hz
    rw [hB] at hz'
    obtain ⟨a, rfl⟩ := hz'
    have h2 := aux_sym_4395 a
    rw [hθ] at h_step_18726
    rw [hD, hθ, mul_smul] at h2
    exact (smul_right_injective _ (left_ne_zero_of_mul h_step_18726) h2).symm
  · rintro rfl a
    rw [hD, hθ, mul_smul]

theorem aux_sym_147 (hP : AuxStruct203) (hM : AuxNs6188 C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {U h ϑ}
    (hU : auxDef_2470 C f i U h ϑ) : ∃ (B : Subalgebra (𝓞 E) C.field) (θ : C.field),
      (B : Set C.field) = .range (aux_decl_105 C i U h) ∧ SubalgebraLogStruct d B θ ∧ ϑ = θ • D E _ t := by
  obtain ⟨δ, hδ, aux_sym_4395⟩ := hU
  obtain ⟨B, θ, hB, hp, hθ⟩ := aux_sym_7565 hP hM h1 hD h hδ
  exact ⟨B, θ, hB, hp, (hθ ϑ).mp aux_sym_4395⟩

theorem aux_lem_41 (hI : Integral) (hP : AuxStruct203) (hM : AuxNs6188 C f i) (h1 : d t = 1)
    (hD : ∀ u, D E _ u = d u • D E _ t) (y : 𝒳) : ∃ U h ϑ, y ∈ U ∧ auxDef_2470 C f i U h ϑ := by
  obtain ⟨U, δ, hy, hU⟩ := hM.nodes y
  obtain ⟨B, θ, -, -, hθ⟩ := aux_sym_7565 hP hM h1 hD (aux_sym_7162 hI hM hy) hU
  exact ⟨U, _, _, hy, δ, hU, (hθ _).mpr rfl⟩

theorem aux_iff_lem_47 (hP : AuxStruct203) (hM : AuxNs6188 C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) (m : ℕ) (ω) :
    ω ∈ auxDef_6 C f i m ↔ ∀ U h ϑ, auxDef_2470 C f i U h ϑ → ∃ a, ω = aux_decl_105 C i U h a • aux_decl_196 E m ϑ := by
  simp only [auxDef_6, Submodule.mem_iInf]
  refine forall₄_congr fun U h ϑ hU => ⟨fun hω => ?_, ?_⟩
  · obtain ⟨B, θ, hB, -⟩ := aux_sym_147 hP hM h1 hD hU
    induction hω using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact ⟨a, rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by rw [map_add, add_smul]⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      have ha : aux_decl_105 C i U h a ∈ (B : Set C.field) := hB ▸ ⟨a, rfl⟩
      have hc : c • aux_decl_105 C i U h a ∈ (B : Set C.field) := B.smul_mem ha c
      rw [hB] at hc
      obtain ⟨b, hb⟩ := hc
      exact ⟨b, by rw [hb, smul_assoc]⟩
  · rintro ⟨a, rfl⟩
    exact Submodule.subset_span ⟨a, rfl⟩

theorem aux_decl_61 (hP : AuxStruct203) (hC : aux_sym_280) (hM : AuxNs6188 C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t)
    (U : 𝒳 → 𝒳.Opens) (h : ∀ y, genericPoint C.X ∈ i ⁻¹ᵁ U y) (ϑ : 𝒳 → Ω[C.field⁄E]) (hy : ∀ y, y ∈ U y)
    (hU : ∀ y, auxDef_2470 C f i (U y) (h y) (ϑ y)) : ∃ (n : ℕ) (y : Fin n → 𝒳)
      (B : Fin n → Subalgebra (𝓞 E) C.field) (θ : Fin n → C.field), aux_decl_856 d B θ ∧
        ∀ j, (B j : Set C.field) = .range (aux_decl_105 C i _ (h (y j))) ∧ ϑ (y j) = θ j • D E _ t := by
  choose B θ hB hp hθ using fun y => aux_sym_147 hP hM h1 hD (hU y)
  obtain ⟨n, y, hn⟩ := hC E (𝓞 E) C 𝒳 f i hM U hy
  refine ⟨n, y, fun j => B (y j), fun j => θ (y j), ⟨fun j => hp _, fun W hW => ?_⟩, fun j => ⟨hB _, hθ _⟩⟩
  obtain ⟨j, hj⟩ := hn W hW
  refine ⟨j, ?_⟩
  rw [hB]
  rintro _ ⟨a, rfl⟩
  exact hj _ a

theorem aux_lem_9221 (aux_sym_6199 : AuxStruct41) (hP : AuxStruct203) (hC : aux_sym_280) (hS : auxDef_208) (hM : AuxNs6188 C f i)
    (ht : Transcendental E t) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {m : ℕ} (hm : 0 < m) (φ : C.field)
    (H : ∀ y : 𝒳, ∃ U h ϑ a, y ∈ U ∧ auxDef_2470 C f i U h ϑ ∧
      φ • aux_decl_196 E m (D E _ t) = aux_decl_105 C i U h a • aux_decl_196 E m ϑ) : φ ∈ aux_decl_422 d m := by
  choose U h ϑ a hy hU ha using H
  obtain ⟨n, y, B, θ, hA, hB⟩ := aux_decl_61 hP hC hM h1 hD U h ϑ hy hU
  refine (hS E C.field (aux_sym_6199.aux_sym_4681 E C).1 d t m ht h1 hD hm φ).1 n B θ hA fun j => ?_
  have h2 := ha (y j)
  rw [(hB j).2, aux_eq_lem_3543, smul_smul] at h2
  have h3 : φ = _ := (aux_lem_472 aux_sym_6199 ht m).1 h2
  rw [h3, mul_div_cancel_right₀ _ (pow_ne_zero m (hA.1 j).ne)]
  change _ ∈ (B j : Set C.field)
  rw [(hB j).1]
  exact ⟨_, rfl⟩

end AuxNs2544

open AuxNs2544 in
theorem AuxNs2544 : auxDef_6921 := by
  intro aux_sym_6199 hI hP hC hS E _ _ C 𝒳 f i m hM hm d t ht h1 hD
  choose U h ϑ hy hU using aux_lem_41 hI hP hM h1 hD
  obtain ⟨n, y, B, θ, hA, -⟩ := aux_decl_61 hP hC hM h1 hD U h ϑ hy hU
  refine ⟨⟨n, B, θ, hA⟩, fun φ => ?_⟩
  rw [aux_iff_lem_47 hP hM h1 hD]
  constructor
  · intro H
    refine aux_lem_9221 aux_sym_6199 hP hC hS hM ht h1 hD hm φ fun y => ?_
    obtain ⟨a, ha⟩ := H _ _ _ (hU y)
    exact ⟨_, _, _, a, hy y, hU y, ha⟩
  · intro H U h ϑ hU
    obtain ⟨B, θ, hB, hp, rfl⟩ := aux_sym_147 hP hM h1 hD hU
    have h2 : _ ∈ (B : Set C.field) := (hS E C.field (aux_sym_6199.aux_sym_4681 E C).1 d t m ht h1 hD hm φ).2 B θ hp H
    rw [hB] at h2
    obtain ⟨a, ha⟩ := h2
    exact ⟨a, by rw [ha, aux_eq_lem_3543, smul_smul, div_mul_cancel₀ _ (pow_ne_zero m hp.ne)]⟩

end aux_sym_5167.AuxNs6225.aux_sym_956
