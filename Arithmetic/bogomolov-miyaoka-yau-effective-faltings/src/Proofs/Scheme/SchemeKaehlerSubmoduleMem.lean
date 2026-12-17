import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



section

open CategoryTheory AlgebraicGeometry KaehlerDifferential AuxStruct314

section
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (p : Spec (.of L) ⟶ X)

theorem aux_mem_lem_630 {f : X.functionField} {a : L} (h : algHomDef_4 p f a) :
    f ∈ aux_sym_5398 (aux_sym_234 p) := by
  obtain ⟨a', h1, -⟩ := h
  exact ⟨a', h1⟩

theorem aux_lem_4472 {f g : X.functionField} {a b : L} (hf : algHomDef_4 p f a)
    (hg : algHomDef_4 p g b) :
    algHomDef_4 p (f * g) (a * b) := by
  obtain ⟨a', rfl, rfl⟩ := hf
  obtain ⟨b', rfl, rfl⟩ := hg
  exact ⟨a' * b', map_mul _ _ _, map_mul _ _ _⟩

theorem aux_lem_19803 {f : X.functionField} {a : L} (hf : algHomDef_4 p f a) (m : ℕ) :
    algHomDef_4 p (f ^ m) (a ^ m) := by
  obtain ⟨a', rfl, rfl⟩ := hf
  exact ⟨a' ^ m, map_pow _ _ _, map_pow _ _ _⟩

theorem aux_eq_lem_4184 (aux_sym_8707 : AuxNs1781) {f : X.functionField} {a b : L}
    (ha : algHomDef_4 p f a) (hb : algHomDef_4 p f b) : a = b := by
  obtain ⟨⟨ψ, hψ, -⟩, -⟩ := aux_sym_8707 X L p
  obtain ⟨h, rfl⟩ := (hψ f a).1 ha
  obtain ⟨h', rfl⟩ := (hψ f b).1 hb
  rfl

theorem aux_lem_22401 (aux_sym_8707 : AuxNs1781) {f : X.functionField} {a : L} (ha : algHomDef_4 p f a)
    (ha0 : a ≠ 0) :
    algHomDef_4 p f⁻¹ a⁻¹ := by
  obtain ⟨⟨ψ, hψ, h_step_23711⟩, -⟩ := aux_sym_8707 X L p
  obtain ⟨h, rfl⟩ := (hψ f _).1 ha
  have hu := (h_step_23711 ⟨f, h⟩).1 ha0
  refine (hψ _ _).2 ⟨hu.2.2, ?_⟩
  have : ψ ⟨f⁻¹, hu.2.2⟩ * ψ ⟨f, h⟩ = 1 := by
    rw [← map_mul, ← map_one ψ]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hu.1)
  exact eq_inv_of_mul_eq_one_left this

end

theorem aux_eq_lem_13899 {k K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) (a : K)
    (ω : Ω[K⁄k]) :
    aux_decl_196 k m (a • ω) = a ^ m • aux_decl_196 k m ω := by
  unfold aux_decl_196
  rw [MultilinearMap.map_smul_univ (PiTensorProduct.tprod K) (fun _ => a) (fun _ => ω)]
  simp

theorem scheme_iff_lem_4 (aux_sym_8707 : AuxNs1781) (aux_sym_1501 : AuxNs206) (SL : AuxNs1676)
    {Φ : AuxStruct314} {E : Type} [Field E] (φ : Φ.aux_sym_2892 E) (m : ℕ) (η : Φ.K) (η' : φ.C.field)
    (y : φ.C.X)
    (κ : φ.C.field) (h_step_18868 : κ ≠ 0) (hκ : algHomDef_4 φ.q (Φ.c (φ.i y) / Φ.c (aux_sym_234 φ.q)) κ)
    (hη : algHomDef_4 φ.q (η / Φ.c (aux_sym_234 φ.q) ^ m) η')
    (hreg : η / Φ.c (φ.i y) ^ m ∈ aux_sym_5398 (φ.i y)) :
    η' * (κ⁻¹) ^ m ∈ aux_sym_5398 y ∧ ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ φ.C.X) a,
      aux_sym_234 p = y → (algHomDef_4 (p ≫ φ.i) (η / Φ.c (φ.i y) ^ m) a ↔ algHomDef_4 p (η' * (κ⁻¹) ^ m) a) := by
  obtain ⟨-, hR⟩ := aux_sym_1501 φ.C.X Φ.X φ.i
  obtain ⟨f', h_step_49882, h_step_2613, -, hiff⟩ := hR y _ hreg
  have h1 := (SL Φ (φ.i y)).1
  have h2 := (SL Φ (aux_sym_234 φ.q)).1
  have hg : algHomDef_4 φ.q (η / Φ.c (φ.i y) ^ m) (η' * (κ⁻¹) ^ m) := by
    have := aux_lem_4472 _ hη
      (aux_lem_19803 _ (aux_lem_22401 _ aux_sym_8707 hκ h_step_18868) m)
    convert this using 1
    rw [inv_div, div_pow]
    field_simp
  obtain rfl := aux_eq_lem_4184 _ aux_sym_8707 h_step_49882 hg
  exact ⟨h_step_2613, hiff⟩

end


theorem aux_lem_27198 : auxDef_5341 := by
  intro G _ aux_sym_8707 aux_sym_1501 aux_sym_9621 aux_sym_7729 SL aux_sym_9571 aux_sym_5183 Φ E _ _ φ x
  obtain ⟨τ, hτ, -⟩ := (G.aux_sym_5158 E φ.C 0).1 x
  obtain ⟨-, h_step_7584, h_step_50015⟩ := aux_sym_7729 E φ.C x τ hτ
  obtain ⟨ϑ, aux_sym_4395⟩ := aux_sym_9571 Φ E φ
  obtain ⟨h_step_17627, h_step_17440, h_step_29132, hreg, aux_sym_1305, aux_sym_706, e0, he0, h_step_25199⟩ := aux_sym_5183 Φ E φ ϑ aux_sym_4395 x.aux_decl_415
  obtain ⟨e2, h_step_40100, h_step_28888⟩ := hreg τ h_step_7584
  obtain ⟨e1, h_step_31170, h_step_37972⟩ := h_step_50015 aux_sym_1305 aux_sym_706
  have he : e0 = e1 * e2 := by
    have h := h_step_25199.symm.trans h_step_37972
    rw [h_step_28888, smul_smul] at h
    have h' := smul_left_injective φ.C.field aux_sym_4395.1 h
    exact mul_right_cancel₀ h_step_17440 (by rw [h']; ring)
  have he1 : e1 ≠ 0 := fun h => he0.1 (by rw [he, h, zero_mul])
  have aux_sym_5187 : e2 ≠ 0 := fun h => he0.1 (by rw [he, h, mul_zero])
  have h_step_38797 : e2⁻¹ ∈ aux_sym_5398 x.aux_decl_415 := by
    have : e2⁻¹ = e1 * e0⁻¹ := by rw [he, mul_inv, ← mul_assoc, mul_inv_cancel₀ he1, one_mul]
    rw [this]
    exact mul_mem h_step_31170 he0.2.2
  obtain ⟨⟨ψ, h_step_14081, h_step_26246⟩, -⟩ := aux_sym_8707 φ.C.X E x.1
  obtain ⟨l, hl⟩ : ∃ l, ψ ⟨e2⁻¹, h_step_38797⟩ = l := ⟨_, rfl⟩
  have h_step_54298 : algHomDef_4 x.1 e2⁻¹ l := (h_step_14081 _ _).2 ⟨h_step_38797, hl⟩
  have h_step_17229 : l ≠ 0 :=
    hl ▸ (h_step_26246 ⟨e2⁻¹, h_step_38797⟩).2 ⟨inv_ne_zero aux_sym_5187, h_step_38797, by rw [inv_inv]; exact h_step_40100⟩
  have hw0 : e2 * h_step_17627 ≠ 0 := mul_ne_zero aux_sym_5187 h_step_17440
  refine ⟨τ, (e2 * h_step_17627)⁻¹, l, hτ, h_step_17229, ?_, ?_⟩
  · rw [h_step_28888, smul_smul, inv_mul_cancel₀ hw0, one_smul]
    exact aux_sym_4395
  intro T m η η' α hT aux_sym_600 hα hα0
  have h_step_54074 : aux_sym_234 (CategoryTheory.CategoryStruct.comp x.1 φ.i) = φ.i x.aux_decl_415 := rfl
  rw [h_step_54074] at hα
  refine ⟨?_, ?_, mul_ne_zero hα0 (pow_ne_zero _ h_step_17229)⟩
  · simp only [submoduleIInfDef_2, Submodule.mem_iInf]
    intro y hy
    obtain ⟨h_step_50811, h_step_24978, h_step_38879, -, aux_sym_10730, hfy, aux_sym_5223, h_step_38403, h_step_40348⟩ := aux_sym_5183 Φ E φ ϑ aux_sym_4395 y
    have hR := (scheme_iff_lem_4 aux_sym_8707 aux_sym_1501 SL φ m η η' y h_step_50811 h_step_24978 h_step_38879 aux_sym_600
      (hT y hy)).1
    have h_step_24872 : ϑ = (aux_sym_5223 * h_step_50811)⁻¹ • KaehlerDifferential.D E φ.C.field aux_sym_10730 := by
      rw [h_step_40348, smul_smul, inv_mul_cancel₀ (mul_ne_zero h_step_38403.1 h_step_24978), one_smul]
    have hs : (η' * (e2 * h_step_17627)⁻¹ ^ m) • aux_decl_196 E m (KaehlerDifferential.D E φ.C.field τ)
        = (η' * h_step_50811⁻¹ ^ m * aux_sym_5223⁻¹ ^ m) • aux_decl_196 E m (KaehlerDifferential.D E φ.C.field aux_sym_10730) := by
      rw [mul_smul, ← aux_eq_lem_13899, h_step_28888, smul_smul, inv_mul_cancel₀ hw0,
        one_smul, h_step_24872, aux_eq_lem_13899, smul_smul]
      congr 1
      ring
    rw [hs]
    exact Submodule.subset_span
      ⟨_, mul_mem hR (pow_mem h_step_38403.2.2 m), fun _ => aux_sym_10730, fun _ => hfy, rfl⟩
  · have hR := scheme_iff_lem_4 aux_sym_8707 aux_sym_1501 SL φ m η η' x.aux_decl_415 h_step_17627 h_step_17440 h_step_29132 aux_sym_600
      (by have h := aux_mem_lem_630 _ hα; rwa [h_step_54074] at h)
    have aux_sym_6589 := (hR.2 E x.1 α rfl).1 hα
    have aux_sym_3543 := aux_lem_4472 _ aux_sym_6589 (aux_lem_19803 _ h_step_54298 m)
    refine ((aux_sym_9621 E φ.C).2.2 x _ _).1 ?_
    convert aux_sym_3543 using 1
    ring

end aux_sym_5167.AuxNs2369.AuxNs409
