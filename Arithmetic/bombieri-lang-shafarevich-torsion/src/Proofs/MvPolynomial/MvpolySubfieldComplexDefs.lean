import Proofs.NumberField.NumberFieldMvpolyMatrix45

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620
open aux_sym_9078 MvPolynomial
structure aux_sym_4831 : Prop where
  fld_1768 : aux_sym_9078.AuxNs459
  fld_547 : aux_sym_9078.aux_sym_3740
  fld_700 : aux_sym_9078.aux_sym_10759
  fld_2942 : aux_sym_9078.AuxNs5361
  fld_2676 : aux_sym_9078.aux_sym_11004
  fld_1933 : aux_sym_9078.aux_sym_5844
  fld_2127 : aux_sym_9078.auxDef_1901
  fld_1605 : aux_sym_9078.aux_sym_10
  fld_2039 : aux_sym_9078.auxDef_1590
  fld_216 : aux_sym_9078.F.auxDef_10148
  fld_917 : aux_sym_9078.F.AuxNs249
  fld_710 : aux_sym_9078.F.AuxNs452
  fld_560 : aux_sym_9078.F.aux_sym_5953
  fld_1818 : aux_sym_9078.F.aux_sym_8323
  fld_1254 : aux_sym_9078.F.aux_sym_10678
  fld_1557 : aux_sym_9078.F.aux_sym_3199
  fld_2746 : aux_sym_9078.F.aux_sym_7320
  fld_1965 : aux_sym_9078.F.aux_sym_9809
  fld_1436 : aux_sym_9078.F.auxDef_11238
  fld_2850 : aux_sym_9078.F.ringHomSubfieldComplexDef_3
  fld_1549 : aux_sym_9078.auxDef_229
  fld_2350 : aux_sym_9078.auxDef_4846
  fld_1452 : aux_sym_9078.aux_sym_1183
  fld_858 : aux_sym_9078.aux_sym_6445
  fld_2251 : aux_sym_9078.subgroupDef_25
  fld_438 : aux_sym_9078.aux_sym_6951

variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)

def AuxNs6792 (K : Set ℂ) (δ : ℕ) (V : Set A) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, AuxNs781 K δ P) ∧ V = {τ ∈ X | ∀ P ∈ 𝒢, eval (θ τ) P = 0}
def finsetCardDef_51 (sp : A → Set A) (AuxStruct232 : Set A → ℕ → Prop) (δ n C : ℕ) : Prop := ∀ V, AuxNs6792 X θ Set.univ δ V →
  ∀ (r T : ℕ) (S : Finset A), 1 ≤ T → (∀ p ∈ S, p ∈ V ∧ F.dim X (F.aux_sym_4243 θ) (sp p) = r ∧ ∃ N ≤ T, AuxStruct232 (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, aux_sym_5591 (θ p) (θ q) → p = q) → (∀ p ∈ S, ¬ F.AuxNs156 X θ sp V p) → S.card ^ n ≤ C ^ n * T

variable {X θ}
theorem AuxNs6792.aux_decl_184 {K K' : Set ℂ} {δ : ℕ} {V : Set A} (h : AuxNs6792 X θ K δ V) (hK : K ⊆ K') :
    F.aux_sym_223 X (F.mvpolyComplexCoeffDef_14 θ K') V := by
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨(fun P τ => eval (θ τ) P) '' 𝒢, ?_, by simp⟩
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨⟨k, -, hk⟩, hc⟩ := h1 P hP
  exact ⟨k, P, hk, fun m => hK (hc m), rfl⟩

theorem AuxNs6792.aux_sym_124 {K : Set ℂ} {δ : ℕ} {V : Set A} (h : AuxNs6792 X θ K δ V) (E : Subfield ℂ) (hK : K ⊆ E) (c₀ : κ) {w : ℕ}
    (j : Fin w → κ) (t : Fin w → ℂ) (ht : ∀ i, t i ∈ E) : AuxNs6792 X θ E (δ + 1) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨𝒢 ∪ Set.range fun i => MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, ?_, ?_⟩
  · rintro P (hP | ⟨i, rfl⟩)
    · obtain ⟨⟨k, hk, hk'⟩, hc⟩ := h1 P hP
      exact ⟨⟨k, by omega, hk'⟩, fun m => hK (hc m)⟩
    · refine ⟨⟨1, by omega, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _)⟩, fun m => ?_⟩
      rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
      refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
      all_goals first | exact E.one_mem | exact E.zero_mem
  · ext τ
    simp [or_imp, forall_and, sub_eq_zero, and_assoc]

end aux_sym_3620
