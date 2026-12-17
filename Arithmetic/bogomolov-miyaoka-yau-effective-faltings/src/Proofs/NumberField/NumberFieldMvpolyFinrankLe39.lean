module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs8
public import Proofs.NumberField.NumberFieldMvpolyLe4

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module

namespace AuxNs3590
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}
  {K : Type} [Field K] [Algebra k K] {ξ : Fin (r + 1) → K}
  {Q Q' Q₁ Q₂ : ∀ (F : Type) [Field F] [NumberField F], aux_sym_5167.V.AuxStruct13 K F → ℝ → Prop}

theorem log_le_lem_414 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

theorem aux_sym_270.aux_sym_224 (A : ℝ) (𝒢 : Finset K)
    (h : ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ z : aux_sym_5167.V.AuxStruct13 K F,
      (∀ g ∈ 𝒢, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) → ∀ t, Q F z t →
        t ≤ A * ω.aux_sym_2182 (fun l => z.val (ξ l)) + C * (1 + Real.log |(discr F : ℝ)|)) :
    ω.aux_sym_270 ξ Q := by
  refine ⟨A, fun ε hε => ⟨𝒢, fun d => ?_⟩⟩
  obtain ⟨C, hC⟩ := h d
  refine ⟨C, fun F _ _ hd z hz hk t ht => ?_⟩
  have e := hC F hd z hz hk t ht
  have := mul_nonneg hε.le (logHeight_nonneg (fun l => z.val (ξ l)))
  linarith

theorem aux_sym_270.mono (h : ω.aux_sym_270 ξ Q) (h_step_48657 : Finset K) (A₀ : ℝ)
    (hQ : ∀ d : ℕ, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ z : aux_sym_5167.V.AuxStruct13 K F,
      (∀ g ∈ h_step_48657, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) → ∀ t, Q' F z t →
        ∃ t', Q F z t' ∧
          t ≤ t' + A₀ * ω.aux_sym_2182 (fun l => z.val (ξ l)) + c * (1 + Real.log |(discr F : ℝ)|)) :
    ω.aux_sym_270 ξ Q' := by
  classical
  obtain ⟨A, hA⟩ := h
  refine ⟨A + A₀, fun ε hε => ?_⟩
  obtain ⟨𝒢, h𝒢⟩ := hA ε hε
  refine ⟨𝒢 ∪ h_step_48657, fun d => ?_⟩
  obtain ⟨C, hC⟩ := h𝒢 d
  obtain ⟨c, hc⟩ := hQ d
  refine ⟨C + c, fun F _ _ hd z hz hk t ht => ?_⟩
  obtain ⟨t', ht', hle⟩ := hc F hd z (fun g hg => hz g (Finset.mem_union_right _ hg)) hk t ht
  have e := hC F hd z (fun g hg => hz g (Finset.mem_union_left _ hg)) hk t' ht'
  linarith [add_mul A A₀ (ω.aux_sym_2182 fun l => z.val (ξ l)), add_mul C c (1 + Real.log |(discr F : ℝ)|)]

theorem aux_sym_270.aux_lem_508 (h : ω.aux_sym_270 ξ Q)
    (hQ : ∀ (F : Type) [Field F] [NumberField F] (z : aux_sym_5167.V.AuxStruct13 K F) (t : ℝ), Q' F z t → ∃ t', Q F z t' ∧ t ≤ t') :
    ω.aux_sym_270 ξ Q' :=
  h.mono ∅ 0 fun _ => ⟨0, fun F _ _ _ z _ _ t ht =>
    let ⟨t', h₁, h₂⟩ := hQ F z t ht
    ⟨t', h₁, by simpa using h₂⟩⟩

theorem aux_sym_270.add (h₁ : ω.aux_sym_270 ξ Q₁) (h₂ : ω.aux_sym_270 ξ Q₂) :
    ω.aux_sym_270 ξ fun F _ _ z t => ∃ t₁ t₂, Q₁ F z t₁ ∧ Q₂ F z t₂ ∧ t ≤ t₁ + t₂ := by
  classical
  obtain ⟨A₁, hA₁⟩ := h₁
  obtain ⟨A₂, hA₂⟩ := h₂
  refine ⟨A₁ + A₂, fun ε hε => ?_⟩
  obtain ⟨h_step_4515, h_step_953⟩ := hA₁ (ε / 2) (half_pos hε)
  obtain ⟨h_step_4231, h_step_6598⟩ := hA₂ (ε / 2) (half_pos hε)
  refine ⟨h_step_4515 ∪ h_step_4231, fun d => ?_⟩
  obtain ⟨C₁, hC₁⟩ := h_step_953 d
  obtain ⟨C₂, hC₂⟩ := h_step_6598 d
  refine ⟨C₁ + C₂, fun F _ _ hd z hz hk t ⟨t₁, t₂, ht₁, ht₂, ht⟩ => ?_⟩
  have e₁ := hC₁ F hd z (fun g hg => hz g (Finset.mem_union_left _ hg)) hk t₁ ht₁
  have e₂ := hC₂ F hd z (fun g hg => hz g (Finset.mem_union_right _ hg)) hk t₂ ht₂
  have hε2 : ε / 2 * logHeight (fun l => z.val (ξ l)) + ε / 2 * logHeight (fun l => z.val (ξ l)) =
      ε * logHeight (fun l => z.val (ξ l)) := by ring
  linarith [add_mul A₁ A₂ (ω.aux_sym_2182 fun l => z.val (ξ l)), add_mul C₁ C₂ (1 + Real.log |(discr F : ℝ)|)]

theorem aux_sym_270.mul (h : ω.aux_sym_270 ξ Q) {a : ℝ} (ha : 0 ≤ a) :
    ω.aux_sym_270 ξ fun F _ _ z t => ∃ t', Q F z t' ∧ t ≤ a * t' := by
  obtain ⟨A, hA⟩ := h
  refine ⟨a * A, fun ε hε => ?_⟩
  obtain ⟨𝒢, h𝒢⟩ := hA (ε / (a + 1)) (div_pos hε (by linarith))
  refine ⟨𝒢, fun d => ?_⟩
  obtain ⟨C, hC⟩ := h𝒢 d
  refine ⟨a * C, fun F _ _ hd z hz hk t ⟨t', ht', ht⟩ => ?_⟩
  have e := mul_le_mul_of_nonneg_left (hC F hd z hz hk t' ht') ha
  have hH := logHeight_nonneg (fun l => z.val (ξ l))
  have h₁ : a * (ε / (a + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have h₂ := mul_le_mul_of_nonneg_right h₁ hH
  have h₃ : a * (ε / (a + 1) * logHeight (fun l => z.val (ξ l)) + A * ω.aux_sym_2182 (fun l => z.val (ξ l)) +
      C * (1 + Real.log |(discr F : ℝ)|)) = a * (ε / (a + 1)) * logHeight (fun l => z.val (ξ l)) +
      a * A * ω.aux_sym_2182 (fun l => z.val (ξ l)) + a * C * (1 + Real.log |(discr F : ℝ)|) := by ring
  linarith

theorem aux_sym_270.aux_sym_39 {α : Type} (s : Finset α)
    {P : α → ∀ (F : Type) [Field F] [NumberField F], aux_sym_5167.V.AuxStruct13 K F → ℝ → Prop}
    (h : ∀ i ∈ s, ω.aux_sym_270 ξ (P i)) :
    ω.aux_sym_270 ξ fun F _ _ z t => ∃ f : α → ℝ, (∀ i ∈ s, P i F z (f i)) ∧ t ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact aux_sym_270.aux_sym_224 0 ∅ fun _ => ⟨0, fun F _ _ _ z _ _ t ⟨f, _, ht⟩ => by simpa using ht⟩
  | insert a s ha ih =>
    refine ((h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).aux_lem_508 ?_
    rintro F _ _ z t ⟨f, hf, ht⟩
    exact ⟨t, ⟨f a, ∑ i ∈ s, f i, hf a (Finset.mem_insert_self a s),
      ⟨f, fun i hi => hf i (Finset.mem_insert_of_mem hi), le_rfl⟩, by rwa [Finset.sum_insert ha] at ht⟩, le_rfl⟩

theorem aux_sym_270.aux_lem_284 (h₁ : ω.aux_sym_270 ξ Q₁) (h₂ : ω.aux_sym_270 ξ Q₂) :
    ω.aux_sym_270 ξ fun F _ _ z t => Q₁ F z t ∨ Q₂ F z t := by
  classical
  obtain ⟨A₁, hA₁⟩ := h₁
  obtain ⟨A₂, hA₂⟩ := h₂
  refine ⟨max A₁ A₂, fun ε hε => ?_⟩
  obtain ⟨h_step_4515, h_step_953⟩ := hA₁ ε hε
  obtain ⟨h_step_4231, h_step_6598⟩ := hA₂ ε hε
  refine ⟨h_step_4515 ∪ h_step_4231, fun d => ?_⟩
  obtain ⟨C₁, hC₁⟩ := h_step_953 d
  obtain ⟨C₂, hC₂⟩ := h_step_6598 d
  refine ⟨max C₁ C₂, fun F _ _ hd z hz hk t ht => ?_⟩
  have hN := ω.le_of_number_field_lem_72 (fun l => z.val (ξ l))
  have hL : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [log_le_lem_414 F]
  have a₁ := mul_le_mul_of_nonneg_right (le_max_left A₁ A₂) hN
  have a₂ := mul_le_mul_of_nonneg_right (le_max_right A₁ A₂) hN
  have c₁ := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hL
  have c₂ := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hL
  rcases ht with ht | ht
  · linarith [hC₁ F hd z (fun g hg => hz g (Finset.mem_union_left _ hg)) hk t ht]
  · linarith [hC₂ F hd z (fun g hg => hz g (Finset.mem_union_right _ hg)) hk t ht]

end AuxNs3590

end AuxNs3019.AuxNs3294
