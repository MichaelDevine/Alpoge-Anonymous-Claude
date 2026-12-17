module
public import Proofs.Measure.MeasureGaloisNumberField342
public import Proofs.Measure.MeasureGaloisNumberField340
public import Proofs.Measure.MeasureGaloisNumberField264
public import Proofs.Measure.MeasurableMeasureIntegrableEq57

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]

variable {c₂ cF : ℕ} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem exists_of_alg_hom_nnreal_lem (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) {c : ℕ} (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.algHomNnrealDef_10 aux_sym_4014 a) (hν : (Fintype.card ν : ℝ) ≤ aux_sym_5427 ^ 4 + 2)
    {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} (hX : AuxNs2909 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y)
    (hQ : (aux_sym_4014 y : ℝ) * sc.T ^ c ≤ aux_sym_4014 x) (τ : L ≃ₐ[ℚ] L) {aux_sym_998 : ℝ} (h_step_5902 : g.β ≤ aux_sym_998) (h_step_32047 : aux_sym_998 ≤ g.β * sc.T ^ 2)
    (hint : ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ)
    (aux_sym_3898 : ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ aux_sym_998 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ aux_sym_998 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ')) :
    ∃ aux_sym_7877 : AuxNs4655 w sc g c (aux_sym_1782 x y) Unit (auxDef_5664 w aux_sym_4014 x y) (aux_sym_8728 w.D (aux_sym_4014 y)) (aux_sym_4014 x) (auxDef_7490 aux_sym_4014 x y),
      algHomNnrealDef_12 x y hxy X a τ aux_sym_998 aux_sym_7877 := by
  exact MeasureGaloisNs101.exists_of_alg_hom_nnreal_lem K hc hc₂ hK hν hX hxy hQ τ h_step_5902 h_step_32047 hint aux_sym_3898 heq

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {aux_sym_998 : ℝ}
  {aux_sym_7877 : AuxNs4655 w sc g c (aux_sym_1782 x y) Unit (auxDef_5664 w aux_sym_4014 x y) (aux_sym_8728 w.D (aux_sym_4014 y)) (aux_sym_4014 x) (auxDef_7490 aux_sym_4014 x y)}

theorem aux_lem_17494 (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) (hK : K.algHomNnrealDef_10 aux_sym_4014 a) (hX : AuxNs2909 fun o γ => X γ o)
    (h_step_49945 : algHomNnrealDef_12 x y hxy X a τ aux_sym_998 aux_sym_7877) {o : ℝ} (Λ : w.AuxStruct302 sc ν aux_sym_4014 a o) (X' : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 x)) (hX' : AuxNs2909 X') :
    w.AuxNs6522 sc aux_sym_7877.a (fun α => α.elim (w.algHomDef_175 1 X') fun γ => w.algHomDef_175 1 (aux_sym_7877.U γ))
      (Λ.aux_sym_283 (Function.update X x X')) := by
  exact AuxNs1308.aux_lem_17494 K hK hX h_step_49945 Λ X' hX'

open scoped Classical in
theorem of_alg_hom_nnreal_lem_26 (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) (hK : K.algHomNnrealDef_10 aux_sym_4014 a) (hX : AuxNs2909 fun o γ => X γ o)
    (h_step_49945 : algHomNnrealDef_12 x y hxy X a τ aux_sym_998 aux_sym_7877) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.AuxStruct302 sc ν aux_sym_4014 a' o') :
    w.AuxNs6522 sc (aux_sym_7877.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) aux_sym_7877.V (Λ'.aux_sym_283 X) := by
  exact AuxNs1308.of_alg_hom_nnreal_lem_26 K hK hX h_step_49945 ha' Λ'

theorem sum_eq_lem_720 (h_step_49945 : algHomNnrealDef_12 x y hxy X a τ aux_sym_998 aux_sym_7877) :
    ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.a (none, τ')) = AuxNs1686.algHomNnrealSumDef sc a x := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := h_step_49945
  simp [hA, aux_sym_6703, AuxNs1686.algHomNnrealSumDef]

theorem sum_eq_lem_869 (h_step_49945 : algHomNnrealDef_12 x y hxy X a τ aux_sym_998 aux_sym_7877) :
    ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.a (some (.inr ()), τ')) = AuxNs1686.algHomNnrealSumDef sc a y := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := h_step_49945
  simp [hA, aux_sym_6703, AuxNs1686.algHomNnrealSumDef]

theorem finset_sum_mem_lem_33 (h_step_49945 : algHomNnrealDef_12 x y hxy X a τ aux_sym_998 aux_sym_7877) :
    ∑ γ : aux_sym_1782 x y, ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.a (some (.inl γ), τ')) =
      ∑ γ ∈ (Finset.univ.erase x).erase y, AuxNs1686.algHomNnrealSumDef sc a γ := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := h_step_49945
  rw [Finset.sum_subtype ((Finset.univ.erase x).erase y) (p := fun γ => γ ≠ x ∧ γ ≠ y)
    (by intro γ; simp [and_comm])]
  · simp [hA, aux_sym_6703, AuxNs1686.algHomNnrealSumDef]
  · infer_instance

variable {lo hi : ℝ}

theorem aux_le_lem_308 (h : auxDef_6478 (g := g) a x y τ lo hi) :
    ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ := by
  obtain ⟨A, B, hA, hB, -, -, hM⟩ := h
  intro m μ
  rw [hA, hB]
  simp only [AuxNs38.aux_sym_3831]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hφ, hle, -, -⟩ := hM i
    by_cases h1 : m < (B τ).f i
    · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hle), hφ]
    · rw [if_neg h1]; exact bot_le
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hφ, -, hle', -⟩ := hM i
    by_cases h1 : m + 1 < (A τ).f i
    · rw [if_pos h1, if_pos (by omega), hφ]
    · rw [if_neg h1]; exact bot_le

theorem aux_ne_lem_172 (h : auxDef_6478 (g := g) a x y τ lo hi) : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ') := by
  obtain ⟨A, B, hA, hB, hBA, -, -⟩ := h
  intro τ' hτ'
  rw [hA, hB, hBA τ' hτ']

theorem aux_ne_zero_lem_215 (h : auxDef_6478 (g := g) a x y τ lo hi) (hT : 1 ≤ sc.T) (hlo : g.β ≤ lo) (h_step_5902 : g.β ≤ aux_sym_998)
    (h_step_32047 : aux_sym_998 ≤ lo ∨ aux_sym_998 = g.β) :
    ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ aux_sym_998 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ aux_sym_998 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ := by
  exact MeasurableMeasureNs117.aux_ne_zero_lem_215 h hT hlo h_step_5902 h_step_32047

theorem aux_lem_14274 (h_step_49945 : algHomNnrealDef_12 x y hxy X a τ aux_sym_998 aux_sym_7877) (h : auxDef_6478 (g := g) a x y τ lo hi) : aux_sym_7877.AuxNs6111 lo hi := by
  exact MeasurableMeasureNs117.aux_lem_14274 h_step_49945 h

theorem aux_sym_7876 (h_step_49945 : algHomNnrealDef_12 x y hxy X a τ aux_sym_998 aux_sym_7877) (h : auxDef_6478 (g := g) a x y τ lo hi)
    (hlo : 0 ≤ lo ∧ 0 ≤ hi) : aux_sym_7877.D₁ ≤ aux_sym_7877.aux_sym_998 * hi := by
  exact MeasurableMeasureNs117.aux_sym_7876 h_step_49945 h hlo

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624
