import Proofs.Integration.IntegralNumberFieldPlace
import Proofs.NumberField.NumberFieldPlaceValuationIff4

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

namespace AuxNs2261

theorem low {K : Type} [Field K] {μ : Valuation K ℝ≥0} {θ φ : K} {ρ : ℝ} {w : ℕ} (h_step_54337 : θ ≠ 0) (hρ : 0 < ρ)
    (h1 : (μ θ : ℝ) * ρ ≤ 1) (h2 : μ (φ / θ ^ w) ≤ 1) : (μ φ : ℝ) * ρ ^ w ≤ 1 := by
  have e : μ φ = μ (φ / θ ^ w) * μ θ ^ w := by
    rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero w h_step_54337)]
  rw [e, NNReal.coe_mul, NNReal.coe_pow, mul_assoc, ← mul_pow]
  exact mul_le_one₀ (by exact_mod_cast h2) (pow_nonneg (mul_nonneg (NNReal.coe_nonneg _) hρ.le) _)
    (pow_le_one₀ (mul_nonneg (NNReal.coe_nonneg _) hρ.le) h1)

end AuxNs2261

theorem aux_lem_15519 : AuxNs2261 := by
  intro hPL aux_sym_2575 h_step_8232 h_step_27543 hW hO F K _ _ _ _ _ _ n C X s N g ν b l W hP hgen hg aux_sym_4620 h_step_8977 hC
  obtain ⟨G, T, h1, h2⟩ := hC
  obtain ⟨P⟩ := hPL.aux_sym_5528 F
  have aux_sym_8921 : aux_sym_377 X ≤ N := by have := hP.le; omega
  refine ⟨G, fun w hw j => (h1 w (aux_sym_4620 w hw)).2 j, fun v β hA aux_sym_6589 => ?_⟩
  have h_step_35148 : ∀ x, v x = (β x : ℝ) := fun x => congrFun aux_sym_6589 x
  have h_step_54789 : v (N.factorial : aux_sym_7787) = 1 := hA.aux_eq_lem_14 h_step_8977
  have h_step_35014 : β (N.factorial : aux_sym_7787) = 1 := by
    have := h_step_54789; rw [h_step_35148] at this; exact_mod_cast this
  have hvp : v (P.p l : aux_sym_7787) < 1 := hA.aux_lt_lem_25 (P.lt l)
  have h_step_42089 : β (P.p l : aux_sym_7787) < 1 := by
    have := hvp; rw [h_step_35148] at this; exact_mod_cast this
  have hp0 : P.p l ≠ 0 := (P.prime l).ne_zero
  obtain ⟨hCA, hCB⟩ := h2 v (fun a => hA.aux_lem_507 a)
  have aux_sym_8326 : ∀ c, ∀ ρ > 0, ∀ μ, AuxNs444 β X.x c ρ μ → ∃ θ : K, θ ≠ 0 ∧ (μ θ : ℝ) * ρ ≤ 1 ∧
      (∀ w ≥ 2, ∀ j, μ (G w j / θ ^ w) ≤ 1) ∧ ({φ ∈ μ.valuationSubring | C.AuxNs243 F φ} ∉ T →
        (∀ w ≥ 2, ∀ j, ∃ a, μ (G w j / θ ^ w - algebraMap aux_sym_7787 K a) < 1) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → (μ (G 2 j) : ℝ) * ρ ^ 2 < 1) := by
    intro c ρ hρ μ hD
    obtain ⟨hL, -, hS⟩ := h_step_8232 K X s b hP.branch v β N aux_sym_6589 aux_sym_8921 c ρ hρ μ hD
    obtain ⟨θ, h_step_54337, h_step_14401, h_step_33481, h_step_24697⟩ := hCB _ hL
    have hE := μ.isEquiv_valuation_valuationSubring
    refine ⟨θ, h_step_54337, ?_, fun w hw j => h_step_33481 w hw j, fun hT => ?_⟩
    · have := (hS 1 θ).1 h_step_14401
      rwa [h_step_54789, one_pow, one_mul, pow_one] at this
    · obtain ⟨h3, h4⟩ := h_step_24697 hT
      refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
      · obtain ⟨a, ha⟩ := h3 w hw j
        exact ⟨a, hE.lt_one_iff_lt_one.2 ((ValuationSubring.mem_nonunits_iff _).1 ha)⟩
      · have := (hS 2 (G 2 j)).2 (h4 j hj)
        rwa [h_step_54789, one_pow, one_mul] at this
  refine ⟨fun w hw => ?_, fun w hw j c ρ hρ μ hD => ?_, fun i => ?_⟩
  · have aux_sym_5848 := aux_sym_4620 w hw
    rw [← aux_sym_6589]
    refine hO K X s b hP.branch v β N w _ (P.p l) (G w) aux_sym_6589 aux_sym_8921 h_step_54789 hp0 hvp (by omega)
      (((aux_sym_2575 K X).1 g w hgen hg aux_sym_5848).2 _ (h1 w aux_sym_5848).1) (h1 w aux_sym_5848).1 (fun j c ρ hρ μ hD => ?_) (hCA w aux_sym_5848)
    obtain ⟨θ, h_step_54337, h_step_37396, h_step_33481, -⟩ := aux_sym_8326 c ρ hρ μ hD
    exact AuxNs2261.low h_step_54337 hρ h_step_37396 (h_step_33481 w aux_sym_5848 j)
  · obtain ⟨θ, h_step_54337, h_step_37396, h_step_33481, -⟩ := aux_sym_8326 c ρ hρ μ hD
    exact AuxNs2261.low h_step_54337 hρ h_step_37396 (h_step_33481 w (aux_sym_4620 w hw) j)
  · have hR := h_step_27543 F K n C X s N b β (P.p l) T i hP hp0 h_step_42089
    refine ⟨hR.toFinset, fun ρ hρ h_step_3592 μ hD => ?_⟩
    have hT : {φ ∈ μ.valuationSubring | C.AuxNs243 F φ} ∉ T := fun h => h_step_3592 (hR.mem_toFinset.2 ⟨hρ, μ, hD, h⟩)
    obtain ⟨θ, h_step_54337, h_step_37396, h_step_33481, h_step_24697⟩ := aux_sym_8326 (b i) ρ hρ μ hD
    obtain ⟨h3, h4⟩ := h_step_24697 hT
    refine ⟨fun w hw j j' => ?_, h4⟩
    have aux_sym_5848 := aux_sym_4620 w hw
    obtain ⟨a, ha⟩ := h3 w aux_sym_5848 j
    obtain ⟨a', ha'⟩ := h3 w aux_sym_5848 j'
    exact hW K X s b hP.branch β N w aux_sym_8921 h_step_35014 (b i) ρ hρ μ hD θ (G w j) (G w j') a a' h_step_54337 h_step_37396
      (h_step_33481 w aux_sym_5848 j) (h_step_33481 w aux_sym_5848 j') ha ha'

end aux_sym_5167.AuxNs6225.AuxNs9
