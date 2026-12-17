module
public import Proofs.WittVector.WittNumberFieldMvpoly18

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open aux_sym_5167.V (aux_sym_636)

def numberFieldMvpolyMatrixDef_2 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (k d a E : ℕ)
  (μ : Type) [Fintype μ] [DecidableEq μ] (mon : μ → σ →₀ ℕ) (r : ℝ), 0 < r → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ), 0 < ρ → ρ ≤ 1 →
  AuxNs6790 den num k ρ J c z τ M →
  (∀ b : μ → 𝓞 F, (∀ i, aux_sym_2211 (b i) ≤ r * J) → ∑ i, b i * (mon i).prod (fun j m => z (.inl (e j)) ^ m) = 0 → b = 0) →
  ∃ (x : auxDef_117 α β μ → 𝓞 F) (w : ℕ), (∀ l, x (.inl l) = z l) ∧
    (∀ q, eval x (mvpolyDef_41 (specialize c den) (fun l => specialize c (num l)) e u a E mon q) = 0) ∧
    x (.inr (.inl 1)) = x (.inr (.inl 0)) * aux_sym_636 c (z ∘ .inl) den ∧
    x (.inr (.inl 2)) = z (.inl u) ^ a * x (.inr (.inl 1)) ^ E ∧ x (.inr (.inl 3)) = w ∧ 0 < w ∧
    x (.inr (.inl 0)) ≠ 0 ∧ (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det ≠ 0 ∧
    (∀ l, aux_sym_2211 (x l) ≤ C * J) ∧ Real.log w ≤ (r + C) * J ∧
    (∀ b j, aux_sym_2211 (x (.inr (.inr (.inr (b, j, true))))) ≤ Real.log w - r * J / 2 + C * aux_sym_7133 F) ∧
    d * aux_sym_2211 (x (.inr (.inl 1))) ≤ aux_sym_17 (Algebra.norm ℤ (x (.inr (.inl 1)))) + C * aux_sym_7133 F ∧
    aux_sym_2211 (x (.inr (.inl 1)) * aux_sym_636 c (z ∘ .inl) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det) ≤ C * J ∧
    ∀ q, ((mvpolyDef_41 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree : ℝ) ≤ C ∧
      ∀ m, aux_sym_2211 ((mvpolyDef_41 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).coeff m) ≤ C * ρ * J

def auxDef_7225 : Prop :=
  numberFieldPlaceDef_4 → numberFieldMatrixDetDef_20 → numberFieldMvpolyCoeffDef_6 → numberFieldDef_130 → mvpolyRingHomEvalDef → numberFieldMvpolyMatrixDef_2

def auxDef_2977 : Prop := numberFieldPlaceDef_4 → wittNumberFieldMvpolyDef_10 → wittNumberFieldMvpolyDef_14 → numberFieldMvpolyCoeffDef_6 →
  numberFieldMvpolyMatrixDef_2 → AuxNs6316 → AuxNs1683 → wittNumberFieldRingHomDef → mvpolyRingHomEvalDef → AuxNs5867

theorem of_coeff_lem_19 (form : AuxNs6316) (coeff : wittNumberFieldRingHomDef) (h_step_19395 : mvpolyRingHomDef_7)
    (aux_sym_3944 : auxDef_7505) (h_step_7141 : mvpolyRingHomEvalDef) (aux_sym_5221 : AuxNs1683)
    (aux_sym_814 : auxDef_11368) (point : auxDef_7225) (parts : auxDef_2977) : auxDef_9093 :=
  fun aux_sym_8186 wide algebra short bound aux_sym_4647 =>
    parts aux_sym_8186 wide (aux_sym_814 algebra coeff h_step_19395 h_step_7141) bound
      (point aux_sym_8186 short bound (aux_sym_3944 aux_sym_8186 aux_sym_4647) h_step_7141) form aux_sym_5221 coeff h_step_7141

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
