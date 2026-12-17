module
public import Proofs.Galois.GaloisNumberFieldAlgHom37

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6897
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014)

private theorem aux_le_lem_3916 (A : aux_sym_1797 → Prop) : 0 ≤ aux_sym_297 A := measureReal_nonneg

theorem zmod_of_alg_hom_option_lem (P : Nat.Primes) (n : ℕ) {ε δ : ℝ} (v : ℤ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : w.algHomZmodDef_5 P n ε E aux_sym_7877.V)
    (hδ : aux_sym_297 (fun o => w.algHomDef_175 1 (aux_sym_3073 aux_sym_7877 v) o ≠ w.algHomDef_175 1 aux_sym_7877.X o + (v : 𝓞 L) * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) ≤ δ) :
    w.algHomZmodDef_5 P n (2 * ε + δ) (algHomZmodOptionDef aux_sym_7877 E (v : ZMod ((P : ℕ) ^ n))) fun α => w.algHomDef_175 1 (aux_sym_8101 aux_sym_7877 v α) := by
  set s : ZMod ((P : ℕ) ^ n) := (v : ZMod ((P : ℕ) ^ n)) with hs
  let e : (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f i => Option.elim i.1 (f i + s * f (some (.inr aux_sym_7877.j), i.2)) fun _ => f i
      invFun := fun f i => Option.elim i.1 (f i - s * f (some (.inr aux_sym_7877.j), i.2)) fun _ => f i
      left_inv := by
        intro f
        funext i
        rcases i with ⟨_ | γ, τ'⟩ <;> simp
      right_inv := by
        intro f
        funext i
        rcases i with ⟨_ | γ, τ'⟩ <;> simp }
  refine ⟨?_, ?_⟩
  · convert aux_sym_1069.aux_lem_17925 hE.1 e
    all_goals first | rfl | (classical exact inferInstance)
  · rintro (_ | γ) τ'
    · have hA := hE.2 none τ'
      have hB := hE.2 (some (.inr aux_sym_7877.j)) τ'
      have hsub : ∀ o, algHomZmodOptionDef aux_sym_7877 E s (none, τ') o ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (aux_sym_8101 aux_sym_7877 v none) o) →
          (E (none, τ') o ≠ w.aux_sym_3555 P n (τ' • aux_sym_7877.V none o) ∨
            E (some (.inr aux_sym_7877.j), τ') o ≠ w.aux_sym_3555 P n (τ' • aux_sym_7877.V (some (.inr aux_sym_7877.j)) o)) ∨
          w.algHomDef_175 1 (aux_sym_3073 aux_sym_7877 v) o ≠ w.algHomDef_175 1 aux_sym_7877.X o + (v : 𝓞 L) * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o := by
        intro o h
        by_contra hc
        push_neg at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply h
        show E (none, τ') o + s * E (some (.inr aux_sym_7877.j), τ') o = w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (aux_sym_3073 aux_sym_7877 v) o)
        have aux_sym_6589 : τ' • ((v : 𝓞 L)) = (v : 𝓞 L) := by
          first
            | (rw [← zsmul_one, smul_comm, smul_one])
            | simp
        rw [h3, h1, h2, smul_add, smul_mul', map_add, aux_sym_6589]
        congr 1
        rw [hs, ← zsmul_eq_mul, ← map_zsmul, zsmul_eq_mul]
        rfl
      have h_step_4308 : 0 ≤ ε := le_trans (aux_le_lem_3916 _) hA
      calc aux_sym_297 (fun o => algHomZmodOptionDef aux_sym_7877 E s (none, τ') o ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (aux_sym_8101 aux_sym_7877 v none) o))
          ≤ aux_sym_297 (fun o => (E (none, τ') o ≠ w.aux_sym_3555 P n (τ' • aux_sym_7877.V none o) ∨
              E (some (.inr aux_sym_7877.j), τ') o ≠ w.aux_sym_3555 P n (τ' • aux_sym_7877.V (some (.inr aux_sym_7877.j)) o)) ∨
              w.algHomDef_175 1 (aux_sym_3073 aux_sym_7877 v) o ≠ w.algHomDef_175 1 aux_sym_7877.X o + (v : 𝓞 L) * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) :=
            measureReal_mono (fun o h => hsub o h)
        _ ≤ aux_sym_297 (fun o => E (none, τ') o ≠ w.aux_sym_3555 P n (τ' • aux_sym_7877.V none o)) +
              aux_sym_297 (fun o => E (some (.inr aux_sym_7877.j), τ') o ≠ w.aux_sym_3555 P n (τ' • aux_sym_7877.V (some (.inr aux_sym_7877.j)) o)) +
              aux_sym_297 (fun o => w.algHomDef_175 1 (aux_sym_3073 aux_sym_7877 v) o ≠ w.algHomDef_175 1 aux_sym_7877.X o + (v : 𝓞 L) * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) := by
            refine le_trans (measureReal_union_le _ _) ?_
            exact add_le_add (measureReal_union_le _ _) le_rfl
        _ ≤ 2 * ε + δ := by linarith
    · have hA := hE.2 (some γ) τ'
      have aux_sym_6035 : 0 ≤ δ := le_trans (aux_le_lem_3916 _) hδ
      have h_step_4308 : 0 ≤ ε := le_trans (aux_le_lem_3916 _) hA
      have heq : (fun o => algHomZmodOptionDef aux_sym_7877 E s (some γ, τ') o ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (aux_sym_8101 aux_sym_7877 v (some γ)) o)) =
          fun o => E (some γ, τ') o ≠ w.aux_sym_3555 P n (τ' • aux_sym_7877.V (some γ) o) := rfl
      rw [heq]
      linarith

end aux_sym_9833.Field.AuxNs305.AuxNs6897
