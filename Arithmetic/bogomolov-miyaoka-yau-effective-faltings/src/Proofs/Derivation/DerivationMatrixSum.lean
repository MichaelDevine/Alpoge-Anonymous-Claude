module
public import Proofs.NumberField.NumberFieldDerivationAlgHom
import Proofs.Valuation.ValuationDerivationMatrixEq5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs1800

open aux_sym_5167.V aux_sym_5167.V.AuxNs289 aux_sym_5167.V.AuxNs1934

private def derivationDef_110 {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M) (τ : Fin s → M)
    (b : Fin s) : Derivation ℚ M M :=
  ∑ a, ((Matrix.of fun a i => D a (τ i) / τ i).adjugate b a / aux_sym_7846 D τ) • D a

private theorem eq_of_derivation_lem_642 {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M)
    (τ : Fin s → M) (b : Fin s) (f : M) : derivationDef_110 D τ b f / f = derivationDef_7 D τ b f :=
  matrix_sum_of_derivation_lem D τ b f

private theorem iff_of_derivation_lem_13 {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) {s : ℕ}
    (D : Fin s → Derivation ℚ M M) (τ : Fin s → M) (b : Fin s) (f : M) :
    auxDef_5839 O strict (derivationDef_7 D τ b f) f ↔ auxDef_5298 O strict (derivationDef_110 D τ b) f := by
  unfold auxDef_5839 auxDef_5298
  rw [eq_of_derivation_lem_642]

theorem aux_lem_2353 : AuxNs5227 := by
  intro G hG E _ O g s γ _ c D τ b hq hc _ strict hf x hx hxs
  have h := hG E O g γ c hq hc strict (derivationDef_110 D τ b)
    (fun f hf' aux_sym_6822 => (iff_of_derivation_lem_13 O strict D τ b f).1 (hf f hf' aux_sym_6822)) x hx hxs
  exact (iff_of_derivation_lem_13 O strict D τ b x).2 h

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs1800
