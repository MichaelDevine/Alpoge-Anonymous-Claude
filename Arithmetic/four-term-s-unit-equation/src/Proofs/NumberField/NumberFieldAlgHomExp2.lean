import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace100

noncomputable section
namespace aux_sym_5167.aux_sym_6426.Field
open NumberField IsDedekindDomain AuxNs1900

def auxDef_2810 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (c : Fin 4 → F),
  S.Finite → {s : Fin 4 → F | auxDef_210 s ∧ ∃ (x : Fin 4 → F) (n : Fin 4 → ℕ), (∃ i, n i ≠ 8) ∧
    (∀ i, 7 ≤ n i ∧ s i = c i * x i ^ n i / (c 0 * x 0 ^ n 0)) ∧
    ∀ v ∉ S, (Finset.univ.sup fun i => v.valuation F (x i)) = 1}.Finite
def numberFieldAlgHomExpDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (i : Fin 4),
  S.Finite → {s : Fin 4 → F | s 0 = 1 ∧ auxDef_210 s ∧ (auxDef_8992 fun j => algebraMap F (AlgebraicClosure F) (s j)) ∧
    ∀ v ∉ S, v.valuation F (s i) ≠ WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)}.Finite

def auxDef_4692 : Prop := ∀ A, polyCoeffDef_18 A → numberFieldAlgHomExpDef_2
def auxDef_8024 : Prop := ∀ e C G G' A, AuxNs239 e C G G' A → numberFieldAlgHomExpDef_2 → auxDef_2810

end aux_sym_5167.aux_sym_6426.Field
