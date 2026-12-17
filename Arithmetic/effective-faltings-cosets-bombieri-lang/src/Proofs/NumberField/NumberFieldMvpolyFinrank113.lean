import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly117
import Proofs.NumberField.NumberFieldPlaceMvpoly35
import Proofs.NumberField.NumberFieldMvpolyMatrix89

namespace aux_sym_5167.AuxNs890
def auxDef_10445 (g : ℕ) : ℕ := ack 12 (g + 5)
def auxDef_9473 (n : ℕ) : ℕ := n * AuxNs409.AuxNs336 auxDef_10445 n
def auxDef_12185 (n d : ℕ) : ℕ := n * AuxNs409.lift auxDef_10445 (fun g d => auxDef_10445 (g + d)) n d
end aux_sym_5167.AuxNs890

noncomputable section
namespace aux_sym_5167.AuxNs890
open NumberField Height MvPolynomial Module AuxNs3151

def numberFieldMvpolyFinrankDef_99 (c : ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) (𝒟 : Set ℕ) : Prop :=
  ∀ (n r : ℕ) (k ι : Type) [Field k] [NumberField k] [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (g : MvPolynomial (Fin (r + 1)) k) (s : AuxNs134 ρ), s.mvpolyAevalDef_60 g → Fintype.card ι ≤ n → r + 1 ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → 2 * s.m + s.M ≤ n →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), finrank ℚ F ∈ 𝒟 →
      (∀ i, aeval z (ρ i) = 0) → aeval z g ≠ 0 →
        logHeight z ≤ A n * (finrank k F * (AuxNs409.aux_decl_970 ρ + c * AuxNs409.aux_decl_970 fun p : Fin s.N × Fin (r + 1) =>
          s.σ p.1 p.2) + finrank ℚ F) + B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def AuxNs2633 : Prop := ∀ aux_sym_889 𝒟 A B C,
  (AuxNs409.numberFieldMvpolyFinrankDef_98 aux_sym_889 𝒟 A B C → numberFieldMvpolyFinrankDef_99 1 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟) ∧
  (IntermediateFieldNumberFieldNs46.AuxNs203 aux_sym_889 𝒟 A B C → numberFieldMvpolyFinrankDef_99 0 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟)
def auxDef_7031 : Prop := ∀ c A B C, numberFieldMvpolyFinrankDef_99 c A B C Set.univ → numberFieldMvpolyEvalDef_6

def computableDef_62 : Prop := Computable auxDef_9473 ∧ Computable₂ auxDef_12185 ∧
  numberFieldMvpolyFinrankDef_99 1 auxDef_9473 auxDef_12185 auxDef_12185 Set.univ

theorem aux_lem_23275 (of : AuxNs2633) (named : AuxNs409.AuxNs3439) (bound : AuxNs409.AuxNs6847)
    (h : AuxNs2565.AuxNs2475 auxDef_10445 fun g d => auxDef_10445 (g + d)) :
    numberFieldMvpolyFinrankDef_99 1 auxDef_9473 auxDef_12185 auxDef_12185 Set.univ :=
  (of _ _ _ _ _).1 (named _ _ _ _ _ (bound _ _ h)).1

end aux_sym_5167.AuxNs890
