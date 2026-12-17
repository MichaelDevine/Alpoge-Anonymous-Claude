module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly79
public import Proofs.Sheaf.SheafNumberFieldKaehler

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs1827
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.aux_sym_6159 aux_sym_5167.AuxNs5494

def auxDef_1536 : Prop := auxDef_12152 auxDef_6666

def logDef_140 : Prop := sheafNumberFieldFinrankDef_5 (fun g _ => auxDef_6666 g) fun g r L _ =>
  auxDef_6666 g * (L / r + (1 + Real.log (g * r)) ^ auxDef_6666 g)

def auxDef_5204 (g : ℕ) : ℕ := 2 ^ (3 * (g + 2) ^ 3)

def AuxNs2737 : Prop := ∀ (g : ℕ) (K τ : Type) [Field K] [CharZero K] (t : τ → K) (θ : K), AlgebraicIndependent ℚ t →
  IsAlgebraic ℚ θ → aux_sym_9536 g t θ → aux_sym_6190 g fun _ : Unit => θ

def AuxNs570 : Prop := ∀ (g : ℕ) (K F : Type) [Field K] [CharZero K] [Field F] (n s : ℕ) (x : Fin s → K)
  (T : Fin n → Fin s) (p : MvPolynomial (Fin s) ℤ) (y : Fin s → F), s ≤ g → gen x = ⊤ → AlgebraicIndependent ℚ (x ∘ T) →
  (∀ b, aux_sym_9536 g (x ∘ T) (x b)) → aux_sym_388 g p → aeval x p ≠ 0 → AuxNs3351 x y → aeval y p = 0 →
    aux_sym_6190 (aux_sym_8097 2 (10 ^ 6 * (g + 1))) (y ∘ T)

def auxDef_3604 : Prop := intermediateFieldNumberFieldFinrankDef_41 auxDef_5204
def auxDef_3159 : Prop := ∀ G, intermediateFieldNumberFieldFinrankDef_41 G → sheafNumberFieldMvpolyDef_4 fun g => g * G g
def AuxNs6192 : Prop := numberFieldDerivationLinearMapDef → sheafNumberFieldMvpolyDef_5 → sheafNumberFieldLinearMapDef →
  (∀ (P : Pair) (k : ℕ) (f : P.K), P.prodDef_20 1 k f → aevalDef_11 P 1 k f) → AuxNs2737 → AuxNs570 →
  auxDef_3604 → (sheafNumberFieldMvpolyDef_4 fun g => g * auxDef_5204 g) →
    (auxDef_10963 → auxDef_1536) ∧ (auxDef_14136 → logDef_140)

end aux_sym_5167.AuxNs1827
