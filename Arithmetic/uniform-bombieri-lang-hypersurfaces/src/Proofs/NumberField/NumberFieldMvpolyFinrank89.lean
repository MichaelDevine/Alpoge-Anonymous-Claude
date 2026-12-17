module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler3

@[expose] public section

namespace aux_sym_5167.aux_sym_6159
def auxDef_13708 : ℕ → ℕ := V.aux_sym_7037.aux_sym_1727^[3] V.AuxNs1934.auxDef_13708
def auxDef_10187 : ℕ → ℕ := V.aux_sym_7037.aux_sym_1727^[3] V.AuxNs1934.auxDef_12757
end aux_sym_5167.aux_sym_6159

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs890

def aevalDef_11 (P : Pair) (m k : ℕ) (f : P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), mvpolyAlgHomAevalDef_18 ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
    ∃ u : Fin P.n → P.K, P.aux_sym_10671 u ≠ 0 ∧ f / (P.x b ^ k * P.aux_sym_10671 u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)

def aux_sym_5681 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), auxDef_12992 g P T m k f →
    (∀ i, aevalDef_11 P m k (f i)) → (∀ i, aux_sym_388 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y →
      aux_sym_6190 (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.logSumDef_13 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def auxDef_5776 : Prop := aux_sym_5681 (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def auxDef_9033 : Prop := aux_sym_5681 (auxDef_4561 G) fun g m d L => m * (L / d) + G (g + d)
def auxDef_13057 : Prop :=
  numberFieldFinrankLogDef_42 (fun _ P m f => ∀ i, aevalDef_11 P m 0 (f i)) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def auxDef_9059 : Prop :=
  numberFieldFinrankLogDef_42 (fun _ P m f => ∀ i, aevalDef_11 P m 0 (f i)) G (auxDef_4561 G) fun g d L => G g * (L / d) + G (g + d)

def AuxNs3439 : Prop :=
  (Computable auxDef_13708 ∧ auxDef_5776 auxDef_13708 ∧ auxDef_13057 auxDef_13708 ∧ aux_sym_956.auxDef_7548 auxDef_13708) ∧
    Computable auxDef_10187 ∧ auxDef_9033 auxDef_10187 ∧ auxDef_9059 auxDef_10187

end aux_sym_5167.aux_sym_6159
