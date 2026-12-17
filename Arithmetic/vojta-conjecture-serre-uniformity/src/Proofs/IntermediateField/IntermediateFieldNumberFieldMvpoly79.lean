module
public import Proofs.NumberField.NumberFieldMvpolyFinrank89
public import Proofs.General.AuxLemmas160

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 NumberField MvPolynomial Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs890 aux_sym_5167.aux_sym_6159

def auxDef_7394 (g : ℕ) : ℕ := aux_sym_8097 8 (10 ^ 25 * (g + 1) ^ 2)

def auxDef_6666 (g : ℕ) : ℕ := aux_sym_8097 8 (10 ^ 27 * (g + 1) ^ 4)

def logDef_58 (B d : ℕ) (L : ℝ) : ℝ := B * (L / d + (1 + Real.log d) ^ B)

def intermediateFieldNumberFieldFinrankDef_44 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVarietyInternal k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.auxDef_212),
    let w := aux_sym_2772 V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, aux_sym_9536 g t (w o)) →
      (∀ i, AuxNs6360 g w (f i)) → BigDivisorialInternal k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.aux_decl_954 x → x b ≠ 0 →
        (aux_sym_6190 (e g (finrank ℚ F)) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def auxDef_14136 : Prop := aux_sym_5681 (fun g _ => auxDef_7394 g) fun g _ d L => logDef_58 (auxDef_7394 g) d L
def auxDef_11827 : Prop := numberFieldFinrankLogDef_42 (fun _ P m f => ∀ i, aevalDef_11 P m 0 (f i)) auxDef_7394
  (fun g _ => auxDef_7394 g) fun g d L => logDef_58 (auxDef_7394 g) d L
def auxDef_8248 : Prop :=
  intermediateFieldNumberFieldFinrankDef_44 (fun g _ => auxDef_6666 g) fun g d L => logDef_58 (auxDef_6666 g) d L
def auxDef_10963 : Prop := aux_sym_6159.auxDef_9033 auxDef_7394
def auxDef_8436 : Prop := aux_sym_6159.auxDef_9059 auxDef_7394
def auxDef_1390 : Prop :=
  intermediateFieldNumberFieldFinrankDef_44 (auxDef_4561 auxDef_6666) fun g d L => auxDef_6666 g * (L / d) + auxDef_6666 (g + d)

end aux_sym_5167.AuxNs5494
