module
public import Proofs.NumberField.NumberFieldDerivationKaehler
public import Proofs.NumberField.NumberFieldPlaceMvpoly90

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956
def auxDef_13537 : ℕ → ℕ := aux_sym_7037.aux_sym_1727 AuxNs890.auxDef_9936
end aux_sym_5167.V.aux_sym_956

noncomputable section
namespace aux_sym_5167.V.aux_sym_956
open NumberField Module MvPolynomial aux_sym_5167.V.aux_sym_7037

def aux_sym_2772 {k : Type} [Field k] (V : ProjVarietyInternal k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.auxDef_212 := fun o => o.elim (algebraMap k _ θ) fun i =>
  ⟨V.aux_sym_271 i / V.aux_sym_271 b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

def auxDef_389 {k K : Type} [Field k] [Field K] [Algebra k K] (Y : AuxNs400 k K) (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriFormInternal k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_2 k n t : PluriFormInternal k K n m)
  IndependentRatios2 k n m ω ∧ ∀ i c (q : PrimeSpectrum (Y.aux_sym_7565 c)), auxDef_11757 k n m (Y.aux_sym_5398 c q) (ω i)

def intermediateFieldNumberFieldFinrankDef_32 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVarietyInternal k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (Y : AuxNs400 k V.auxDef_212) (f : Fin (n + 1) → V.auxDef_212),
    let w := aux_sym_2772 V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + Y.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, aux_sym_9536 g t (w o)) →
      (∀ j, AuxNs6360 g w (Y.x j)) → (∀ i, AuxNs6360 g w (f i)) → auxDef_389 Y m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.aux_decl_954 x → x b ≠ 0 →
        (aux_sym_6190 (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def auxDef_3137 : Prop := numberFieldDef_217 → derivationDef_58 → numberFieldDerivationMatrixDef_2 → matrixDetSumDef_7 →
  ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → Field.aevalDef_24 G → numberFieldSumDef_3 G → AuxNs890.auxDef_7548 G →
    intermediateFieldNumberFieldFinrankDef_32 G'
def auxDef_3424 : Prop := ∀ G, intermediateFieldNumberFieldFinrankDef_32 G → numberFieldDef_83

def computableDef_79 : Prop := Computable auxDef_13537 ∧ intermediateFieldNumberFieldFinrankDef_32 auxDef_13537

end aux_sym_5167.V.aux_sym_956
