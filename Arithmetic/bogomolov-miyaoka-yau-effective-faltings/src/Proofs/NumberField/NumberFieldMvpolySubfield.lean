import Proofs.NumberField.NumberFieldPlaceMvpolyDefs4
import Proofs.NumberField.NumberFieldFinrankLog24
import Proofs.MvPolynomial.MvpolyPolyMatrix67

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 NumberField MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs890 aux_sym_5167.aux_sym_6159 Real

def aux_sym_1741 (a b : ℕ) : ℕ := (b + 2) ^ 2 ^ (10 ^ 5 * (a + 1))
def depth (g : ℕ) : ℕ := aux_sym_8097 2 (10 ^ 24 * (g + 2) ^ 2)
def aux_sym_6365 (g : ℕ) : ℕ := size (depth g + aux_sym_4185 (g + 1) 2)
def aux_decl_297 (g : ℕ) : ℕ := 2 ^ (aux_sym_6365 g + 1)
def auxDef_5695 (g : ℕ) : ℕ+ := aux_sym_7170 1 (size (aux_decl_297 g + aux_sym_4185 (aux_decl_297 g) 4))
def aux_sym_6064 (g : ℕ) : ℕ := aux_sym_8097 3 (10 ^ 15 * (auxDef_5015 (AuxNs391.aux_sym_6031 0)^[9] (g + 1) (aux_sym_6365 g) + 1) ^ 5)

def auxDef_9468 : Prop := AuxNs32.AuxNs2804 fun g => (g + 2) ^ 200
def auxDef_10976 : Prop := ∀ (a : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K),
  IsTranscendenceBasis ℚ z → n ≤ a → matrix_det_aux a (aux_sym_1741 a) z
def auxDef_7839 : Prop := ∀ a i, 0 < i → AuxNs5212 a (aux_sym_1741 a)^[i]
def AuxNs2200 : Prop := ∀ g, let G := (aux_sym_1741 (g + 1))^[99 ^ 9 * (2 * (g + 1) + 1)]
  G^[(2 * G (G g) + 1) * G g] g ≤ size (depth g)
def AuxNs903 : Prop := ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] (x : ι → K) (y : ι → F),
  gen x = ⊤ → AuxNs3351 x y → ∃ z : AuxStruct13 K F, (∀ b, x b ∈ z.A) ∧ z.val ∘ x = y ∧ AuxNs1934.AuxNs245 z ∧
    Subfield.closure (z.A : Set K) = ⊤
def auxDef_4937 : Prop := ∀ e err, numberFieldFinrankLogDef_77 e err → auxDef_11488 (fun g => size (depth g)) auxDef_5695
  (fun g d => e (g + 1) (aux_sym_6365 g) d + size (aux_decl_297 g + 1)) fun g => err (g + 1) (aux_sym_6365 g)
def AuxNs6786 : Prop := ∀ g d, let c := size (depth g) * (size (aux_decl_297 g + 1) + Nat.log 2 (auxDef_5695 g) + 3)
  c * aux_sym_6064 g ≤ auxDef_7394 g ∧ c * auxDef_2572 (g + 1 + d) (aux_sym_6365 g) ≤ auxDef_7394 (g + d) ∧
    4 * g + 2 ≤ size (depth g) ∧ auxDef_7394 ((g + 2) ^ 2) ≤ auxDef_6666 g

def auxDef_5645 : Prop := AuxNs32.AuxNs2829 → AuxNs32.mvpolyPolyAevalDef_19 → AuxNs32.mvpolyMatrixCardDef_7 → AuxNs32.AuxNs3550 →
  AuxNs32.AuxNs3825 → auxDef_9468
def AuxNs1829 : Prop := cardAevalDef → auxDef_10976
def auxDef_9493 : Prop := AuxNs391.auxDef_8382 → auxDef_9468 → auxDef_10976 → AuxNs5666.AuxNs1919 (AuxNs391.aux_sym_6031 0)^[9] →
  numberFieldSumDef_3 (AuxNs391.aux_sym_6031 0)^[9] → auxDef_7839
def AuxNs1088 : Prop := AuxNs391.auxDef_8382 → AuxNs6786
def AuxNs2222 : Prop := derivationMvpolyLogDef → intermediateFieldDef_73 → AuxNs1303.auxDef_11788 → AuxNs5494.auxDef_3752 → AuxNs903 →
  auxDef_4937
def AuxNs690 : Prop := AuxNs6786 →
  let e := fun g _ : ℕ => aux_sym_6064 g + size (aux_decl_297 g + 1)
  let err := fun (g d : ℕ) (L : ℝ) => aux_sym_6064 g * (d * (1 + log d) ^ aux_sym_6064 g + L) + d
  ((aux_sym_5681 e fun g m d L => m * err g d L / d + (4 * g + 2) * log (auxDef_5695 g : ℕ) + 1) → auxDef_14136) ∧
    ((numberFieldFinrankLogDef_42 (fun _ P m f => ∀ i, aevalDef_11 P m 0 (f i)) (fun g => size (depth g)) e
      fun g d L => size (depth g) * (err g d L / d + log (auxDef_5695 g : ℕ) + 1)) → auxDef_11827) ∧
    ((intermediateFieldNumberFieldFinrankDef_44 (fun g _ => auxDef_7394 ((g + 2) ^ 2)) fun g d L => logDef_58 (auxDef_7394 ((g + 2) ^ 2)) d L) →
      auxDef_8248)
def AuxNs4687 : Prop := AuxNs6786 →
  let e := fun g d : ℕ => auxDef_2572 (g + 1 + d) (aux_sym_6365 g) + size (aux_decl_297 g + 1)
  let err := fun (g d : ℕ) (L : ℝ) => L + auxDef_2572 (g + 1 + d) (aux_sym_6365 g)
  ((aux_sym_5681 e fun g m d L => m * err g d L / d + (4 * g + 2) * log (auxDef_5695 g : ℕ) + 1) → auxDef_10963) ∧
    ((numberFieldFinrankLogDef_42 (fun _ P m f => ∀ i, aevalDef_11 P m 0 (f i)) (fun g => size (depth g)) e
      fun g d L => size (depth g) * (err g d L / d + log (auxDef_5695 g : ℕ) + 1)) → auxDef_8436) ∧
    ((intermediateFieldNumberFieldFinrankDef_44 (fun g => auxDef_4561 auxDef_7394 ((g + 2) ^ 2)) fun g d L =>
      auxDef_7394 ((g + 2) ^ 2) * (L / d) + auxDef_7394 ((g + 2) ^ 2 + d)) → auxDef_1390)

end aux_sym_5167.AuxNs5494
