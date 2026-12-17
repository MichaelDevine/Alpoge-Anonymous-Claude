import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.NumberField.NumberFieldMvpolyFinrank32
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq14

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.G

open NumberField IsDedekindDomain

noncomputable section

def numberFieldFinrankDef_80 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    Height.logHeight₁ x = (Module.finrank ℚ F : ℝ) * aux_decl_372 x

def ringHomDef_146 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [CharZero E] [CharZero F] (φ : E →+* F) (x : E),
    aux_decl_372 (φ x) = aux_decl_372 x

def numberFieldFinrankRingHomDef_28 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (ι : Type) [Fintype ι] (v : ι → E), v ≠ 0 →
    Height.logHeight (fun i => φ (v i)) / (Module.finrank ℚ F : ℝ) =
      Height.logHeight v / (Module.finrank ℚ E : ℝ)

theorem aux_lem_28578 : numberFieldFinrankDef_80 := number_field_finrank_eq_lem

theorem aux_lem_33105 : ringHomDef_146 := ring_hom_eq_lem_32

theorem aux_lem_7585 : numberFieldFinrankRingHomDef_28 := number_field_finrank_ne_zero_lem

def aux_sym_3975 {F : Type} [Field F] (y : Fin 5 → F) : Fin 6 → F := ![1, y 0, y 1, y 2, y 3, y 4]

def numberFieldDef_183 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F),
    Height.logHeight (Core.aux_sym_3542 y q) ≤ Height.logHeight (aux_sym_3975 y) + Height.logHeight (aux_sym_3975 q)

def logDef_9 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : F),
    aux_decl_372 (1 - x) ≤ aux_decl_372 x + Real.log 2 ∧ aux_decl_372 x⁻¹ = aux_decl_372 x

def numberFieldIdealPrimeDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    (∀ x : F, Core.numberFieldDef_19 w x = 1 ↔ w.valuation F x = 1) ∧
    (∀ x : F, Core.numberFieldDef_19 w x ≤ 1 ↔ w.valuation F x ≤ 1) ∧
    (∀ x : F, Core.numberFieldDef_19 w x < 1 → Core.numberFieldDef_19 w x ≤ (Ideal.absNorm w.asIdeal : ℝ)⁻¹) ∧
    (∀ m : ℤ, Core.numberFieldDef_19 w (m : F) ≤ 1 ∧ ((m : 𝓞 F) ∈ w.asIdeal ↔ Core.numberFieldDef_19 w (m : F) < 1)) ∧
    (∀ p : ℕ, p.Prime → (p : 𝓞 F) ∈ w.asIdeal →
      (p : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) ∧ ∀ m : ℤ, ((m : 𝓞 F) ∈ w.asIdeal ↔ (p : ℤ) ∣ m)) ∧
    ∃ O : ValuationSubring F, ∀ x : F,
      (O.valuation x ≤ 1 ↔ Core.numberFieldDef_19 w x ≤ 1) ∧ (O.valuation x = 1 ↔ Core.numberFieldDef_19 w x = 1)

def numberFieldPlaceDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ aux_sym_6313 : HeightOneSpectrum (𝓞 F) → FinitePlace F, Function.Injective aux_sym_6313 ∧
      ∀ (w : HeightOneSpectrum (𝓞 F)) (x : F), aux_sym_6313 w x = Core.numberFieldDef_19 w x

def AuxNs632 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)), ∃ (aux_sym_6643 : HeightOneSpectrum (𝓞 E)) (c : ℕ), 0 < c ∧
      ∀ x : E, Core.numberFieldDef_19 w (φ x) = Core.numberFieldDef_19 aux_sym_6643 x ^ c

def AuxNs6258 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (v : HeightOneSpectrum (𝓞 E)), ∃ (w : HeightOneSpectrum (𝓞 F)) (c : ℕ), 0 < c ∧
      ∀ x : E, Core.numberFieldDef_19 w (φ x) = Core.numberFieldDef_19 v x ^ c

def numberFieldIdealRingHomDef_3 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F)) (c : ℕ), 0 < c →
    (∀ x : E, Core.numberFieldDef_19 w (φ x) = Core.numberFieldDef_19 v x ^ c) →
    ∃ (va : AddValuation E (WithTop ℤ)) (aux_sym_4203 : AddValuation F (WithTop ℤ)) (e : ℕ), 0 < e ∧
      (∀ x : E, aux_sym_4203 (φ x) = e • va x) ∧
      (∀ (x : E) (k : ℤ), va x = (k : WithTop ℤ) →
        Core.numberFieldDef_19 v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k)) ∧
      (∀ (x : F) (k : ℤ), aux_sym_4203 x = (k : WithTop ℤ) →
        Core.numberFieldDef_19 w x = (Ideal.absNorm w.asIdeal : ℝ) ^ (-k))

def numberFieldFinrankIdealDef_16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), 0 < m →
    ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, (m : 𝓞 F) ∈ w.asIdeal) →
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * Real.log m

def numberFieldFinrankIdealDef_23 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    0 ≤ numberFieldFinrankLogDef_59 F t ∧ ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w, w ∈ S ↔ (w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1)) ∧
      numberFieldFinrankLogDef_59 F t = (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ)) / (Module.finrank ℚ F : ℝ)

def numberFieldFinrankRingHomDef_30 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F) (t : E),
    t ≠ 0 → t ≠ 1 →
    (Module.finrank ℚ E : ℝ) * numberFieldFinrankLogDef_59 E t ≤ (Module.finrank ℚ F : ℝ) * numberFieldFinrankLogDef_59 F (φ t)

def numberFieldRingHomDef_13 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) (aux_sym_6643 : HeightOneSpectrum (𝓞 E)) (c : ℕ), 0 < c →
    (∀ x : E, Core.numberFieldDef_19 w (φ x) = Core.numberFieldDef_19 aux_sym_6643 x ^ c) →
    ∀ (y q : Fin 5 → E) (T : ℕ), Core.AuxNs272 w (fun i => φ (y i)) (fun i => φ (q i)) T →
      Core.AuxNs272 aux_sym_6643 y q T

def numberFieldRingHomDef_11 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (y : Fin 5 → E) (M : ℕ),
    (aux_sym_8606 (fun i => φ (y i)) ↔ aux_sym_8606 y) ∧ (Core.AuxNs3273 (fun i => φ (y i)) M ↔ Core.AuxNs3273 y M)

def aux_sym_5196 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (t : F), t ≠ 0 → t ≠ 1 →
    aux_decl_372 (256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2)) ≤ 6 * aux_decl_372 t + Real.log 6912

end

end aux_sym_8266.G
