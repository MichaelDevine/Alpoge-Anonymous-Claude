module
public import Proofs.NumberField.NumberFieldPlaceFinrank9

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1866

open NumberField IsDedekindDomain Real Module aux_sym_4157 Height

open scoped Classical

def numberFieldDef_108 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F), x ≠ 0 →
    (v.valuation F x ≤ 1 ↔ 0 ≤ aux_sym_7900 v x) ∧ (v.valuation F x = 1 ↔ aux_sym_7900 v x = 0) ∧
      (v.valuation F x < 1 ↔ 0 < aux_sym_7900 v x)

def auxDef_6758 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F), x ≠ 0 → y ≠ 0 →
    aux_sym_7900 v (x * y) = aux_sym_7900 v x + aux_sym_7900 v y

def numberFieldDef_18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F), x ≠ 0 → y ≠ 0 →
    x ≠ y → min (aux_sym_7900 v x) (aux_sym_7900 v y) ≤ aux_sym_7900 v (x - y) ∧
      (aux_sym_7900 v x ≠ aux_sym_7900 v y → aux_sym_7900 v (x - y) = min (aux_sym_7900 v x) (aux_sym_7900 v y))

def weierstrassNumberFieldDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    AuxNs5239 v W → v.valuation F W.c₄ ≤ 1 ∧ v.valuation F W.c₆ ≤ 1 ∧ v.valuation F W.Δ ≤ 1

def weierstrassNumberFieldDef_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    W.j / 1728 = W.c₄ ^ 3 / (1728 * W.Δ) ∧ W.j / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ)

def weierstrassNumberFieldDef_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    [W.IsElliptic], AuxNs6688 v W → v.valuation F (6 : F) = 1 → W.j ≠ 0 → W.j ≠ 1728 →
      auxDef_8128 (1 / 3) (1 / 2) 0 v (W.j / 1728) = 0

def numberFieldFinrankLogDef_75 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), (if v.valuation F (6 : F) < 1 then 1 else 0) * aux_sym_4393 v) ≤
      finrank ℚ F * log 6

def weierstrassNumberFieldDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    {v : HeightOneSpectrum (𝓞 F) | ¬ AuxNs6688 v W}.Finite

def weierstrassNumberFieldLogDef_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    W.j ≠ 0 → W.j ≠ 1728 → finrankSumDef_2 (1 / 3) (1 / 2) 0 (W.j / 1728) ≤ auxDef_3628 W + log 6

def numberFieldLogDef_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F), ht y ≤ ht (y / 1728) + log 1728

def auxDef_12915 : Prop :=
  numberFieldDef_108 → auxDef_6758 → weierstrassNumberFieldDef_2 → weierstrassNumberFieldDef_6 → weierstrassNumberFieldDef_11

def auxDef_5412 : Prop := numberFieldDef_108 → numberFieldSumDef_13 → numberFieldFinrankLogDef_21 → numberFieldFinrankLogDef_75

def auxDef_8652 : Prop :=
  numberFieldDef_108 → numberFieldDef_177 → weierstrassNumberFieldDef

def auxDef_12218 : Prop :=
  numberFieldDef_108 → numberFieldDef_177 → weierstrassNumberFieldDef_11 → numberFieldFinrankLogDef_75 → weierstrassNumberFieldDef → weierstrassNumberFieldLogDef_3

def auxDef_10269 : Prop := numberFieldFinrankLogDef_21 → numberFieldLogDef_10

def auxDef_11194 : Prop :=
  weierstrassNumberFieldLogDef_3 → numberFieldLogDef_10 → numberFieldFinrankLogDef_21 → numberFieldFinrankLogDef_37 → weierstrassNumberFieldFinrankDef_9

def auxDef_9924 : Prop :=
  weierstrassNumberFieldLogDef_3 → numberFieldLogDef_10 → numberFieldFinrankLogDef_21 → numberFieldFinrankLogDef_20 → weierstrassNumberFieldFinrankDef_62

end aux_sym_5167.AuxNs1866
