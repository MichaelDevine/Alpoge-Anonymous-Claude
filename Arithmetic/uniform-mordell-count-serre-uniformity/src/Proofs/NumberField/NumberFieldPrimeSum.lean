module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank25

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2404.AuxNs6557

open aux_sym_4157 AuxNs3019 IsDedekindDomain NumberField Real Module

def auxDef_9280 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a b x y : K) (t : Fin 4 → K), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    y ^ 2 = x ^ 3 + a * x + b → AuxNs3019.auxDef_11912 a x y t → Function.Injective t

def auxDef_12609 : Prop := AuxNs3019.auxDef_6299 → auxDef_9280

def numberFieldSumDef_16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : Fin 4 → F), Function.Injective t →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (j k : Fin 4), j ≠ k →
      ∀ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1), (t 0 - t 3) * (t 1 - t 2)],
        (∑ i, min (AuxNs3019.aux_sym_7900 v (t (i + 1) - t (i + 2))) (AuxNs3019.aux_sym_7900 v (t (i + 3) - t (i + 2))) ≤
          AuxNs3019.aux_sym_7900 v q + 2 * AuxNs3019.aux_sym_7900 v (t j - t k)) ∧
        ∑ i, min (AuxNs3019.aux_sym_7900 v (t (i + 1) - t (i + 2))) (AuxNs3019.aux_sym_7900 v (t (i + 3) - t (i + 2))) ≤
          2 * AuxNs3019.aux_sym_7900 v q

def numberFieldDef_187 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a b x y : F) (t : Fin 4 → F), y ^ 2 = x ^ 3 + a * x + b →
    AuxNs3019.auxDef_11912 a x y t → Function.Injective t → ∀ v : HeightOneSpectrum (𝓞 F),
      (a ≠ 0 → ∃ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1)],
        2 * AuxNs3019.aux_sym_7900 v q ≤ AuxNs3019.aux_sym_7900 v (48 * a)) ∧
      (b ≠ 0 → ∃ q ∈ [(t 0 - t 1) * (t 2 - t 3), (t 0 - t 2) * (t 3 - t 1)],
        3 * AuxNs3019.aux_sym_7900 v q ≤ AuxNs3019.aux_sym_7900 v (1728 * b)) ∧
      (x ≠ 0 → ∃ j k : Fin 4, j ≠ k ∧ 2 * AuxNs3019.aux_sym_7900 v (t j - t k) ≤ AuxNs3019.aux_sym_7900 v (48 * x))

def auxDef_9032 : Prop := AuxNs3019.auxDef_6299 → numberFieldDef_187

def numberFieldPrimeDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)), ∃ p : ℕ, p.Prime ∧
    0 < AuxNs3019.aux_sym_7900 v (p : F) ∧
      ∀ z : ℤ, z ≠ 0 → AuxNs3019.aux_sym_7900 v (z : F) = padicValInt p z * AuxNs3019.aux_sym_7900 v (p : F)

def auxDef_11187 : Prop :=
  auxDef_9280 → numberFieldSumDef_16 → numberFieldDef_187 → numberFieldPrimeDef_2 → AuxNs3019.numberFieldSumDef_14

end aux_sym_5167.AuxNs2404.AuxNs6557
