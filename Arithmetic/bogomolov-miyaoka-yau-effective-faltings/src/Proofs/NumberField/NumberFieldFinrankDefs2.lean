import Proofs.Scheme.SchemeNumberFieldFinrank3

noncomputable section
namespace aux_sym_5167.AuxNs2369
open Module NumberField

structure AuxStruct308 : Type 1 extends AuxStruct323 where
  ν : ℕ
  ν' : ℕ
  s : Fin ν → X.functionField
  r : Fin ν' → X.functionField
  k : ℕ
  aux_sym_7363 : schemeDef_130 π toAuxStruct323.aux_decl_95
  pos : 0 < k
  presentation : aux_decl_163 toAuxStruct323.aux_decl_95 s r k

def AuxNs416 : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (Φ : Fin N → AuxStruct308), ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F), P.C.aux_sym_2928 = g → P.aux_sym_327 = m → ∃ i w, (Φ i).schemeNumberFieldFinrankDef (Φ i).s (Φ i).r (Φ i).k m P w

def numberFieldDef_109 (γ n : ℕ) (h : numberFieldDef_179) : Prop := ∀ Φ : AuxStruct308, ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w : ℝ), P.C.aux_sym_2928 = γ → Φ.schemeNumberFieldFinrankDef Φ.s Φ.r Φ.k (n - 1) P w → |h F P - w| ≤ c

def numberFieldDef_171 : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∃ h, numberFieldDef_109 γ n h ∧ ∀ h', numberFieldDef_109 γ n h' ↔
  ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.C.aux_sym_2928 = γ → P.aux_sym_327 = n - 1 → |h' F P - h F P| ≤ c

def numberFieldFinrankDef_9 : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, numberFieldDef_109 γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.aux_sym_2928 = γ → P.aux_sym_327 = n - 1 →
    h F P ≤ (1 + ε) * P.aux_decl_261 + C

def numberFieldDef_6 : Prop := ∀ (Φ Φ' : AuxStruct308) (g m : ℕ), 2 < 2 * g + m → ∃ c : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (P : Pair F) (w w' : ℝ), P.C.aux_sym_2928 = g → Φ.schemeNumberFieldFinrankDef Φ.s Φ.r Φ.k m P w →
    Φ'.schemeNumberFieldFinrankDef Φ'.s Φ'.r Φ'.k m P w' → w ≤ w' + c

def numberFieldFinrankDef_43 (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, numberFieldDef_109 γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.aux_sym_2928 = γ →
    P.aux_sym_327 = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.aux_decl_261 + G s + c

def auxDef_7545 : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, numberFieldDef_196 γ n h → numberFieldDef_109 γ n h

end aux_sym_5167.AuxNs2369
