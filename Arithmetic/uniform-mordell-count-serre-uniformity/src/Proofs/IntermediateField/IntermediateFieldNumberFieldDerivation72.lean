module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

def auxDef_9090 (g : ℕ) : ℕ := (4 * (g + 1)) ^ 4

def numberFieldDef_167 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (t y : K)
  (g : ℕ) (H : ℝ) (a b : K), aux_sym_96 F t y g H a → aux_sym_96 F t y g H b →
    aux_sym_96 F t y (auxDef_9090 g) (auxDef_9090 g * (1 + H)) (a + b) ∧
      aux_sym_96 F t y (auxDef_9090 g) (auxDef_9090 g * (1 + H)) (a * b)

def numberFieldPolyDef_7 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (g : ℕ) (H : ℝ) (a : K), AuxNs6188 P t y → auxDef_682 P g → aux_decl_136 P ≤ H →
    aux_sym_96 F t y g H a → aux_sym_96 F t y (auxDef_9090 g) (auxDef_9090 g * (1 + H)) a⁻¹

def numberFieldDerivationPolyDef : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (a : K), AuxNs6188 P t y → D t = 1 →
    auxDef_682 P g → aux_decl_136 P ≤ H → aux_sym_96 F t y g H a →
      aux_sym_96 F t y (auxDef_9090^[3] (g + 1)) (auxDef_9090^[3] (g + 1) * (1 + H)) (D a)

def numberFieldPolyFinrankDef_29 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), AuxNs6188 P t y → auxDef_682 P g → aux_sym_96 F t y g H a →
    Transcendental F a → FiniteDimensional F⟮a⟯ K ∧ finrank F⟮a⟯ K ≤ 2 * (g + 1) ^ 3

def numberFieldPolyDef_3 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), AuxNs6188 P t y → auxDef_682 P g → aux_sym_96 F t y g H a →
    {O : aux_decl_252 F K | ¬ (a ∈ O.1 ∧ ht (aux_sym_42 O a) ≤
      auxDef_9090 g * (1 + H + ht (aux_sym_42 O t) + ht (aux_sym_42 O y)))}.encard ≤ auxDef_9090 g

def numberFieldPolyDef_21 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), AuxNs6188 P t y → auxDef_682 P g → aux_sym_96 F t y g H a →
    a ≠ 0 → {O : aux_decl_252 F K | aux_sym_42 O a = 0}.encard ≤ 4 * (g + 1) ^ 3

def numberFieldDerivationPolyDef_4 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (a b : K), AuxNs6188 P t y →
    D t = 1 → auxDef_682 P g → aux_decl_136 P ≤ H → aux_sym_96 F t y g H a → aux_sym_96 F t y g H b → D a ≠ 0 →
      {O : aux_decl_252 F K | (auxDef_9090^[2] g : ℝ) * (1 + H + ht (aux_sym_42 O a)) <
        ht (aux_sym_42 O b)}.encard ≤ auxDef_9090^[2] g

def numberFieldDerivationPolyDef_2 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ), AuxNs6188 P t y → D t = 1 → auxDef_682 P g →
    {O : aux_decl_252 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ auxDef_9090 g

def auxDef_10345 : Prop := numberFieldDef_167 → numberFieldPolyDef_7 → numberFieldDerivationPolyDef
def auxDef_4799 : Prop := AuxNs1781 → numberFieldPolyDef_3
def auxDef_6057 : Prop := AuxNs1781 → numberFieldPolyFinrankDef_29 → numberFieldPolyDef_21
def auxDef_5680 : Prop := AuxNs1781 → numberFieldPolyFinrankDef_29 → numberFieldDerivationPolyDef_4
def auxDef_8257 : Prop := AuxNs1781 → numberFieldPolyDef_21 → numberFieldDerivationPolyDef_2

def auxDef_3623 : Prop := numberFieldDef_167 → numberFieldPolyDef_7 → numberFieldDerivationPolyDef → numberFieldPolyDef_3 →
  numberFieldPolyDef_21 → numberFieldDerivationPolyDef_4 → numberFieldDerivationPolyDef_2 → ∀ G G', Lift G G' → auxDef_8623 G'

end AuxNs3019.AuxNs6255
