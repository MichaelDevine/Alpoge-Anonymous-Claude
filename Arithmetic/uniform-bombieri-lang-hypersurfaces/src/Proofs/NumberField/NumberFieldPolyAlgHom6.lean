module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly65

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open NumberField Module Polynomial AuxNs3019.AuxNs6255

def polyAlgHomDef_7 : Prop := ∀ (F K K' : Type) [Field F] [Field K] [Algebra F K] [Field K'] [Algebra F K']
  (G : F[X][X]) (t y : K) (t' y' : K'), AuxNs3019.AuxNs6255.AuxNs6188 G t y → AuxNs3019.AuxNs6255.AuxNs6188 G t' y' →
    Nonempty (K ≃ₐ[F] K')

def numberFieldPolyDef_13 : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ H : ℝ, {a : F | aux_sym_4157.ht a ≤ H}.Finite) →
  ∀ (n : ℕ) (H : ℝ), {G : F[X][X] | auxDef_682 G n ∧ aux_decl_136 G ≤ H}.Finite

def auxDef_11904 : Prop := numberFieldPolyFinrankDef_18 → numberFieldFinrankDef_68 → numberFieldPolyDef_13 → polyAlgHomDef_7 → numberFieldAlgHomDef_24

def AuxNs2355 : Prop := ∀ n : ℕ, ∃ γ : ℕ, ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (G : F[X][X]) (t y : K), AuxNs699 F K → AuxNs3019.AuxNs6255.AuxNs6188 G t y → auxDef_682 G n → AuxNs3019.AuxNs6255.aux_sym_2928 F K ≤ γ

def AuxNs4352 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] (G : F[X][X])
  (t y : K), AuxNs699 F K → AuxNs3019.AuxNs6255.AuxNs6188 G t y → G.IsPrimitive → ∀ a b : F, G.evalEval a b = 0 →
    (derivative G).evalEval a b ≠ 0 → ∃ O ∈ aux_decl_252 F K, t ∈ O ∧ y ∈ O ∧
      O.valuation (t - algebraMap F K a) < 1 ∧ O.valuation (y - algebraMap F K b) < 1

def AuxNs2361 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] (G : F[X][X]) (t y : K)
  (n : ℕ), AuxNs3019.AuxNs6255.AuxNs6188 G t y → auxDef_682 G n → G.IsPrimitive →
    {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0}.encard ≤ n ^ 2 * (2 * n - 1)

def AuxNs527 : Prop := auxDef_4572 → AuxNs2355 → AuxNs4352 → AuxNs2361 → numberFieldPolyFinrankDef_62

end aux_sym_5167.aux_sym_9420
