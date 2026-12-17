module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField

section Defs
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def AuxNs699 : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x

def aux_decl_512 : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}

def aux_sym_2928 : ℕ := finrank k (aux_decl_512 k K)

def aux_decl_252 : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}

variable {k K}

structure AuxNs6188 (G : k[X][X]) (t y : K) : Prop where
  transcendental : Transcendental k t
  adjoin_eq : k⟮t, y⟯ = ⊤
  root : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0
  natDegree_pos : 0 < G.natDegree
  natDegree_eq : G.natDegree = finrank k⟮t⟯ K

def auxDef_682 (G : k[X][X]) (n : ℕ) : Prop := G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n
end Defs

def aux_decl_136 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ :=
  ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, aux_sym_4157.ht ((G.coeff i).coeff j)

def numberFieldDef_7 : Prop := ∀ g, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], AuxNs699 F K → aux_sym_2928 F K = g → (aux_decl_252 F K).encard ≤ B

def numberFieldPolyFinrankDef_18 : Prop := ∀ g, 2 ≤ g → ∃ N n : ℕ, ∀ d, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], AuxNs699 F K → aux_sym_2928 F K = g → N < (aux_decl_252 F K).encard →
      ∃ (G : F[X][X]) (t y : K), AuxNs6188 G t y ∧ auxDef_682 G n ∧ aux_decl_136 G ≤ C * (1 + Real.log |(discr F : ℝ)|)

def numberFieldAlgHomDef_24 : Prop := ∀ g, 2 ≤ g → ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Fin (B + 1) → Type) [∀ i, Field (K i)] [∀ i, Algebra F (K i)],
    (∀ i, AuxNs699 F (K i) ∧ aux_sym_2928 F (K i) = g ∧ N < (aux_decl_252 F (K i)).encard) →
      ∃ i j, i ≠ j ∧ Nonempty (K i ≃ₐ[F] K j)

def auxDef_4572 : Prop := ∀ g, 2 ≤ g → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (K : Type) [Field K] [Algebra F K], AuxNs699 F K → aux_sym_2928 F K = g → (aux_decl_252 F K).encard ≤ B

def numberFieldPolyFinrankDef_62 : Prop := ∀ n d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K), AuxNs699 F K → 2 ≤ aux_sym_2928 F K → AuxNs6188 G t y →
    auxDef_682 G n → G.IsPrimitive → {p : F × F | G.evalEval p.1 p.2 = 0}.encard ≤ B

def polyDef_115 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → AuxNs6188 (X ^ 2 - C f) t y → AuxNs699 k K ∧ aux_sym_2928 k K = (f.natDegree - 1) / 2

def finrankSubmoduleAlgHomDef : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], AuxNs699 k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + aux_sym_2928 k K = n * finrank k⟮t⟯ K + 1

open aux_sym_5167.V in
def auxDef_255 : Prop :=
  ((∀ d, numberFieldFinrankFinsetDef_17 {d} fun C L => C * (1 + L)) → numberFieldDef_7) ∧
  ((numberFieldFinrankFinsetDef_17 Set.univ fun C L => C * (1 + L)) → numberFieldPolyFinrankDef_18 ∧ numberFieldAlgHomDef_24) ∧
  ((∀ d, numberFieldFinrankFinsetDef_17 {d} fun C L => L + C) → auxDef_4572 ∧ numberFieldPolyFinrankDef_62)

end AuxNs3019.AuxNs6255
