module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly32

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open NumberField Height IsDedekindDomain Real Module MvPolynomial

namespace AuxNs2124

variable {F : Type} [Field F] {δ : ℕ} (f : AuxNs2124 F δ)

def aux_decl_4 (e : Fin 2) (a : ℕ) : F := (f.form e).coeff (Finsupp.single 0 a + Finsupp.single 1 (δ - a))

def auxDef_2631 (p : Fin 2 × Fin (δ + 1)) : F := f.aux_decl_4 p.1 p.2

def auxDef_215 : Matrix (Fin 2 × Fin δ) (Fin 2 × Fin δ) F := fun r c =>
  if (r.2 : ℕ) ≤ (c.2 : ℕ) + δ * (c.1 : ℕ) ∧ (c.2 : ℕ) + δ * (c.1 : ℕ) ≤ δ + r.2 then
    f.aux_decl_4 r.1 (δ + r.2 - ((c.2 : ℕ) + δ * (c.1 : ℕ)))
  else 0

def auxDef_127 : F := f.auxDef_215.det

def mvpolyDef_14 : ℕ → Fin 2 → MvPolynomial (Fin 2) F
  | 0 => X
  | i + 1 => fun e => bind₁ (mvpolyDef_14 i) (f.form e)

def mvpolyProdDef_14 (j : ℕ) (a : Fin j → Fin δ) : MvPolynomial (Fin 2) F :=
  ∏ i : Fin j, f.mvpolyDef_14 i 0 ^ (a i : ℕ) * f.mvpolyDef_14 i 1 ^ (δ - 1 - a i)

def AuxNs6688 (v : AbsoluteValue F ℝ) : Prop :=
  IsNonarchimedean v ∧ v f.auxDef_127 = (⨆ p, v (f.auxDef_2631 p)) ^ (2 * δ)

end AuxNs2124

def mvpolyCoeffISupDef_2 {F : Type} [Field F] {σ : Type} (P : MvPolynomial σ F) (v : AbsoluteValue F ℝ) : ℝ :=
  ⨆ s : P.support, v (P.coeff s)

end aux_sym_5167.AuxNs1607
