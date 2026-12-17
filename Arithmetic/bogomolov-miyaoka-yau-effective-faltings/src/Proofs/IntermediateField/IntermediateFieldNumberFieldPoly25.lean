module
public import Proofs.Scheme.SchemeSheafNumberField8
public import Proofs.Sheaf.SheafNumberFieldFinrank3
public import Proofs.NumberField.NumberFieldFinrankLog5

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry NumberField Module AuxNs4306

section

attribute [-instance] AuxNs4306.witt_lem_2

def auxDef_962 : Prop := sheafNumberFieldFinrankDef_2 → aux_sym_4157.auxDef_2601

def polyRingHomAlgHomDef_11 : Prop :=
  ∀ b : Fin 2, ∃ e : Γ(aux_sym_3157, auxDef_10157 b) ≃+* Polynomial ℚ,
    ∀ (x : aux_sym_3157) (hx : x ∈ auxDef_10157 b),
      algebraMap _ aux_sym_3157.functionField
          (aux_sym_3157.presheaf.germ (auxDef_10157 b) x hx (e.symm Polynomial.X)) =
        aux_sym_8884 (b + 1) / aux_sym_8884 b

def auxDef_2031 : Prop :=
  ∀ y : aux_sym_3157, IsRegularLocalRing (aux_sym_3157.presheaf.stalk y)

def auxDef_1258 : Prop := polyRingHomAlgHomDef_11 → auxDef_2031

def idealAlgHomDef_11 : Prop :=
  ∀ b : Fin 2, ∃ h : Γ(aux_sym_3157, auxDef_10157 b),
    (auxDef_5081 b).2.fromSpec ⁻¹' (aux_decl_1020 : Set aux_sym_3157) =
        PrimeSpectrum.zeroLocus {h} ∧
      (Ideal.span {h}).IsRadical ∧
      ∀ (x : aux_sym_3157) (hx : x ∈ auxDef_10157 b),
        algebraMap _ aux_sym_3157.functionField
            (aux_sym_3157.presheaf.germ (auxDef_10157 b) x hx h) =
          algHomAevalDef_6 b

def auxDef_13102 : Prop := polyRingHomAlgHomDef_11 → idealAlgHomDef_11

def idealAlgHomDef_4 : Prop :=
  ∀ b : Fin 2, ∃ h : Γ(aux_sym_3157, auxDef_10157 b),
    schemeSheafDef_31.ideal (auxDef_5081 b) = Ideal.span {h} ∧
      ∀ (x : aux_sym_3157) (hx : x ∈ auxDef_10157 b),
        algebraMap _ aux_sym_3157.functionField
            (aux_sym_3157.presheaf.germ (auxDef_10157 b) x hx h) =
          algHomAevalDef_6 b

def auxDef_609 : Prop := idealAlgHomDef_11 → idealAlgHomDef_4

def idealFinsetProdDef : Prop :=
  ∀ y : aux_sym_3157, ∃ (U : aux_sym_3157.affineOpens) (hy : y ∈ U.1) (n : ℕ)
    (f : Fin n → Γ(aux_sym_3157, U.1)) (J : Finset (Fin n)),
    idealLocalRingDef (aux_sym_3157.presheaf.stalk y) n
        (fun i => aux_sym_3157.presheaf.germ U.1 y hy (f i)) ∧
      schemeSheafDef_31.ideal U = Ideal.span {∏ i ∈ J, f i}

def auxDef_13890 : Prop :=
  polyRingHomAlgHomDef_11 → idealAlgHomDef_4 → idealFinsetProdDef

def auxDef_6732 : Prop :=
  idealAlgHomDef_4 →
    ∀ i, matrixDef_191.sheafIdealAlgHomDef schemeSheafDef_31 0 (kaehlerDef_4 i)

def auxDef_1966 : Prop :=
  matrixDef_191.mvpolyDef_336 schemeSheafDef_31 mvpolyDef_128

def auxDef_6271 : Prop :=
  idealAlgHomDef_4 → auxDef_1966

def numberFieldDef_138 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra ℚ F] (x : F), x ≠ 0 → x ≠ 1 →
    matrixDef_191.finrankSumDef schemeSheafDef_31 ![1, x] ≤ aux_sym_4157.finrankIdealLogDef_6 x

def auxDef_9188 : Prop := auxDef_1966 → numberFieldDef_138

def intermediateFieldNumberFieldAlgHomDef_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    ∃ (P : matrixDef_191.AuxStruct13 (IntermediateField.adjoin ℚ {x}))
      (s : matrixDef_191.X.presheaf.stalk P.pt),
      algebraMap _ matrixDef_191.K s = auxDef_2334 ∧
        P.iso ((matrixDef_191.X.residue P.pt).hom s) =
          ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩

def auxDef_4281 : Prop := polyRingHomAlgHomDef_11 → intermediateFieldNumberFieldAlgHomDef_10

def algHomDef_192 : Prop :=
  ∀ (F : Type) [Field F] [Algebra ℚ F] (P : matrixDef_191.AuxStruct13 F)
    (s : matrixDef_191.X.presheaf.stalk P.pt) (x : F),
    algebraMap _ matrixDef_191.K s = auxDef_2334 →
    P.iso ((matrixDef_191.X.residue P.pt).hom s) = x →
    algHomDef_65 P matrixDef_191.coord ![1, x] ∧ algHomDef_65 P kaehlerDef_4 ![1, x]

def algHomDef_53 : Prop :=
  idealAlgHomDef_4 →
    ∀ (F : Type) [Field F] [Algebra ℚ F] (P : matrixDef_191.AuxStruct13 F)
      (s : matrixDef_191.X.presheaf.stalk P.pt) (x : F),
      algebraMap _ matrixDef_191.K s = auxDef_2334 →
      P.iso ((matrixDef_191.X.residue P.pt).hom s) = x → x ≠ 0 → x ≠ 1 →
      P.pt ∉ schemeSheafDef_31.support

def polyAlgHomAevalDef_13 : Prop :=
  ∀ Z : TopologicalSpace.Closeds matrixDef_191.X, Z ≠ ⊤ →
    ∃ f : Polynomial ℚ, f.Monic ∧
      ∀ (F : Type) [Field F] [Algebra ℚ F] (P : matrixDef_191.AuxStruct13 F)
        (s : matrixDef_191.X.presheaf.stalk P.pt),
        algebraMap _ matrixDef_191.K s = auxDef_2334 → P.pt ∈ Z →
        Polynomial.aeval (P.iso ((matrixDef_191.X.residue P.pt).hom s)) f = 0

def auxDef_7899 : Prop := polyRingHomAlgHomDef_11 → polyAlgHomAevalDef_13

def numberFieldDef_116 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    Height.logHeight ![1, x] = Height.logHeight₁ x

def numberFieldFinrankAlgHomDef_22 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] (x : L),
    x ≠ 0 → x ≠ 1 →
    aux_sym_4157.finrankIdealLogDef_6 x + Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      aux_sym_4157.finrankIdealLogDef_6 (algebraMap L F x) + Real.log |(discr F : ℝ)| / finrank ℚ F

end

end aux_sym_5167.V.aux_sym_956
