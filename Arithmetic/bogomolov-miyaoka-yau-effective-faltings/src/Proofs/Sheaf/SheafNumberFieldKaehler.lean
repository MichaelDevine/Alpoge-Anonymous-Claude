module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation24

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956
def auxDef_12763 : ℕ → ℕ := aux_sym_7037.aux_sym_1727 AuxNs2660.auxDef_9367
def auxDef_12424 : ℕ → ℕ := aux_sym_7037.aux_sym_1727 AuxNs2660.auxDef_1305
end aux_sym_5167.V.aux_sym_956

noncomputable section
namespace aux_sym_5167.V.aux_sym_956
open AlgebraicGeometry NumberField Module MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs4306

def sheafNumberFieldKaehlerDef {k : Type} [Field k] [NumberField k] {V : AuxNs4306 k} {D : V.X.IdealSheafData} (g : ℕ)
    (d : V.AuxNs484 D) (T : Fin V.dim → Fin (V.M + 1)) {N : ℕ} (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  auxDef_4018 g d.aux_sym_163 (fun l => auxDef_9682 (T l)) ∧ N ≤ g ∧
    ∀ i, ∃ f : V.K, AuxNs6360 g (V.aux_sym_3969 d.θ) f ∧ ω i = f • exteriorPower.ιMulti V.K V.dim
      fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)

def sheafNumberFieldFinrankDef_5 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k) (D : V.X.IdealSheafData)
    (d : V.AuxNs484 D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    AuxNs4531 D → (∀ i, V.sheafIdealAlgHomDef D a (ω i)) → a ≤ g → sheafNumberFieldKaehlerDef g d T ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), P.pt ∉ D.support →
      ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), algHomDef_65 P V.coord y → algHomDef_65 P ω z → y 0 ≠ 0 →
        (aux_sym_6190 (e g (finrank k F)) fun l => y (T l) / y 0) ∨
          Height.logHeight z / finrank k F ≤ V.finrankSumDef D y +
            (a + 1 / (g + 1) : ℝ) * (Height.logHeight y / finrank k F) +
            err g (finrank k F) (Real.log |(discr F : ℝ)|) (Real.log |(discr k : ℝ)|)

variable (G : ℕ → ℕ)

def auxDef_12152 : Prop := sheafNumberFieldFinrankDef_5 (auxDef_4561 G) fun g r L L₀ => L / r - L₀ + G (g + r)
def auxDef_4006 : Prop := sheafNumberFieldFinrankDef_5 (fun g _ => G g) fun g r L _ => G (g + r) * (1 + L)

def auxDef_6471 : Prop := numberFieldDerivationLinearMapDef → sheafNumberFieldMvpolyDef_5 → sheafNumberFieldLinearMapDef →
  ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → intermediateFieldNumberFieldFinrankDef_41 G → sheafNumberFieldMvpolyDef_4 G →
    (AuxNs2660.auxDef_12794 G → auxDef_12152 G') ∧ (AuxNs2660.auxDef_3132 G → auxDef_4006 G')
def auxDef_6530 : Prop := sheafNumberFieldDef_2 → ∀ G, auxDef_12152 G → sheafNumberFieldFinrankDef_2

def computableDef_139 : Prop := (Computable auxDef_12763 ∧ auxDef_12152 auxDef_12763) ∧
  Computable auxDef_12424 ∧ auxDef_4006 auxDef_12424

end aux_sym_5167.V.aux_sym_956
