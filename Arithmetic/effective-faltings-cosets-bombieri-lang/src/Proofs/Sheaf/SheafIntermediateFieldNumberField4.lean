module
public import Proofs.Sheaf.SheafNumberFieldFinrank3
public import Proofs.Sheaf.SheafIntermediateFieldNumberField
public import Proofs.NumberField.NumberFieldPlaceMvpoly90

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956
def auxDef_6951 : ℕ → ℕ := aux_sym_7037.aux_sym_1727 AuxNs890.auxDef_1633
def auxDef_1616 : ℕ → ℕ := aux_sym_7037.aux_sym_1727 AuxNs890.auxDef_9936
end aux_sym_5167.V.aux_sym_956

noncomputable section
namespace aux_sym_5167.V.aux_sym_956
open AlgebraicGeometry NumberField Module MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs4306

section Defs
variable {k : Type} [Field k] [NumberField k] {V : AuxNs4306 k} {D : V.X.IdealSheafData}

def sheafKaehlerIdealDef (D : V.X.IdealSheafData) {t : ℕ} (u : Fin t → V.K) : Prop :=
  ∀ x : V.X, ∃ (y : Fin V.dim → V.X.presheaf.stalk x) (J : Finset (Fin V.dim)) (U : V.X.affineOpens) (hx : x ∈ U.1)
    (h : Γ(V.X, U.1)), (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
      KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
        ∑ i, algebraMap _ V.K (c i) • KaehlerDifferential.D k V.K (algebraMap _ V.K (y i))) ∧
      D.ideal U = Ideal.span {h} ∧ Associated (V.X.presheaf.germ U.1 x hx h) (∏ i ∈ J, y i) ∧
      ∀ i ∈ J, algebraMap _ V.K (y i) ∈ Set.range u

def auxDef_9682 {M : ℕ} (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) := ⟨2 * i, by omega⟩

def kaehlerDef_7 (g : ℕ) (d : V.AuxNs484 D) (T : Fin V.dim → Fin (V.M + 1)) {N : ℕ}
    (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  auxDef_4018 g d.aux_sym_163 (fun l => auxDef_9682 (T l)) ∧ N ≤ g ∧
    (∃ t ≤ g, ∃ u : Fin t → V.K, (∀ l, AuxNs6360 g (V.aux_sym_3969 d.θ) (u l)) ∧ sheafKaehlerIdealDef D u) ∧
    ∀ i, ∃ f : V.K, AuxNs6360 g (V.aux_sym_3969 d.θ) f ∧ ω i = f • exteriorPower.ιMulti V.K V.dim
      fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)
end Defs

def sheafNumberFieldFinrankDef_8 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k) (D : V.X.IdealSheafData)
    (d : V.AuxNs484 D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    (∀ i, V.sheafIdealAlgHomDef D a (ω i)) → a ≤ g → kaehlerDef_7 g d T ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), P.pt ∉ D.support →
      ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), algHomDef_65 P V.coord y → algHomDef_65 P ω z → y 0 ≠ 0 →
        (aux_sym_6190 (e g (finrank k F)) fun l => y (T l) / y 0) ∨
          Height.logHeight z / finrank k F ≤ V.finrankSumDef D y +
            (a + 1 / (g + 1) : ℝ) * (Height.logHeight y / finrank k F) +
            err g (finrank k F) (Real.log |(discr F : ℝ)|) (Real.log |(discr k : ℝ)|)

variable (G : ℕ → ℕ)

def auxDef_8721 : Prop := sheafNumberFieldFinrankDef_8 (auxDef_4561 G) fun g r L L₀ => L / r - L₀ + G (g + r)
def auxDef_8497 : Prop := sheafNumberFieldFinrankDef_8 (fun g _ => G g) fun g r L _ => G (g + r) * (1 + L)

def intermediateFieldNumberFieldFinrankDef_41 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : 𝓞 k), θ ≠ 0 →
  IntermediateField.adjoin ℚ {(θ : k)} = ⊤ → (aux_sym_6190 g fun _ : Unit => (θ : k)) →
    finrank ℚ k ≤ g ∧ |discr k| ≤ G g ∧ Height.logHeight₁ (θ : k) ≤ G g ∧
      ∃ R : ℕ, 0 < R ∧ R ≤ G g ∧ θ ∣ R ∧ ∀ c : 𝓞 k, R * c ∈ Algebra.adjoin ℤ {θ}
def sheafNumberFieldMvpolyDef_4 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k)
  (D : V.X.IdealSheafData) (d : V.AuxNs484 D), (aux_sym_6190 g fun _ : Unit => (d.θ : k)) →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F),
      (∃ (H : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), H.IsHomogeneous e ∧
        V.mvpolyDef_336 D H ∧ aeval y (H.map (algebraMap (𝓞 k) k)) ≠ 0) → y ≠ 0 →
      (finrank ℚ k : ℝ) * d.aux_sym_163.logSumDef_13 (numberFieldAlgHomDef_18 V.M d.θ y) ≤ V.finrankSumDef D y + G g ∧
        Height.logHeight (numberFieldAlgHomDef_18 V.M d.θ y) ≤ Height.logHeight y + G g * finrank k F
def sheafNumberFieldLinearMapDef_2 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k)
  (D : V.X.IdealSheafData) (d : V.AuxNs484 D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ)
  (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) (E : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] V.K), derivationKaehlerMatrixDef d.aux_sym_1508 E →
    (∀ i, V.sheafIdealAlgHomDef D a (ω i)) → kaehlerDef_7 g d T ω →
      AuxNs890.AuxNs3507 (g + 2 * (g + 1) ^ 2) d.aux_sym_163 1 a fun i => E (ω i)
def sheafNumberFieldDef_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k)
  (D : V.X.IdealSheafData), AuxNs4531 D → ∀ (N : ℕ) (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    ∃ (g : ℕ) (d : V.AuxNs484 D) (T : Fin V.dim → Fin (V.M + 1)), kaehlerDef_7 g d T ω

def auxDef_5451 : Prop := ∀ G G', Lift G G' → intermediateFieldNumberFieldFinrankDef_41 G'
def auxDef_4994 : Prop := ∀ G G', Lift G G' → intermediateFieldNumberFieldFinrankDef_41 G → sheafNumberFieldMvpolyDef_4 G'
def auxDef_2776 : Prop := sheafNumberFieldDef_3 → kaehlerAlgHomSumDef → sheafNumberFieldLinearMapDef_2
def auxDef_1397 : Prop := numberFieldDerivationLinearMapDef → numberFieldAlgHomSubalgebraDef → sheafNumberFieldMvpolyDef_5 → sheafNumberFieldLinearMapDef_2 →
  ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → intermediateFieldNumberFieldFinrankDef_41 G → sheafNumberFieldMvpolyDef_4 G →
    (AuxNs890.auxDef_9033 G → auxDef_8721 G') ∧ (AuxNs890.auxDef_5776 G → auxDef_8497 G')
def auxDef_1564 : Prop := sheafNumberFieldDef → auxDef_12092 → auxDef_9275 → auxDef_5427 →
  numberFieldKaehlerAlgHomDef_2 → sheafNumberFieldDef_2
def auxDef_6220 : Prop := sheafNumberFieldDef_2 → ∀ G, auxDef_8721 G → sheafNumberFieldFinrankDef_2

def computableDef_12 : Prop := (Computable auxDef_6951 ∧ auxDef_8721 auxDef_6951) ∧
  Computable auxDef_1616 ∧ auxDef_8497 auxDef_1616

end aux_sym_5167.V.aux_sym_956
