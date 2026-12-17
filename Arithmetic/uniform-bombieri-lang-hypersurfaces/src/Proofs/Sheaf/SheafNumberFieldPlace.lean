module
public import Proofs.Scheme.SchemeSheafNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry NumberField Module MvPolynomial TopologicalSpace aux_sym_5167.V.aux_sym_956 AuxNs4790

abbrev auxDef_13438 {k : Type} [Field k] (V : AuxNs4306 k) : AuxNs4790 k where
  X := V.X
  toBase := V.toBase
  dim := V.dim
  algebraMap_eq := V.algebraMap_eq

def sheafIdealAlgHomDef_2 {k : Type} [Field k] {V : AuxNs4790 k} (D' : V.AuxNs84) (D : V.X.IdealSheafData) : Prop :=
  ∀ (U : V.X.affineOpens) (h : Γ(V.X, U.1)) (x : V.X) (hx : x ∈ U.1), D.ideal U = Ideal.span {h} →
    AuxNs5534 x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hx h) / D'.eqn x)

def auxDef_13500 {k : Type} [Field k] (V : AuxNs4306 k) (A : (auxDef_13438 V).AuxNs84) : Prop :=
  ∀ b, A.auxDef_9563 (V.aux_sym_7565 b) (V.coord 0 / V.coord b)

def sheafDef_24 : Prop := ∀ (k : Type) [Field k] (V : AuxNs4790 k) (D : V.X.IdealSheafData), AuxNs4531 D →
  ∃ D' : V.AuxNs84, sheafIdealAlgHomDef_2 D' D ∧ D'.algHomDef_115 ∧ D'.aux_decl_382 = D.support

def numberFieldDef_103 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k),
  ∃ A, auxDef_13500 V A ∧ A.AuxNs6264

def AuxNs1086 : Prop := ∀ (k : Type) [Field k] (V : AuxNs4306 k) (F : Type) [Field F]
  [Algebra k F] (P : V.AuxStruct13 F), ∃ P' : (auxDef_13438 V).AuxStruct13 F, P'.pt = P.pt ∧
    ∀ (ι E : Type) [AddCommGroup E] [Module V.K E] (e : E) (f : ι → V.K) (z : ι → F), e ≠ 0 →
      (∀ i, f i = 0 ∨ AuxNs5534 (V := auxDef_13438 V) P.pt (f i)) →
      AuxNs4306.algHomDef_65 P (fun i => f i • e) z → ∃ c : F, c ≠ 0 ∧ z = c • (P'.aux_sym_42 ∘ f)

def AuxNs4374 : Prop := ∀ (k : Type) [Field k] (V : AuxNs4306 k) (D : V.X.IdealSheafData)
  (K D' A : (auxDef_13438 V).AuxNs84) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (a : ℕ) (f : V.K), K.auxDef_13528 ω →
  sheafIdealAlgHomDef_2 D' D → auxDef_13500 V A → V.sheafIdealAlgHomDef D a (f • ω) →
    ∀ x, AuxNs1037 x (f * (K.eqn x * D'.eqn x * A.eqn x ^ a))

def sheafNumberFieldPlaceDef : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k)
  (D : V.X.IdealSheafData) (D' : (auxDef_13438 V).AuxNs84) (l : (auxDef_13438 V).AuxNs5602), AuxNs4531 D →
  sheafIdealAlgHomDef_2 D' D → D'.numberFieldNormLogDef_8 l → ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : (auxDef_13438 V).AuxStruct13 F) (c : F), P.pt ∉ Z → c ≠ 0 →
      {w | V.sheafNumberFieldAlgHomDef_2 D (c • fun i => P.aux_sym_42 (V.coord i / V.coord 0)) w}.Finite ∧ ∀ w : FinitePlace F,
        ¬ V.sheafNumberFieldAlgHomDef_2 D (c • fun i => P.aux_sym_42 (V.coord i / V.coord 0)) w.maximalIdeal →
          l F P (.inr w) ≤ Real.log (aux_sym_9762.bound (.inr w) N)

def AuxNs6124 : Prop := AuxNs5346 → sheafDef_24
def AuxNs4967 : Prop := AuxNs1423 → auxDef_8338 → auxDef_13547 → numberFieldDef_178 → numberFieldDef_103
def AuxNs2183 : Prop := AuxNs1230 → sheafNumberFieldMvpolyDef → AuxNs6167 → numberFieldDef_103 → numberFieldLogDef_13 →
  numberFieldFinrankNormDef_5 → AuxNs965 → sheafNumberFieldPlaceDef
def AuxNs5787 : Prop := AuxNs1230 → AuxNs6167 → numberFieldDef_145 → auxDef_14268 → numberFieldLogDef_13 → numberFieldFinrankNormDef_5 →
  AuxNs965 → AuxNs6223 → sheafDef_24 → numberFieldDef_103 → AuxNs1086 → AuxNs4374 →
    sheafNumberFieldPlaceDef → numberFieldFinrankFinsetDef_19 → sheafNumberFieldFinrankDef_2

end aux_sym_5167.AuxNs416
