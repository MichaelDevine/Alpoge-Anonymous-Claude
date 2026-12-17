module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41
public import Proofs.Sheaf.SheafNumberFieldFinrank3
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing TopologicalSpace aux_sym_5167.V.aux_sym_956 AuxNs4790

def numberFieldNormLogDef_3 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (q s : ℕ) (𝒜 : V.AuxStruct20 q s)
  (D : V.AuxNs84) (f : Fin (q + 1) → V.K) (l : V.AuxNs5602), (∀ i, D.auxDef_9563 (𝒜.U i) (f i)) →
  (∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F),
    ∃ i, 𝒜.auxDef_13083 P w i ∧ l F P w = -Real.log (w.norm (P.aux_sym_42 (f i)))) → D.numberFieldNormLogDef_8 l

def AuxNs6167 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (D : V.AuxNs84),
  ∃ l, D.numberFieldNormLogDef_8 l

def auxDef_14268 : Prop := ∀ (k : Type) [Field k] (V : AuxNs4790 k),
  (∀ ω, ω ≠ 0 → ∃ K : V.AuxNs84, K.auxDef_13528 ω) ∧ ∃ K : V.AuxNs84, K.AuxNs3658

def numberFieldLogDef_13 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (ι : Type) [Fintype ι]
  (D : ι → V.AuxNs84) (l : ι → V.AuxNs5602) (n : ι → ℤ) (f : V.K), (∀ i, (D i).numberFieldNormLogDef_8 (l i)) → f ≠ 0 →
  (∀ x, AuxNs1037 x (f * ∏ i, (D i).eqn x ^ n i)) → ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F), P.pt ∉ Z →
      Real.log (w.norm (P.aux_sym_42 f)) ≤ ∑ i, n i * l i F P w + Real.log (w.bound N)

def numberFieldFinrankNormDef_5 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (A : V.AuxNs84)
  (l : V.AuxNs5602) (M : ℕ) (σ : Fin M → V.K), A.numberFieldNormLogDef_8 l → (∀ i, A.AuxNs6166 1 (σ i)) →
  (∀ x, ∃ i, AuxNs5534 x (σ i * A.eqn x)) → ∃ (Z : Closeds V.X) (N : ℕ+) (C : ℝ), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), P.pt ∉ Z →
      (∀ w, |l F P w - Real.log (⨆ i, w.norm (P.aux_sym_42 (σ i)))| ≤ Real.log (w.bound N)) ∧
        |l.aux_decl_136 P - Height.logHeight (P.aux_sym_42 ∘ σ) / finrank k F| ≤ C

def numberFieldDef_178 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (A : V.AuxNs84) (m : ℕ)
  (σ : Fin (V.dim + 1) → V.K), A.auxDef_3255 m σ → A.AuxNs6264

def AuxNs5111 : Prop := ∀ (A : Type) [CommRing A] [IsRegularLocalRing A] (h : A) (n : ℕ)
  (y : Fin n → AdicCompletion (maximalIdeal A) A) (J : Finset (Fin n)), (n : WithBot ℕ∞) = ringKrullDim A →
  Ideal.span (Set.range y) = maximalIdeal _ → Associated (algebraMap A _ h) (∏ i ∈ J, y i) → HasNormalCrossings2 h

def AuxNs5346 : Prop := ∀ (k : Type) [Field k] (V : AuxNs4790 k) (D : V.AuxNs84) (Y : Scheme.{0}) (π : Y ⟶ V.X)
  [Etale π] (I : Y.IdealSheafData), Function.Surjective π → AuxNs4531 I →
  (∀ y : Y, ∃ (h : V.X.presheaf.stalk (π y)) (W : Y.affineOpens) (hy : y ∈ W.1), algebraMap _ V.K h = D.eqn (π y) ∧
    (I.ideal W).map (Y.presheaf.germ W.1 y hy).hom = Ideal.span {π.stalkMap y h}) → D.algHomDef_115

def AuxNs5790 : Prop := ∀ (k : Type) [Field k] (V : AuxNs4790 k) (U : V.X.affineOpens) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → (∀ f, (∀ x ∈ U.1, AuxNs1037 x f) → f ∈ O) →
    ∃ x ∈ U.1, AuxNs4911 O (algebraMap (V.X.presheaf.stalk x) V.K)

def AuxNs1896 : Prop := ∀ (k : Type) [Field k] (V : AuxNs4790 k) (O : ValuationSubring V.K) (x y : V.X),
  AuxNs4911 O (algebraMap (V.X.presheaf.stalk x) V.K) → AuxNs4911 O (algebraMap (V.X.presheaf.stalk y) V.K) → x = y

def AuxNs4007 : Prop := AuxNs1230 → numberFieldNormDef_3 → AuxNs5790 → AuxNs1896 → numberFieldNormLogDef_3
def AuxNs1316 : Prop := auxDef_8338 → numberFieldNormLogDef_3 → AuxNs6167
def AuxNs2182 : Prop := AuxNs4914 → AuxNs1423 → kaehlerLinIndepSumDef → AuxNs6223 →
  kaehlerAlgHomSumDef → auxDef_14268
def AuxNs5322 : Prop := AuxNs1230 → auxDef_8338 → auxDef_13547 → numberFieldNormDef_3 → numberFieldNormLogDef_2 →
  AuxNs965 → ∀ G, numberFieldNormDef G → numberFieldLogDef_13
def AuxNs736 : Prop := AuxNs1230 → auxDef_8338 → auxDef_13547 → numberFieldNormDef_3 → numberFieldNormLogDef_2 →
  AuxNs965 → ∀ G, numberFieldNormDef G → numberFieldFinrankNormDef_5
def AuxNs5638 : Prop := intermediateFieldLinIndepDef → auxDef_8338 → auxDef_13547 → AuxNs3617 → numberFieldDef_178

end aux_sym_5167.AuxNs416
