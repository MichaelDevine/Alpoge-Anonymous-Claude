module
public import Proofs.Scheme.SchemeSheafNumberField3
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter aux_sym_5167.V.aux_sym_956

abbrev aux_sym_9762 (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F

namespace aux_sym_9762
variable {F : Type} [Field F] [NumberField F]

def norm : aux_sym_9762 F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x

def aux_sym_4393 : aux_sym_9762 F → ℝ
  | .inl _ => 0
  | .inr v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def bound (w : aux_sym_9762 F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹

def auxDef_100 {k : Type} [Field k] [NumberField k] [Algebra k F] (w : aux_sym_9762 F) (v : aux_sym_9762 k) : Prop :=
  ∀ c : k, w.norm (algebraMap k F c) < 1 ↔ v.norm c < 1
end aux_sym_9762

def numberFieldFinrankLogDef_100 (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] : ℝ :=
  Real.log |(discr F : ℝ)| / finrank k F - Real.log |(discr k : ℝ)|

def IsPartOfParameters2 {R : Type} [CommRing R] [IsLocalRing R] {r : ℕ} (z : Fin r → R) : Prop :=
  (∀ i, z i ∈ maximalIdeal R) ∧ ∀ c : Fin r → R, ∑ i, c i * z i ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R

def HasNormalCrossings2 {A : Type} [CommRing A] [IsLocalRing A] (h : A) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (_ : Algebra A R),
    Module.Flat A R ∧ Algebra.FormallySmooth A R ∧ (maximalIdeal A).map (algebraMap A R) = maximalIdeal R ∧
      ∃ (r : ℕ) (z : Fin r → AdicCompletion (maximalIdeal R) R), IsPartOfParameters2 z ∧
        Associated (algebraMap R _ (algebraMap A R h)) (∏ i, z i)

structure AuxNs4790 (k : Type) [Field k] : Type 1 where
  X : Scheme.{0}
  toBase : X ⟶ Spec (CommRingCat.of k)
  [isIntegral : IsIntegral X]
  [isProper : IsProper toBase]
  dim : ℕ
  [smooth : SmoothOfRelativeDimension dim toBase]
  [algebra : Algebra k X.functionField]
  algebraMap_eq : algebraMap k X.functionField =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ toBase.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

attribute [instance] AuxNs4790.isIntegral AuxNs4790.isProper AuxNs4790.smooth AuxNs4790.algebra

namespace AuxNs4790
variable {k : Type} [Field k] (V : AuxNs4790 k)

abbrev K : Type := V.X.functionField

structure AuxStruct13 (F : Type) [Field F] [Algebra k F] where
  pt : V.X
  eval : V.X.presheaf.stalk pt →+* F
  isLocalHom : IsLocalHom eval
  eval_const : ∀ c a, algebraMap _ V.K a = algebraMap k V.K c → eval a = algebraMap k F c

variable {V}

def AuxStruct13.aux_sym_42 {F : Type} [Field F] [Algebra k F] (P : V.AuxStruct13 F) : V.K → F :=
  Function.extend (algebraMap (V.X.presheaf.stalk P.pt) V.K) P.eval 0

def AuxNs5534 (x : V.X) (f : V.K) : Prop := f ≠ 0 ∧ AuxNs1037 x f ∧ AuxNs1037 x f⁻¹

def aux_decl_704 (U : V.X.affineOpens) {s : ℕ} (t : Fin s → V.K) : Prop :=
  ∀ f, (∀ x ∈ U.1, AuxNs1037 x f) ↔ f ∈ Algebra.adjoin k (Set.range t)

def aux_sym_245 (z : Fin V.dim → V.K) : ⋀[V.K]^V.dim Ω[V.K⁄k] :=
  exteriorPower.ιMulti V.K V.dim fun i => KaehlerDifferential.D k V.K (z i)

def sumDef_84 (x : V.X) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∃ (T : ℕ) (c : Fin T → V.K) (z : Fin T → Fin V.dim → V.K), (∀ a, AuxNs1037 x (c a)) ∧
    (∀ a i, AuxNs1037 x (z a i)) ∧ ω = ∑ a, c a • aux_sym_245 (z a)

variable (V) in
structure AuxNs84 where
  eqn : V.X → V.K
  locally : ∀ x, ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U, AuxNs5534 y (eqn x / eqn y)

namespace AuxNs84
variable (D : V.AuxNs84)

def auxDef_9563 (U : V.X.affineOpens) (f : V.K) : Prop := ∀ x ∈ U.1, AuxNs5534 x (f / D.eqn x)

def aux_decl_382 : Set V.X := {x | ¬ AuxNs5534 x (D.eqn x)}

def AuxNs6166 (m : ℕ) (f : V.K) : Prop := ∀ x, AuxNs1037 x (f * D.eqn x ^ m)

def AuxNs6264 : Prop :=
  ∃ c > (0 : ℝ), ∃ᶠ m : ℕ in atTop, c * m ^ V.dim ≤ finrank k (Submodule.span k {f | D.AuxNs6166 m f})

def auxDef_13528 (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ω ≠ 0 ∧ ∀ x f, sumDef_84 x (f • ω) ↔ AuxNs1037 x (f * D.eqn x)

def AuxNs3658 : Prop := ∃ ω, D.auxDef_13528 ω

def algHomDef_115 : Prop := ∀ x : V.X, IsClosed ({x} : Set V.X) →
  ∃ h : V.X.presheaf.stalk x, algebraMap _ V.K h = D.eqn x ∧ HasNormalCrossings2 h
end AuxNs84

variable (V) in
def AuxNs5602 : Type 1 := ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.AuxStruct13 F → aux_sym_9762 F → ℝ

def AuxNs84.numberFieldNormLogDef_8 (D : V.AuxNs84) (l : V.AuxNs5602) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧ D.auxDef_9563 U f ∧
    aux_decl_704 U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F),
      P.pt ∈ U.1 → P.pt ∉ D.aux_decl_382 → (∀ j, w.norm (P.aux_sym_42 (t j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.aux_sym_42 f))| ≤ Real.log (w.bound N')

namespace AuxNs5602
variable (l : V.AuxNs5602) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F)

def aux_decl_136 : ℝ := (∑ᶠ w, l F P w) / finrank k F

variable [NumberField k] (S : Finset (aux_sym_9762 k))

def sumDef_4 : ℝ := (∑ᶠ (w : aux_sym_9762 F) (_ : ∃ v ∈ S, w.auxDef_100 v), l F P w) / finrank k F

def finrankSumDef : ℝ := (∑ᶠ (w : aux_sym_9762 F) (_ : ∀ v ∈ S, ¬ w.auxDef_100 v), min (l F P w) w.aux_sym_4393) / finrank k F
end AuxNs5602

end AuxNs4790
end aux_sym_5167.AuxNs416
