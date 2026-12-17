module

public import Proofs.Measure.MeasureMatrixFinrankDefs2
public import Proofs.MvPolynomial.MvpolyPolySubmodule18

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

abbrev aux_sym_7328 (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)

section AuxNs896
variable {B : Type} [Fintype B]
abbrev AuxNs34 (B : Type) : Type := B → ℝ × ℝ
def aux_sym_8265 (j : B → ℕ) (κ : ℝ) : Measure (AuxNs34 B) := Measure.pi fun β =>
  (gaussianReal 0 ((j β + 1) * κ).toNNReal).prod (gaussianReal 0 ((j β + 1) * κ).toNNReal)
def aux_sym_378 (s t : B → ℝ≥0) (ω : AuxNs34 B) : ℝ := ∑ β, (s β * (ω β).1 + t β * (ω β).2)
def aux_sym_4028 (ω : AuxNs34 B) (β : B) : ℝ := (ω β).1 + (ω β).2
def aux_sym_4076 [DecidableEq B] (T : Finset B) : B → ℝ≥0 := fun β => if β ∈ T then 1 else 0

structure aux_sym_5591 where
  A : ℝ
  N : ℝ
  Δ : ℝ
  R : ℝ
  ε : ℝ
  r : ℝ
  s : ℝ

namespace aux_sym_5591
variable (P : aux_sym_5591)
def aux_sym_2331 : Set (AuxNs34 B) := {ω | ∀ β, P.A ≤ aux_sym_4028 ω β ∧ 0 ≤ (ω β).2}
def aux_sym_2339 : Set (AuxNs34 B) := P.aux_sym_2331 ∩ ({ω | ∃ β, P.A + P.Δ ≤ aux_sym_4028 ω β} ∪ {ω | P.N ≤ ∑ β, (ω β).2})
def auxDef_3263 : Set (AuxNs34 B) := {ω | ∀ β, P.A ≤ aux_sym_4028 ω β ∧ aux_sym_4028 ω β < P.A + P.Δ}
def aux_sym_7723 : Set (AuxNs34 B) := P.auxDef_3263 ∩ {ω | ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < P.R}
def y (ω : AuxNs34 B) (β : B) : ℝ := P.A + P.Δ - (ω β).1
def auxDef_858 (G : Set (B → ℝ)) : Set (AuxNs34 B) := P.auxDef_3263 ∩ {ω | (fun β => (ω β).2) ∈ G}
def auxDef_7819 (G : Set (B → ℝ)) : Set (AuxNs34 B) := P.auxDef_3263 ∩ {ω | P.y ω ∈ G}
structure AuxNs149 (j : B → ℕ) (κ : ℝ) : Prop where
  ε_pos : 0 < P.ε
  aux_sym_4997 : 100 * (Fintype.card B + 1) * P.ε ≤ 1
  aux_sym_4008 : P.Δ = P.ε * P.N
  aux_sym_7269 : 8 ≤ P.ε * P.Δ
  aux_sym_8143 : 0 < P.A
  fld_1518 : 5 * P.N ≤ P.R
  r_pos : 0 < P.r
  measurable_fld_4 : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(aux_sym_8265 j κ).real (P.auxDef_858 G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  measurable_fld_6 : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(aux_sym_8265 j κ).real (P.auxDef_7819 G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  tail : (aux_sym_8265 j κ).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  fld_1114 : 0 ≤ P.s
  aux_sym_10411 : ∀ β, P.s ≤ (P.A + P.Δ) / (j β + 1) - 5 * P.N - 15
  small : Real.exp (-P.s ^ 2 / (4 * κ)) * (3 * P.N) ^ Fintype.card B ≤ P.ε ^ 2 * P.Δ ^ Fintype.card B
end aux_sym_5591

def aux_sym_8954 (τ : B → ℝ) (c N : ℝ) : Set (B → ℝ) := {x | (∀ β, 0 ≤ x β) ∧ ∑ β, x β < N ∧ ∑ β, τ β * x β ≤ c}
def auxDef_11378 (B : Type) [Fintype B] (N : ℝ) : Set (B → ℝ) := aux_sym_8954 0 0 N
end AuxNs896

section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]

structure AuxStruct92 (Ω : aux_sym_3844.{0} (aux_sym_7328 p)) (j : B → ℕ) (κ : ℝ) where
  C : AuxNs3234 (AuxNs34 B) (Ω.Sub Unit)
  law : C.ν = aux_sym_8265 j κ
  Y : (B → ℤ) → (B → ℝ≥0) → (B → ℝ≥0) → ℝ → Ω.Sub Unit
  aux_sym_6181 : ∀ s t c, Y 0 s t c = C.cell {ω | c ≤ aux_sym_378 s t ω}
  fix : ∀ z s t c, s ≤ t → Y z s t c = Y 0 s t c
  move : ∀ z, ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, aux_sym_6360 (g S) = aux_sym_6360 S) ∧ ∀ s t c, g (Y 0 s t c) = Y z s t c
  aux_sym_4770 : ∀ β c (F : Set (B → ℝ)), MeasurableSet F →
    Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c =
      Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (aux_sym_4028 ⁻¹' F) ⊔
        Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (aux_sym_4028 ⁻¹' F)ᶜ
  meet : ∀ β (E : Set (AuxNs34 B)) (a a' s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') →
    aux_sym_6360 (C.cell E ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a') ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

abbrev auxDef_1572 (j : B → ℕ) : B → ℕ := fun β => j β + 1

variable {p} {j : B → ℕ}
abbrev aux_sym_2167 {A : Type} [Ring A] [Algebra (aux_sym_7328 p) A] (T : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ A) (ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) : A :=
  aux_sym_9450.val T ε

namespace AuxStruct92
variable {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ} (X : AuxStruct92 p Ω j κ)
def e : Set (AuxNs34 B) → Ω.toAuxStruct26.subalgebraDef_25 := (measurable_iff_lem X.C).choose
def aux_sym_5190 (D : ℕ) (k : B → ℤ) : Set (AuxNs34 B) := {ω | ∀ β, ⌊(ω β).1 * (p : ℝ) ^ D⌋ = k β}
def M (P : aux_sym_5591) : Ω.Sub Unit := X.C.cell P.aux_sym_2331
def AuxStruct4 (P : aux_sym_5591) : Ω.Sub Unit := X.C.cell P.aux_sym_2339
def AuxNs187 (P : aux_sym_5591) : Ω.Sub Unit := X.C.cell (P.aux_sym_2331 \ P.aux_sym_7723)
def aux_sym_7933 (P : aux_sym_5591) : ℝ := AuxStruct315.rel (X.M P) (X.AuxStruct4 P)
def auxDef_4079 (D : ℕ) (F : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p) → Ω.toAuxStruct26.subalgebraDef_25) : Prop :=
  ∀ k k' : B → ℤ, ∃ co : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ Ω.toAuxStruct26.subalgebraDef_25,
    (∀ I ∈ co.support, ∀ β, (aux_sym_9450.aux_sym_8248 p I β : ℤ) = (k β - k' β) * p ^ j β) ∧
    ∀ ξ, X.e (aux_sym_5190 (p := p) D k') * F ξ * X.e (aux_sym_5190 (p := p) D k) = aux_sym_2167 co ξ
end AuxStruct92

structure AuxNs4275 {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ} (X : AuxStruct92 p Ω j κ) (D c : ℕ) where
  U : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p) → Ω.toAuxStruct26.subalgebraDef_25ˣ
  zero : U 0 = 1
  poly : X.auxDef_4079 D fun ξ => (U ξ).1
  fld_1833 : X.auxDef_4079 D fun ξ => (U ξ)⁻¹.1
  measurable_fld : ∀ ξ (F : Set (B → ℝ)), MeasurableSet F → Commute (U ξ).1 (X.e (aux_sym_4028 ⁻¹' F))
  fld_968 : ∀ ξ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).linearMapDef_4 (U ξ).1 = X.C.cell {ω | a ≤ (ω β).2}
  aux_sym_7843 : ∀ ξ ε β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).1}).linearMapDef_4 ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 ≤
    X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1}
  pt : ∀ (z : B → ℤ) (T : Finset B) (a : ℝ), (X.Y 0 (aux_sym_4076 T) 0 a).linearMapDef_4 (U (aux_sym_9450.wittDef_21 p (aux_sym_7328 p) z)).1 ≤
    X.Y z (aux_sym_4076 T) 0 (a - c / (p : ℝ) ^ D)

structure AuxNs218 (M : aux_sym_3844.{0} (aux_sym_7328 p)) (j : B → ℕ) (c : ℕ) where
  G : AuxNs3239 M (B → ℕ)
  U : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p) → M.toAuxStruct26.subalgebraDef_25ˣ
  zero : U 0 = 1
  co : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ M.toAuxStruct26.subalgebraDef_25
  aux_sym_9011 : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ M.toAuxStruct26.subalgebraDef_25
  U_eq : ∀ ξ, (U ξ).1 = aux_sym_2167 co ξ
  inv_eq : ∀ ξ, (U ξ)⁻¹.1 = aux_sym_2167 aux_sym_9011 ξ
  hom : ∀ I h h', G.π h' * co I * G.π h ≠ 0 ∨ G.π h' * aux_sym_9011 I * G.π h ≠ 0 →
    ∀ β, h' β * p ^ j β = h β * p ^ j β + aux_sym_9450.aux_sym_8248 p I β
  aux_sym_7843 : ∀ ξ ε h h' β, h β + c < h' β → G.π h' * ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 * G.π h = 0

structure AuxStruct337 (N : aux_sym_3844.{0} (aux_sym_7328 p)) (j : B → ℕ) where
  G : AuxNs3239 N (B → ℕ)
  T : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ N.toAuxStruct26.subalgebraDef_25
  rep : aux_sym_9450.AuxNs5071 p (aux_sym_7328 p) T
  fld_1186 : ∀ I d, T I * G.π d = G.π (d + aux_sym_9450.aux_sym_8248 p I) * T I

structure AuxNs2314 {M : aux_sym_3844.{0} (aux_sym_7328 p)} {c : ℕ} (w : AuxNs218 M j c) (s : ℕ) (η : ℝ) where
  N : aux_sym_3844.{0} (aux_sym_7328 p)
  a : AuxStruct337 N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  fld_1967 : ∀ S, aux_sym_6360 S ≤ aux_sym_6360 (lift S)
  aux_sym_5371 : ∀ S, aux_sym_6360 (lift S) ≤ (1 + η) * aux_sym_6360 S
  aux_sym_6609 : ∀ d, a.G.aux_sym_60 {d} ≤ lift (w.G.aux_sym_60 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s})
  aux_sym_4507 : ∀ H : Set (B → ℕ),
    lift (w.G.aux_sym_60 H) ≤ a.G.aux_sym_60 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.aux_sym_60 {d}).linearMapDef_4 (aux_sym_2167 a.T ε) ≤
    lift ((w.G.aux_sym_60 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).linearMapDef_4 (w.U ε).1)

def aux_sym_8177 (p : ℕ) (j : B → ℕ) (D : ℕ) (d : B → ℕ) (β : B) : ℝ := d β / (p : ℝ) ^ (D + j β)

structure AuxNs462 {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ} (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) (D : ℕ) where
  N : aux_sym_3844.{0} (aux_sym_7328 p)
  a : AuxStruct337 N j
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.AuxNs187 P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  fld_2696 : ∀ S, lift (S ⊓ X.M P ⊔ X.AuxNs187 P) = lift S
  lift_top : lift ⊤ = ⊤
  fld_1967 : ∀ S, aux_sym_6360 (S ⊓ X.M P) - aux_sym_6360 (S ⊓ X.AuxNs187 P) ≤ aux_sym_6360 (lift S)
  aux_sym_5371 : ∀ S, aux_sym_6360 (lift S) ≤ aux_sym_6360 (S ⊓ X.M P) - aux_sym_6360 (S ⊓ X.AuxNs187 P) + P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  top : ∀ d, a.G.π d ≠ 0 → ∀ β, aux_sym_8177 p j D d β ≤ P.R + P.Δ + 2
  aux_sym_4615 : ∀ d, a.G.aux_sym_60 {d} ≤ lift (X.C.cell (P.aux_sym_7723 ∩ {ω | ∀ β, |P.y ω β - aux_sym_8177 p j D d β| ≤ 2}))
  aux_sym_10040 : ∀ E, MeasurableSet E →
    lift (X.C.cell E) ≤ a.G.aux_sym_60 {d | ∃ ω ∈ E ∩ P.aux_sym_7723, ∀ β, |P.y ω β - aux_sym_8177 p j D d β| ≤ 2}
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - aux_sym_8177 p j D d β) →
    (a.G.aux_sym_60 {d}).linearMapDef_4 (aux_sym_2167 a.T (aux_sym_9450.wittDef_21 p (aux_sym_7328 p) z)) ≤ lift (X.Y z (aux_sym_4076 T) 0 c)
end Geometry

end aux_sym_4249.AuxNs4096.AuxNs5507
