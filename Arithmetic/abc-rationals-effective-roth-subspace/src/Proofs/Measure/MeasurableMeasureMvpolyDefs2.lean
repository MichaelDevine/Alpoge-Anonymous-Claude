import Proofs.ZMod.ZmodPrimeLog5
import Proofs.Measure.MeasurableMeasureSubalgebraIff
import Proofs.Measure.MeasurableMeasureZmod2
import Proofs.Measure.MeasureMvpolyMatrix8
import Proofs.WittVector.WittNumberFieldMvpoly52
import Proofs.Submodule.FinrankSubmoduleZmod2
import Proofs.Measure.MeasureFilterNnreal5
import Proofs.WittVector.WittMvpolySubmodule34

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.aux_sym_3844 aux_sym_4249.AuxStruct26
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_7328 AuxNs34 aux_sym_4076 AuxNs3239 AuxNs218 AuxStruct337 AuxStruct92 aux_sym_5591 aux_sym_2167 aux_sym_10603 aux_sym_325)
open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_87 aux_sym_384 AuxStruct4 wittDef_21 aux_sym_10383 AuxNs172 submoduleDef_41 submoduleComapDef aux_sym_5845)

section Blocks
variable (p : ℕ) [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
structure aux_decl_398 (Ω : aux_sym_3844.{0} (aux_sym_7328 p)) (j : B → ℕ) (κ : ℝ) extends AuxStruct92 p Ω j κ where
  Ξ : B → ℝ → Ω.Sub Unit
  aux_sym_10934 : ∀ β c, C.AuxNs6352 (Ξ β c)
  inf_le : ∀ β a a', C.cell {ω | a ≤ (ω β).1} ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a' ≤ Ξ β (a + a')
  tail : ∀ β (E : Set (AuxNs34 B)) (c s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) →
    aux_sym_6360 (C.cell E ⊓ Ξ β c) ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

variable {p} {j : B → ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ}
structure AuxNs4154 {M : aux_sym_3844.{0} (aux_sym_7328 p)} {c : ℕ} (w : AuxNs218 M j c) (s : ℕ) (η : ℝ) where
  N : aux_sym_3844.{0} (aux_sym_7328 p)
  a : AuxStruct337 N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  length : ∀ S, aux_sym_6360 S ≤ aux_sym_6360 (lift S) ∧ aux_sym_6360 (lift S) ≤ (1 + η) * aux_sym_6360 S
  aux_sym_6678 : ∀ S, w.G.AuxNs427 S → a.G.AuxNs427 (lift S)
  le_lift : ∀ d, a.G.aux_sym_60 {d} ≤ lift (w.G.aux_sym_60 {h | ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s})
  lift_le : ∀ H, lift (w.G.aux_sym_60 H) ≤ a.G.aux_sym_60 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.aux_sym_60 {d}).linearMapDef_4 (aux_sym_2167 a.T ε) ≤ lift ((w.G.aux_sym_60 {h | ∀ β, h β * p ^ j β ≤ d β + s}).linearMapDef_4 (w.U ε).1)

structure AuxNs107 (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) (η : ℝ) {N : aux_sym_3844.{0} (aux_sym_7328 p)} (G : AuxNs3239 N (B → ℕ))
    (τ : (B → ℕ) → B → ℝ) (r : ℝ) where
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.AuxNs187 P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  fld_2696 : ∀ S, lift (S ⊓ X.M P ⊔ X.AuxNs187 P) = lift S
  length : ∀ S, aux_sym_6360 (lift S) - (aux_sym_6360 (S ⊓ X.M P) - aux_sym_6360 (S ⊓ X.AuxNs187 P)) ∈ Set.Icc 0 η
  aux_sym_6678 : ∀ S, X.C.AuxNs6352 S → G.AuxNs427 (lift S)
  top : ∀ d, G.π d ≠ 0 → ∀ β, τ d β ≤ P.R + P.Δ + r
  le_lift : ∀ d, G.aux_sym_60 {d} ≤ lift (X.C.cell (P.aux_sym_7723 ∩ {ω | ∀ β, |P.y ω β - τ d β| ≤ r}))
  lift_le : ∀ E, MeasurableSet E → lift (X.C.cell E) ≤ G.aux_sym_60 {d | ∃ ω ∈ E ∩ P.aux_sym_7723, ∀ β, |P.y ω β - τ d β| ≤ r}

structure FinsetSumStruct2 (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) (D : ℕ) (η : ℝ) where
  N : aux_sym_3844.{0} (aux_sym_7328 p)
  a : AuxStruct337 N j
  L : AuxNs107 X P η a.G (AuxNs4096.AuxNs5507.aux_sym_8177 p j D) 2
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - AuxNs4096.AuxNs5507.aux_sym_8177 p j D d β) →
    (a.G.aux_sym_60 {d}).linearMapDef_4 (aux_sym_2167 a.T (wittDef_21 p (aux_sym_7328 p) z)) ≤ L.lift (X.Y z (aux_sym_4076 T) 0 c)
end Blocks

section AuxNs6835
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
def auxDef_8919 (p : ℕ) (t : aux_sym_384 dep → ℕ) (β : aux_sym_384 dep) : ℝ := t β / (p : ℝ) ^ β.1.2
def sumDef_110 (p : ℕ) (ω : ι → ℝ) (t : aux_sym_384 dep → ℕ) : ℝ := ∑ β, ω β.1.1 * auxDef_8919 p t β

structure AuxStruct160 (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) where
  N : aux_sym_3844.{0} (aux_sym_7328 p)
  G : AuxNs3239 N (aux_sym_384 dep → ℕ)
  ϱ : AuxStruct4 (aux_sym_7328 p) dep →ₐ[aux_sym_7328 p] N.toAuxStruct26.subalgebraDef_25
  ν : aux_sym_384 dep → N.toAuxStruct26.subalgebraDef_25
  r : aux_sym_384 dep → aux_sym_87 dep →₀ N.toAuxStruct26.subalgebraDef_25
  generator : ∀ β, ϱ (MvPolynomial.X β) = ν β + (r β).sum fun _ f => f
  aux_sym_8187 : ∀ β t, ν β * G.π t = G.π (t + Pi.single β 1) * ν β
  fld_1291 : ∀ β s t, r β s * G.π t = G.π (t + s) * r β s
  aux_sym_8281 : ∀ β, ∀ s ∈ (r β).support,
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ aux_sym_10383 p 1 s = 1 / (p : ℝ) ^ β.1.2
  commute : ∀ β β' s s', Commute (ν β) (ν β') ∧ Commute (ν β) (r β' s') ∧ Commute (r β s) (r β' s')

namespace AuxStruct160
variable (Z : AuxStruct160 p dep)
def box (a a' : ℝ) : Z.N.Sub Unit := Z.G.aux_sym_60 {t | ∀ β, a ≤ auxDef_8919 p t β ∧ auxDef_8919 p t β < a'}
def kernel (h : ℕ) : Z.N.Sub Unit :=
  Sub.linearMapComapDef_2 ((Finset.univ : Finset (aux_sym_384 dep)).toList.map fun β => Z.ν β ^ (p ^ β.1.2 * h)).prod ⊥
structure aux_sym_5890 (h : ℕ) where
  π : aux_sym_87 dep →₀ Z.N.toAuxStruct26.subalgebraDef_25
  degree : ∀ a t, π a * Z.G.π t ≠ 0 → ∀ l, aux_sym_10383 p (aux_sym_5845 {l}) a = ∑ β ∈ aux_sym_325 dep {l}, auxDef_8919 p t β
  linear : ∀ β a, aux_sym_10383 p 1 a ≤ h →
    π a * Z.ϱ (MvPolynomial.X β) = if a β = 0 then 0 else π (a - Finsupp.single β 1)
  short : ∀ (H : Set (aux_sym_384 dep → ℕ)) (S : Z.N.Sub Unit), (∀ t ∈ H, ∀ β, auxDef_8919 p t β ≤ h) → S ≤ Z.G.aux_sym_60 H →
    (∀ t ∈ H, S.linearMapDef_4 (π (Finsupp.equivFunOnFinite.symm t)) = ⊥) → aux_sym_6360 S ≤ aux_sym_6360 (Z.G.aux_sym_60 H ⊓ Z.kernel h)
end AuxStruct160

variable {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ}
structure AuxNs1353 (X : AuxStruct92 p Ω (aux_sym_10603 dep) κ) (P : aux_sym_5591) (η : ℝ) (e : (ι → ℤ) → AuxStruct4 (aux_sym_7328 p) dep)
    extends AuxStruct160 p dep where
  L : AuxNs107 X P η G (auxDef_8919 p) 3
  point : ∀ (z : ι → ℤ) (T : Finset (aux_sym_384 dep)) t (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - auxDef_8919 p t β) →
    (G.aux_sym_60 {t}).linearMapDef_4 (ϱ (e z)) ≤ L.lift (X.Y (fun β => z β.1.1) (aux_sym_4076 T) 0 c)
  last : ∀ β, ∃ f : Polynomial (aux_sym_7328 p), f.coeff 0 = 1 ∧ ∀ t (c : ℝ), c ≤ P.A + P.Δ - 6 - auxDef_8919 p t β →
    (G.aux_sym_60 {t}).linearMapDef_4 (Polynomial.aeval (ν β ^ p ^ β.1.2) f) ≤ L.lift (X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 c)

def aux_sym_2394 (X : AuxStruct92 p Ω (aux_sym_10603 dep) κ) (P : aux_sym_5591) : AuxNs4792 ι (ι → ℤ) → Ω.Sub Unit
  | .t z T θ => X.M P ⊓ X.Y (fun β => z β.1.1) (aux_sym_4076 (aux_sym_325 dep T)) 0 ((aux_sym_325 dep T).card * P.A - θ * P.N) ⊔ X.AuxStruct4 P
  | .c ω γ => X.M P ⊓ X.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ X.AuxStruct4 P
def AuxNs1353.aux_decl_200 {X : AuxStruct92 p Ω (aux_sym_10603 dep) κ} {P : aux_sym_5591} {η : ℝ} {e : (ι → ℤ) → AuxStruct4 (aux_sym_7328 p) dep}
    (Z : AuxNs1353 X P η e) : AuxNs4792 ι (ι → ℤ) → Z.N.Sub Unit
  | .t z T θ => (Z.G.aux_sym_60 {t | ∑ β ∈ aux_sym_325 dep T, (auxDef_8919 p t β - P.Δ + 6) ≤ θ * P.N}).linearMapDef_4 (Z.ϱ (e z)) ⊔
      Z.L.lift (X.AuxStruct4 P)
  | .c ω γ => Z.L.lift (aux_sym_2394 X P (.c ω γ))
def AuxNs331 : AuxNs4792 ι (ι → ℤ) → Prop
  | .t _ T _ => T.Nonempty
  | .c ω _ => ∀ l, ω l ≤ 1
def aux_sym_1710 (e : ℝ) : AuxNs4792 ι (ι → ℤ) → AuxNs4792 ι (ι → ℤ)
  | .t z T θ => .t z T (θ + e)
  | .c ω γ => .c ω (γ - e)
def submodulePrimeDef_2 (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N N' : ℝ) :
    aux_sym_7815 (AuxNs4792 ι (ι → ℤ)) → Submodule (aux_sym_7328 p) (AuxStruct4 (aux_sym_7328 p) dep)
  | .atom (.t z T θ) => submoduleComapDef dep (aux_sym_7328 p) (wittDef_21 p (aux_sym_7328 p) z) (aux_sym_5845 T) (θ * N) ⊓ submoduleDef_41 p dep (aux_sym_7328 p) 1 N'
  | .atom (.c ω γ) => submoduleDef_41 p dep (aux_sym_7328 p) (fun l => (ω l : ℝ)) (γ * N) ⊓ submoduleDef_41 p dep (aux_sym_7328 p) 1 N'
  | .sup x y => submodulePrimeDef_2 p dep N N' x ⊓ submodulePrimeDef_2 p dep N N' y
  | .inf x y => submodulePrimeDef_2 p dep N N' x ⊔ submodulePrimeDef_2 p dep N N' y
end AuxNs6835

def aux_sym_161 (b n : ℕ) (a e σ : ℝ) : aux_sym_5591 :=
  ⟨n * a * σ, e / (2 * b) / (n * a) * σ, e / (2 * b) * (e / (2 * b) / (n * a) * σ), σ ^ 2, e / (2 * b), 1, (a - 1) * σ⟩
def expCardProdDef {ι : Type} [Fintype ι] (dep : ι → ℕ) (n : ℕ) (a e : ℝ) : ℝ :=
  (∏ β : aux_sym_384 dep, Real.exp (-(n * a) ^ 2 / (2 * (β.1.2 + 1))) *
    ((e / (2 * Fintype.card (aux_sym_384 dep))) ^ 2 / (n * a)) ^ 2 / (8 * (β.1.2 + 1))) / 2

structure AuxNs6858 (b n : ℕ) (a e σ : ℝ) : Prop where
  blocks : 1 ≤ b
  order : 1 ≤ n
  aux_sym_10411 : 0 < e ∧ e ≤ 1 / 4
  tail : 3 ≤ a ∧ 6 * (b : ℝ) ≤ Real.exp ((a - 1) ^ 2 / 4)
  aux_sym_9646 : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ

structure PrimeDistCardStruct (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ) where
  depth : ∀ l, 0 < dep l ∧ dep l ≤ n
  sizes : AuxNs6858 (Fintype.card (aux_sym_384 dep)) n a e σ
  prime : σ ^ 3 ≤ p
  Ω : aux_sym_3844.{0} (aux_sym_7328 p)
  X : aux_decl_398 p Ω (aux_sym_10603 dep) (σ ^ 2)
  E : (ι → ℤ) → AuxStruct4 (aux_sym_7328 p) dep
  dist : ∃ π, AuxNs172 p dep (aux_sym_7328 p) π E
  Z : AuxNs1353 X.toAuxStruct92 (aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ) (1 / (4 * σ)) E

def primeCardDef_3 (Q : ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ), PrimeDistCardStruct p dep n a e σ → ℝ → aux_sym_5591 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ)
    (S : PrimeDistCardStruct p dep n a e σ), Q p ι dep n a e σ S (Fintype.card (aux_sym_384 dep)) (aux_sym_161 (Fintype.card (aux_sym_384 dep)) n a e σ)

end aux_sym_5167.AuxNs6095
