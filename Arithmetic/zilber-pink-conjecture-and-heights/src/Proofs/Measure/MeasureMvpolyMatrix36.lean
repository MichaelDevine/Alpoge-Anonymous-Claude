module

public import Proofs.Measure.MeasurableMeasureZmod4
public import Proofs.MvPolynomial.MvpolyPolySubmodule18
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLt2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

abbrev aux_sym_10603 : aux_sym_9450.aux_sym_384 dep → ℕ := fun β => β.1.2
variable {dep}
def aux_sym_325 (dep : ι → ℕ) (T : Finset ι) : Finset (aux_sym_9450.aux_sym_384 dep) :=
  Finset.univ.filter fun β => β.1.1 ∈ T
def aux_sym_6119 (p : ℕ) (dep : ι → ℕ) (N : ℝ) : Type :=
  {a : aux_sym_9450.aux_sym_87 dep // aux_sym_9450.aux_sym_10383 p 1 a < N}
theorem of_prime_lem_157 (p : ℕ) [Fact p.Prime] (N : ℝ) : Finite (aux_sym_6119 p dep N) :=
  Set.Finite.to_subtype (s := {a | aux_sym_9450.aux_sym_10383 p 1 a < N})
    ((aux_sym_9450.finsupp_le_lem_16
      (w := fun β : aux_sym_9450.aux_sym_384 dep => 1 / (p : ℝ) ^ β.1.2)
      (fun _ => one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Nat.Prime.pos Fact.out)) _)) N).subset
      (Set.setOf_subset_setOf.2 fun _ => le_of_lt))
instance (p : ℕ) [Fact p.Prime] (N : ℝ) : Fintype (aux_sym_6119 p dep N) :=
  @Fintype.ofFinite _ (of_prime_lem_157 p N)

structure aux_decl_146 (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [Algebra (aux_sym_7328 p) A]
    (T : aux_sym_9450.aux_sym_87 (aux_sym_9450.auxDef_1572 dep) →₀ A) (D : ℕ)
    (N : ℝ) where
  π : ∀ N : ℝ, aux_sym_9450.AuxStruct4 (aux_sym_7328 p) dep →ₗ[aux_sym_7328 p] aux_sym_9450.aux_sym_5392 p dep (aux_sym_7328 p) N
  e : (ι → ℤ) → aux_sym_9450.AuxStruct4 (aux_sym_7328 p) dep
  ϱ : aux_sym_9450.AuxStruct4 (aux_sym_7328 p) dep →ₐ[aux_sym_7328 p] A
  μ : aux_sym_9450.AuxStruct4 (aux_sym_7328 p) dep →ₐ[aux_sym_7328 p] A
  dist : aux_sym_9450.AuxNs172 p dep (aux_sym_7328 p) π e
  lift : aux_sym_9450.Lift p (aux_sym_7328 p) D T e ϱ fun β => μ (MvPolynomial.X β)
  bas : Module.Basis (aux_sym_6119 p dep N) (aux_sym_7328 p) (aux_sym_9450.aux_sym_5392 p dep (aux_sym_7328 p) N)
  aux_sym_4480 : ∀ a, bas a = π N (MvPolynomial.monomial a.1 1)

structure AuxNs2746 (dep : ι → ℕ) where
  p : ℕ
  [hp : Fact p.Prime]
  Ω : aux_sym_3844.{0} (aux_sym_7328 p)
  κ : ℝ
  X : AuxStruct92 p Ω (aux_sym_10603 dep) κ
  P : aux_sym_5591
  ok : P.AuxNs149 (aux_sym_10603 dep) κ
  aux_sym_4684 : ℕ
  m : AuxNs462 X P aux_sym_4684
  cut : P.R + P.Δ + 3 ≤ p
  h : aux_decl_146 p (dep := dep) m.a.T aux_sym_4684 P.N
attribute [instance] AuxNs2746.hp

namespace AuxNs2746
variable (S : AuxNs2746 dep)
def prodDef_64 : ℝ := ∏ β : aux_sym_9450.aux_sym_384 dep, (S.p : ℝ) ^ β.1.2
def aux_sym_9563 : ℕ := ⌈S.P.N⌉₊
def aux_sym_13 (t : aux_sym_9450.aux_sym_384 dep → ℕ) : Set (aux_sym_9450.aux_sym_384 dep → ℕ) :=
  {d | ∀ β, d β / S.p ^ S.aux_sym_4684 = t β}
def aux_decl_164 (t : aux_sym_9450.aux_sym_384 dep → ℕ) : S.m.N.Sub Unit := S.m.a.G.aux_sym_60 (S.aux_sym_13 t)
def AuxNs3684 (s : aux_sym_9450.aux_sym_384 dep → ℕ) (f : S.m.N.toAuxStruct26.subalgebraDef_25) : Prop :=
  ∀ d, f * S.m.a.G.π d = S.m.a.G.π (d + S.p ^ S.aux_sym_4684 • s) * f
def aux_sym_2733 (β : aux_sym_9450.aux_sym_384 dep) : S.m.N.toAuxStruct26.subalgebraDef_25 := S.h.μ (MvPolynomial.X β) ^ S.p ^ β.1.2
def aux_decl_255 : S.m.N.Sub Unit := Sub.linearMapComapDef_2 (S.h.μ (∏ β, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.aux_sym_9563))) ⊥
structure AuxStruct27 (t : aux_sym_9450.aux_sym_384 dep → ℕ) (C : ℝ) : Prop where
  low : ∀ β, 2 * S.P.Δ ≤ t β / (S.p : ℝ) ^ β.1.2
  high : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ
  mass : |S.prodDef_64 * aux_sym_6360 (S.aux_decl_164 t) - S.P.r| ≤ C * S.P.ε * S.P.r
  ker : S.prodDef_64 * aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255) ≤ C * S.P.ε * S.P.r
def auxDef_140 : Matrix Unit (aux_sym_6119 S.p dep S.P.N) S.m.N.toAuxStruct26.subalgebraDef_25 :=
  fun _ a => S.h.ϱ (MvPolynomial.monomial a.1 1)
def aux_sym_7112 (t : aux_sym_9450.aux_sym_384 dep → ℕ) (Z : S.Ω.Sub Unit) : S.m.N.Sub (aux_sym_6119 S.p dep S.P.N) :=
  (S.aux_decl_164 t).pow _ ⊓ Sub.matrixComapDef S.auxDef_140 (S.m.lift Z)
def aux_decl_364 (t : aux_sym_9450.aux_sym_384 dep → ℕ)
    (b : Submodule (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N)) :
    S.m.N.Sub (aux_sym_6119 S.p dep S.P.N) :=
  aux_decl_828 (b.map S.h.bas.equivFun.toLinearMap) (S.aux_decl_164 t)
def finsetCardDef_74 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y (fun β => z β.1.1) (aux_sym_4076 (aux_sym_325 dep T)) 0 ((aux_sym_325 dep T).card * S.P.A - θ) ⊔
    S.X.AuxStruct4 S.P
def submoduleFinsetDef_7 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    Submodule (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N) :=
  aux_sym_9450.aux_decl_558 S.p dep (aux_sym_7328 S.p) S.P.N
    (aux_sym_9450.submoduleComapDef dep (aux_sym_7328 S.p) (aux_sym_9450.wittDef_21 S.p (aux_sym_7328 S.p) z)
      (aux_sym_9450.aux_sym_5845 T) θ)
def nnrealDef_58 (ω : ι → ℝ≥0) (γ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y 0 0 (fun β => ω β.1.1) γ ⊔ S.X.AuxStruct4 S.P
def submoduleNnrealDef_9 (ω : ι → ℝ≥0) (γ : ℝ) :
    Submodule (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N) :=
  aux_sym_9450.aux_decl_558 S.p dep (aux_sym_7328 S.p) S.P.N
    (aux_sym_9450.submoduleDef_41 S.p dep (aux_sym_7328 S.p) (fun l => ω l) γ)
end AuxNs2746

def AuxNs6098 (dep : ι → ℕ) (Q : AuxNs2746 dep → ℝ → Prop) : Prop :=
  ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ S : AuxNs2746 dep, S.P.ε ≤ ε₀ → Q S C

end aux_sym_4249.AuxNs4096.AuxNs5507
