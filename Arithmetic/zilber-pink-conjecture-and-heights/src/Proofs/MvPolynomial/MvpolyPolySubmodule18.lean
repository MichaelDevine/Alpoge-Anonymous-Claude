module
public import Proofs.WittVector.WittMvpolySubmodule124

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def auxDef_1572 (dep : ι → ℕ) : aux_sym_384 dep → ℕ := fun β => β.1.2 + 1

def aux_sym_10383 (ω : ι → ℝ) (a : aux_sym_87 dep) : ℝ := Finsupp.weight (fun β => ω β.1.1 / (p : ℝ) ^ β.1.2) a

def aux_decl_372 (a : aux_sym_87 dep) : ℝ := Finsupp.weight (fun β => (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2) a

section
variable (dep) (K : Type) [CommRing K]
def submoduleDef_87 (ω : ι → ℝ) (γ : ℝ) : Submodule K (AuxStruct4 K dep) := restrictSupport K {a | aux_sym_10383 p ω a ≤ γ}
def submoduleDef_105 (ω : ι → ℝ) (γ : ℝ) : Submodule K (AuxStruct4 K dep) := restrictSupport K {a | aux_sym_10383 p ω a < γ}
def submoduleDef_126 (ω : ι → ℝ) (γ : ℝ) : Submodule K (AuxStruct4 K dep) := restrictSupport K {a | γ ≤ aux_sym_10383 p ω a}
end

variable {p} [Fact p.Prime] {K : Type} [Field K] {E : Type} [Ring E] [Algebra K E]

def val (t : aux_sym_87 dep →₀ E) (ε : aux_sym_3628 p ι K) : E := t.sum fun I x => ev K dep ε (monomial I 1) • x

variable (p K) in
structure AuxNs5071 (t : aux_sym_87 dep →₀ E) : Prop where
  zero : t 0 = 1
  add : ∀ ε ε' : aux_sym_3628 p ι K, val t (ε + ε') = val t ε * val t ε'

variable [DecidableEq ι]

variable (p K) in
def aux_sym_2433 (t : aux_sym_87 dep →₀ E) (S : (ι → ℕ) → Prop) : Submodule K E :=
  Submodule.span K {x | ∃ I, S (aux_sym_8248 p I) ∧ x = t I}

variable (p K) in
def submoduleDef_61 (D : ℕ) (t : aux_sym_87 (auxDef_1572 dep) →₀ E) (s : aux_sym_87 dep) : Submodule K E :=
  aux_sym_2433 p K t fun w => ∀ β, w β = p ^ D * s β

variable (p K dep) in
structure AuxNs172 [Fintype ι] (π : ∀ N : ℝ, AuxStruct4 K dep →ₗ[K] aux_sym_5392 p dep K N) (e : (ι → ℤ) → AuxStruct4 K dep) : Prop where
  surj : ∀ N : ℝ, N ≤ p → Function.Surjective (π N)
  ker : ∀ N : ℝ, N ≤ p → LinearMap.ker (π N) = submoduleDef_126 p dep K 1 N
  aux_sym_3256 : ∀ z, constantCoeff (e z) = 1
  aux_sym_10041 : ∀ N : ℝ, N ≤ p → ∀ z (T : Finset ι) (θ : ℝ),
    ((submoduleDef_87 p dep K (aux_sym_5845 T) θ).map (LinearMap.mulLeft K (e z))).map (π N) =
      aux_decl_558 p dep K N (submoduleComapDef dep K (wittDef_21 p K z) (aux_sym_5845 T) θ)
  aux_sym_3399 : ∀ N : ℝ, N ≤ p → ∀ τ : ι → ℝ, (∀ l, 0 ≤ τ l) → ∀ γ : ℝ,
    (submoduleDef_126 p dep K τ γ).map (π N) = aux_decl_558 p dep K N (submoduleDef_41 p dep K τ γ)

variable (p K) in
structure Lift [Fintype ι] (D : ℕ) (t : aux_sym_87 (auxDef_1572 dep) →₀ E) (e : (ι → ℤ) → AuxStruct4 K dep)
    (ϱ : AuxStruct4 K dep →ₐ[K] E) (ν : aux_sym_384 dep → E) : Prop where
  aux_sym_9694 : ∀ β, ν β ∈ submoduleDef_61 p K D t (Finsupp.single β 1)
  lead : ∀ a : aux_sym_87 dep, ∀ L : List (aux_sym_384 dep), L.Nodup → (∀ β, β ∈ L) →
    ϱ (monomial a 1) - (L.map fun β => ν β ^ a β).prod ∈
      ⨆ s ∈ {s : aux_sym_87 dep | (∀ l, aux_sym_10383 p (aux_sym_5845 {l}) s = aux_sym_10383 p (aux_sym_5845 {l}) a) ∧ aux_decl_372 p a < aux_decl_372 p s}, submoduleDef_61 p K D t s
  point : ∀ z : ι → ℤ, ∃ J ∈ aux_sym_2433 p K t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ (e z) - val t (wittDef_21 p K fun β : aux_sym_384 dep => z β.1.1) * J ∈
      aux_sym_2433 p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
  top : ∀ β : aux_sym_384 dep, ∃ J ∈ aux_sym_2433 p K t fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0,
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧
      val t (wittDef_21 p K (Pi.single β ((p : ℤ) ^ β.1.2))) * J = Polynomial.aeval (ν β ^ p ^ β.1.2) f

end aux_sym_4249.AuxNs4096.aux_sym_9450
