module
public import Proofs.Submodule.FinrankSubmoduleZmod2
public import Proofs.Measure.MeasureFilterNnreal16
public import Proofs.WittVector.WittMvpolySubmodule125

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

def aux_sym_17 (x : ℤ) : ℝ := Real.log (max 1 |(x : ℝ)|)

inductive AuxNs4792 (ι V : Type)
  | t (z : V) (T : Finset ι) (θ : ℝ)
  | c (ω : ι → ℝ≥0) (γ : ℝ)
namespace AuxNs4792
variable {ι V : Type}
def AuxNs149 (k : ℕ) : AuxNs4792 ι V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ k
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ k
def AuxStruct101 (A : Set V) : AuxNs4792 ι V → Prop
  | .t z _ _ => z ∈ A
  | .c _ _ => True
end AuxNs4792

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def auxDef_2058 : AuxNs4792 ι V → Submodule (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p dep (aux_sym_1256.aux_sym_7932 p) N)
  | .t z T θ => aux_decl_558 p dep _ N (submoduleComapDef dep _ (wittDef_21 p _ (y z)) (aux_sym_5845 T) (θ * N))
  | .c ω γ => aux_decl_558 p dep _ N (submoduleDef_41 p dep _ (fun l => (ω l : ℝ)) (γ * N))
def aux_sym_8177 (x x' : aux_sym_7815 (AuxNs4792 ι V)) : ℝ :=
  finrankSubmoduleDef_10 (x.eval (auxDef_2058 p dep N y)) (x'.eval (auxDef_2058 p dep N y)) / Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p dep (aux_sym_1256.aux_sym_7932 p) N)
end

structure AuxNs5604 (ι V : Type) where
  ϖ : ι
  g : ℝ
  P : aux_sym_7815 (AuxNs4792 ι V)
structure AuxNs441 (ι V : Type) where
  z : V
  T : Finset ι
  θ : ℝ
  ω : ι → ℝ≥0
  γ : ℝ
  pl : List (AuxNs5604 ι V)
def AuxNs441.S {ι V : Type} (r : AuxNs441 ι V) : aux_sym_7815 (AuxNs4792 ι V) := .atom (.t r.z r.T r.θ)
def AuxNs441.K {ι V : Type} (o : V) (r : AuxNs441 ι V) : aux_sym_7815 (AuxNs4792 ι V) :=
  .listDef_3 (.atom (.c r.ω r.γ)) (r.pl.map fun f => f.P ⊓ .atom (.t o {f.ϖ} (f.g + r.θ)))

structure AuxNs4834 : Type 1 where
  ι : Type
  V : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  k : ℕ
  n : ℕ
  dep : ι → ℕ
  τ : ι → ℝ≥0
  o : V
  small : Set V
  rules : List (AuxNs441 ι V)
attribute [instance] AuxNs4834.fin AuxNs4834.dec
namespace AuxNs4834
variable (T : AuxNs4834)
structure AuxNs406 : Prop where
  card : Fintype.card T.ι ≤ T.k ∧ T.n ≤ T.k ∧ 0 < T.k
  ne : Nonempty T.ι
  dep : ∀ l, 0 < T.dep l ∧ T.dep l ≤ T.n
  tau : ∀ l, 2 / (T.k : ℝ) ≤ T.τ l ∧ (T.τ l : ℝ) ≤ 2 - 1 / T.k
  zero : T.o ∈ T.small
  size : (T.rules.map fun r => AuxNs4096.AuxNs5507.aux_decl_877 (r.K T.o)).sum ≤ T.k
  rule : ∀ r ∈ T.rules, r.S.AuxNs366 (AuxNs4792.AuxNs149 T.k) ∧ (r.K T.o).AuxNs366 (fun a => a.AuxNs149 T.k ∧ a.AuxStruct101 T.small) ∧
    ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g
def primeSumDef_5 (p : ℕ) [Fact p.Prime] (N : ℝ) (y : T.V → T.ι → ℤ) (dp : T.V → T.ι → ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * aux_sym_8177 p T.dep N y r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (aux_sym_8177 p T.dep N y r.S f.P + aux_sym_8177 p T.dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k
structure Val (Q : ℕ) (J : ℝ) (y : T.V → T.ι → ℤ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, aux_sym_17 (y v l) ≤ (T.τ l - 1 / T.k) * J
  small : ∀ v ∈ T.small, ∀ l, Q * aux_sym_17 (y v l) ≤ J
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  aux_sym_734 : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ J / T.k ≤ aux_sym_17 (y r.z f.ϖ) ∧
          2 * aux_sym_17 (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def AuxNs1608 (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ y, T.Val Q J y → ∀ M : ℤ, M ≠ 0 → aux_sym_17 M ≤ T.k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      T.primeSumDef_5 p N y fun v l => aux_sym_17 (y v l) / J
end AuxNs4834
def auxDef_195 : Prop := ∀ T : AuxNs4834, T.AuxNs406 → ∃ J₀ Q : ℕ, T.AuxNs1608 J₀ Q
def computableDef_10 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ ∀ T : AuxNs4834, T.AuxNs406 → T.AuxNs1608 (F T.k) (F T.k)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
def aux_sym_8787 (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) : Submodule K (AuxStruct4 K fun _ : ι => n) :=
  (submoduleDef_52 p (fun _ : κ => n) K 1 1 ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap
def null (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → AuxStruct4 K fun _ : ι => n) :
    ℕ → Submodule K (AuxStruct4 K fun _ : ι => n)
  | 0 => ⊥
  | j + 1 => null r τ γ U j ⊔ submoduleDef_45 p _ K 1 k ⊓ submoduleDef_45 p _ K τ (γ j) ⊓
      ⨅ f, (Submodule.span K {U j f} ⊔ aux_sym_8787 p K n k r ⊔ null r τ γ U j) * submoduleDef_45 p _ K 1 k
end
def AuxNs296 {ι : Type} (k Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) : Prop := F.totalDegree ≤ k ∧ ∀ a, Q * aux_sym_17 (F.coeff a) ≤ J

def AuxStruct12 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, aux_sym_17 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ i, AuxNs296 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, AuxNs296 k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        aux_sym_17 (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (aux_sym_17 (eval z (u j f)) / J)) →
    M ≠ 0 → aux_sym_17 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ null p (aux_sym_1256.aux_sym_7932 p) n k (fun i => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ i)) τ γ
        (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) F = 0

open NumberField in
def wittNumberFieldMvpolyDef_16 (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ aux_sym_17 (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (aux_sym_17 (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → aux_sym_17 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2)) 
          (fun l => aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, aux_sym_2528 p _ _ (X (u j, i))) ^ g j) s,
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end aux_sym_5167
