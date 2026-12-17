import Proofs.MvPolynomial.MvpolyZmodPrime
import Proofs.NumberField.NumberFieldKaehlerMvpoly5
import Proofs.NumberField.NumberFieldMvpolyFinrank39

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

abbrev AuxNs265 (p : ℕ) [Fact p.Prime] : Type := WittVector p (aux_sym_1256.aux_sym_7932 p)

def aux_sym_4393 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := aux_sym_17 (Algebra.norm ℤ x) / Module.finrank ℚ F

def numberFieldMvpolyCoeffDef_7 {F : Type} [Field F] [NumberField F] {ι : Type} (k Q : ℕ) (J : ℝ) (ρ : MvPolynomial ι (𝓞 F)) : Prop :=
  ρ.totalDegree ≤ k ∧ ∀ a, Q * aux_sym_2211 (ρ.coeff a) ≤ J

def wittMvpolySubmoduleDef_24 (p : ℕ) [Fact p.Prime] {ι κ : Type} (n k : ℕ) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) : ℕ → Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) :=
  null (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k
    (fun i => eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ i)) τ γ
    fun j _ => aux_sym_2528 p _ _ (X (u j)) ^ g j

def mvpolyPrimeDef_17 (p : ℕ) [Fact p.Prime] {ι κ : Type} (n s k : ℕ) (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ wittMvpolySubmoduleDef_24 p n k ρ u g τ γ s, ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z G = 0

section Calculus
variable (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ)

def mvpolyRingHomPrimeDef_8 (ok : 𝓞 F → Prop) : Prop :=
  ∀ (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F),
    (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) → (∀ i, numberFieldMvpolyCoeffDef_7 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ ok (z (u j)) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (aux_sym_4393 (z (u j)) / J)) →
    M ≠ 0 → aux_sym_4393 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* AuxNs265 p), IsUnit (σ M) ∧ k < p ∧
      mvpolyPrimeDef_17 p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ

def auxDef_7476 : Prop := mvpolyRingHomPrimeDef_8 F ι κ n s k Q J fun u => u ≠ 0

def ringHomComplexNormDef_6 : Prop := mvpolyRingHomPrimeDef_8 F ι κ n s k Q J fun u => ∀ φ : F →+* ℂ, house (u : F) ≤ 3 * ‖φ u‖

def mvpolyRingHomPrimeDef_4 : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ aux_sym_4393 (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (aux_sym_4393 (w j) / J)) →
    M ≠ 0 → aux_sym_4393 M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (aux_sym_2211 (y l) - e l * Real.log q) ≤ J) →
      (∀ i, numberFieldMvpolyCoeffDef_7 k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* AuxNs265 p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → AuxNs265 p, (∀ l, (q : AuxNs265 p) ^ e l * z l = σ (y l)) →
          mvpolyPrimeDef_17 p n s k z (fun i => MvPolynomial.map σ (ρ i)) pl g τ γ
end Calculus

def numberFieldCardDef_8 (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ → ℕ → ℕ → ℕ → ℝ → Prop)
    (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (J : ℝ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k → auxDef_26 (B k) F ≤ J → P F ι κ n s k (B k) J

def auxDef_14062 (B : ℕ → ℕ) : Prop := numberFieldCardDef_8 (fun F _ _ ι κ _ _ => auxDef_7476 F ι κ) B
def auxDef_4257 (B : ℕ → ℕ) : Prop := numberFieldCardDef_8 (fun F _ _ ι κ _ _ => ringHomComplexNormDef_6 F ι κ) B
def auxDef_7557 (B : ℕ → ℕ) : Prop := numberFieldCardDef_8 (fun F _ _ ι κ _ _ => mvpolyRingHomPrimeDef_4 F ι κ) B

section Mirror
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → AuxNs265 p)
def submoduleDef_4 : AuxNs4792 ι V → Submodule (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p dep (aux_sym_1256.aux_sym_7932 p) N)
  | .t z T θ => aux_decl_558 p dep _ N (submoduleComapDef dep _ (y z) (aux_sym_5845 T) (θ * N))
  | .c ω γ => aux_decl_558 p dep _ N (submoduleDef_41 p dep _ (fun l => (ω l : ℝ)) (γ * N))
def auxDef_13695 (x x' : aux_sym_7815 (AuxNs4792 ι V)) : ℝ :=
  finrankSubmoduleDef_10 (x.eval (submoduleDef_4 p dep N y)) (x'.eval (submoduleDef_4 p dep N y)) /
    Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p dep (aux_sym_1256.aux_sym_7932 p) N)
end Mirror

section Machine
variable {F : Type} [Field F] [NumberField F] (T : AuxNs4834)

structure LogStruct6 (Q : ℕ) (J : ℝ) (q : ℕ) (M : 𝓞 F) (y : T.V → T.ι → 𝓞 F) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (aux_sym_2211 (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  aux_sym_734 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, y r.z f.ϖ ∣ M ∧ 2 * aux_sym_4393 (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J
  flat : numberFieldFinrankLogDef_47 T.n F ≤ J ∧ (∀ l, numberFieldFinrankLogDef_47 T.n F ≤ T.τ l * J) ∧ (∀ v l, auxDef_11231 T.n (y v l)) ∧
    ∀ v ∈ T.small, ∀ l, ∃ c : ℤ, y v l = c

variable (F) in
def wittRingHomPrimeDef_2 (Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → aux_sym_4393 M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, LogStruct6 T Q J q M y e → ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* AuxNs265 p) (N : ℝ),
      p ≠ q ∧ IsUnit (σ M) ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y' : T.V → T.ι → AuxNs265 p,
        (∀ v l, (q : AuxNs265 p) ^ e v l * y' v l = (WittVector.frobenius)^[T.n - T.dep l] (σ (y v l))) →
        E.sumDef_13 T (auxDef_13695 p T.dep N y') (fun v l => aux_sym_4393 (y v l) / J) (1 / T.k)
end Machine

def auxDef_2936 (T : AuxNs4834) : Prop := ∀ r ∈ T.rules, r.pl.length ≤ 1

def auxDef_6090 (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : AuxNs4834) (J : ℝ), T.AuxNs406 → auxDef_2936 T → (∀ l, T.τ l ≤ 1) →
    auxDef_26 (B T.k) F ≤ J → wittRingHomPrimeDef_2 F T (B T.k) J

def auxDef_8451 : Prop := ∀ B : ℕ → ℕ, auxDef_6090 B → auxDef_7557 (E.aux_decl_628 B)
def auxDef_13712 : Prop := ∀ B : ℕ → ℕ, auxDef_7557 B → auxDef_4257 (E.aux_sym_3576 B)
end aux_sym_5167.aux_sym_10058

namespace aux_sym_5167.aux_sym_10058
def auxDef_1681 (B : ℕ → ℕ) (k : ℕ) : ℕ := 100 * k ^ 2 * (B (8 * k ^ 2) + 1)
def auxDef_3107 : Prop := ∀ B : ℕ → ℕ, auxDef_4257 B → auxDef_14062 (auxDef_1681 B)

theorem aux_lem_30050 {B : ℕ → ℕ} (hM : auxDef_6090 B) (h₁ : auxDef_8451) (h₂ : auxDef_13712) (h₃ : auxDef_3107) :
    auxDef_14062 (auxDef_1681 (E.aux_sym_3576 (E.aux_decl_628 B))) := h₃ _ (h₂ _ (h₁ _ hM))
end aux_sym_5167.aux_sym_10058
