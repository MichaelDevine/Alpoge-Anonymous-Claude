import Proofs.WittVector.WittNumberFieldMvpoly65
import Proofs.MvPolynomial.MvpolySubmodulePrime23
import Proofs.MvPolynomial.MvpolyAlgHomPrime10
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe8

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_10514
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

section h_step_38003
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → AuxNs265 p)

def submoduleComapDef_8 : AuxNs4792 ι V → Submodule (aux_sym_1256.aux_sym_7932 p) (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N)
  | .t z T θ => (submoduleComapDef dep _ (y z) (aux_sym_5845 T) (θ * N)).comap (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype
  | .c ω γ => (submoduleDef_41 p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype

def submoduleDef_144 : aux_sym_7815 (AuxNs4792 ι V) → Submodule (aux_sym_1256.aux_sym_7932 p) (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N)
  | .atom a => submoduleComapDef_8 p dep N y a
  | .sup x x' => submoduleDef_144 x ⊓ submoduleDef_144 x'
  | .inf x x' => submoduleDef_144 x ⊔ submoduleDef_144 x'

def finrankSubmoduleDef_11 (x x' : aux_sym_7815 (AuxNs4792 ι V)) : ℝ :=
  ((Module.finrank (aux_sym_1256.aux_sym_7932 p) (submoduleDef_144 p dep N y x') : ℝ) -
    Module.finrank (aux_sym_1256.aux_sym_7932 p) (submoduleDef_144 p dep N y x ⊓ submoduleDef_144 p dep N y x' : Submodule _ _)) /
    Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p dep (aux_sym_1256.aux_sym_7932 p) N)

def auxDef_8905 (w : aux_sym_7815 (AuxNs4792 ι V)) (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep) : Prop :=
  ∃ h : Q ∈ aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N, (⟨Q, h⟩ : aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N) ∈ submoduleDef_144 p dep N y w
end h_step_38003

def wittMvpolyPrimeDef_24 (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (AuxNs265 p)) :
    aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) :=
  fun c => eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ c)

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]

open Classical in
def aux_sym_7958 (n : ℕ) (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι) :
    aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ Unit s → AuxNs265 p
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => z (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : AuxNs265 p)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : AuxNs265 p)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : AuxNs265 p)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : AuxNs265 p) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def mvpolyDef_76 (n : ℕ) (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι)
    (v : aux_sym_10993 ι s (aux_sym_1120 ι n s k)) : aux_sym_6157 ι κ Unit s → AuxNs265 p :=
  aux_sym_3628.aux_decl_111 (fun l => n - aux_sym_2524 ι κ Unit n s l) (aux_sym_7958 (s := s) (k := k) n z ρ pl v)
end values

section aux_sym_7772
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}

open Classical in
def mvpolyEvalDef_50 (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ Unit s → 𝓞 F
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => y (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : 𝓞 F)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : 𝓞 F)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : 𝓞 F)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : 𝓞 F) else 0
    | .inr (.inr (.inr (.inr _))) => 0

open Classical in
def auxDef_2857 (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end aux_sym_7772

end aux_sym_5167.aux_sym_10058.AuxStruct12

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_10514
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

def AuxNs5972 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → AuxNs265 p) (x x' x'' : aux_sym_7815 (AuxNs4792 ι V)),
  x.eval (submoduleDef_4 p dep N y) = (submoduleDef_144 p dep N y x).dualAnnihilator ∧
  auxDef_13695 p dep N y x x' = finrankSubmoduleDef_11 p dep N y x x' ∧
  0 ≤ auxDef_13695 p dep N y x x' ∧ auxDef_13695 p dep N y x x' ≤ 1 ∧
  (submoduleDef_144 p dep N y x' ≤ submoduleDef_144 p dep N y x → auxDef_13695 p dep N y x x' = 0) ∧
  auxDef_13695 p dep N y x x'' ≤ auxDef_13695 p dep N y x x' + auxDef_13695 p dep N y x' x'' ∧
  auxDef_13695 p dep N y x (x' ⊓ x'') ≤ auxDef_13695 p dep N y x x' + auxDef_13695 p dep N y x x'' ∧
  auxDef_13695 p dep N y (x ⊔ x') x'' ≤ auxDef_13695 p dep N y x x'' + auxDef_13695 p dep N y x' x''

def AuxNs5497 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → AuxNs265 p) (v : V) (θ : ℝ) (x' : aux_sym_7815 (AuxNs4792 ι V)) (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep),
  ev (aux_sym_1256.aux_sym_7932 p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ submoduleDef_41 p dep (aux_sym_1256.aux_sym_7932 p) 1 (θ * N), ∃ h : F * G ∈ aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N,
      (⟨F * G, h⟩ : aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N) ∈ submoduleDef_144 p dep N y x') →
  (Module.finrank (aux_sym_1256.aux_sym_7932 p) (submoduleDef_41 p dep (aux_sym_1256.aux_sym_7932 p) 1 (θ * N)) : ℝ) /
      Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p dep (aux_sym_1256.aux_sym_7932 p) N) ≤
    auxDef_13695 p dep N y (.atom (.t v Finset.univ θ)) x'

def AuxNs4403 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ)
    (y y' : ι → AuxNs265 p) (T T' : Finset ι) (θ : ℝ),
        (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) y (aux_sym_5845 T) θ ≤ submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) y' (aux_sym_5845 T') θ

end aux_sym_5167.aux_sym_10058.AuxStruct12

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_10514
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

def AuxNs4340 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n (aux_sym_2528 p _ _ (X (pl j))) ∈
      submoduleDef_45 p (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p) 1 k) ∧
  ∀ B : aux_sym_87 (fun _ : κ => n), aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n
      (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (wittMvpolyPrimeDef_24 p n ρ) (monomial B 1)) ∈
    submoduleDef_45 p (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p) 1 (k * aux_sym_377 p 1 B)

end aux_sym_5167.aux_sym_10058.AuxStruct12

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_10514
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

def mvpolyPrimeFinsetDef (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (AuxNs265 p))
        (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ submoduleDef_45 p dep (aux_sym_1256.aux_sym_7932 p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p)
          (aux_sym_3628.aux_decl_111 (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : AuxNs265 p)) (Ξ l))
              (aux_sym_5845 T) (θ' + θ)) →
      ∀ z : Fin d → AuxNs265 p,
        Q ∈ submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) (aux_sym_3628.aux_decl_111 (fun l => n - dep l) fun l => eval z (Ξ l))
            (aux_sym_5845 T) θ'

end aux_sym_5167.aux_sym_10058.AuxStruct12

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_10514
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)
open aux_sym_349

def AuxNs4549 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (k Q B : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) (x : ι → ℕ), Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) →
        numberFieldMvpolyCoeffDef_7 k Q J ρ →
  aux_sym_2211 (eval (fun m => (x m : 𝓞 F)) ρ) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def AuxNs3585 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ)
    (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* AuxNs265 p) (q : ℕ) (pl : ℕ → ι) (y : ι → 𝓞 F) (e : ι → ℕ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (z : ι → AuxNs265 p),
  q.Prime → p ≠ q → (∀ i, aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
  (∀ l, (q : AuxNs265 p) ^ e l * z l = σ (y l)) →
  (∀ v l, (q : AuxNs265 p) ^ auxDef_2857 (s := s) (k := k) n e pl v l *
      mvpolyDef_76 (s := s) (k := k) n z (fun c => MvPolynomial.map σ (ρ c)) pl v l =
      (⇑(WittVector.frobenius (p := p) (R := aux_sym_1256.aux_sym_7932 p)))^[n - aux_sym_2524 ι κ Unit n s l]
        (σ (mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl v l))) ∧
  ∀ c, eval z (MvPolynomial.map σ (ρ c)) = 0

end aux_sym_5167.aux_sym_10058.AuxStruct12

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_10514
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

namespace AuxNs5972

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem finrank_of_submodule_lem (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem finrank_le_of_submodule_lem_15 {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem le_of_submodule_lem_24 (A B : Submodule K W) : 0 ≤ finrankSubmoduleDef_10 A B := by
  have := finrank_le_of_submodule_lem_15 (le_sup_right : B ≤ A ⊔ B)
  unfold aux_sym_4249.AuxNs4096.finrankSubmoduleDef_10; linarith

theorem finrank_le_of_submodule_lem_21 (A B : Submodule K W) : finrankSubmoduleDef_10 A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold aux_sym_4249.AuxNs4096.finrankSubmoduleDef_10; linarith

omit [FiniteDimensional K W] in
theorem eq_zero_of_submodule_lem_7 {A B : Submodule K W} (h : A ≤ B) : finrankSubmoduleDef_10 A B = 0 := by
  unfold aux_sym_4249.AuxNs4096.finrankSubmoduleDef_10; rw [sup_eq_right.2 h, sub_self]

theorem le_of_submodule_lem_32 (A B C : Submodule K W) : finrankSubmoduleDef_10 A C ≤ finrankSubmoduleDef_10 A B + finrankSubmoduleDef_10 B C := by
  have h1 := finrank_of_submodule_lem (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    finrank_le_of_submodule_lem_15 (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    finrank_le_of_submodule_lem_15 (le_inf le_sup_right le_sup_left)
  unfold aux_sym_4249.AuxNs4096.finrankSubmoduleDef_10; linarith

theorem le_of_submodule_lem_14 (A B C : Submodule K W) : finrankSubmoduleDef_10 A (B ⊓ C) ≤ finrankSubmoduleDef_10 A B + finrankSubmoduleDef_10 A C := by
  have h1 := finrank_of_submodule_lem (A ⊔ B) (A ⊔ C)
  have h2 := finrank_of_submodule_lem B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    finrank_le_of_submodule_lem_15 (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    finrank_le_of_submodule_lem_15 (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold aux_sym_4249.AuxNs4096.finrankSubmoduleDef_10; linarith

theorem le_of_submodule_lem_57 (A A' C : Submodule K W) : finrankSubmoduleDef_10 (A ⊔ A') C ≤ finrankSubmoduleDef_10 A C + finrankSubmoduleDef_10 A' C := by
  have h1 := finrank_of_submodule_lem (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    finrank_le_of_submodule_lem_15 (sup_le (sup_le (le_sup_left.trans le_sup_left)
        (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    finrank_le_of_submodule_lem_15 (le_inf le_sup_right le_sup_right)
  unfold aux_sym_4249.AuxNs4096.finrankSubmoduleDef_10; linarith

theorem finrank_of_submodule_lem_4 (A A' : Submodule K W) :
    finrankSubmoduleDef_10 A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have h_step_44587 : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have h_step_21217 : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold aux_sym_4249.AuxNs4096.finrankSubmoduleDef_10
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith

theorem aux_le_lem_9943 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem aux_le_lem_3887 {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

theorem eval_eq_of_prime_lem {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → AuxNs265 p) (x : aux_sym_7815 (AuxNs4792 ι V)) :
    x.eval (submoduleDef_4 p dep N y) = (submoduleDef_144 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (submoduleDef_4 p dep N y) ⊔ x'.eval (submoduleDef_4 p dep N y) =
      (submoduleDef_144 p dep N y x ⊓ submoduleDef_144 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (submoduleDef_4 p dep N y) ⊓ x'.eval (submoduleDef_4 p dep N y) =
      (submoduleDef_144 p dep N y x ⊔ submoduleDef_144 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

end AuxNs5972

open AuxNs5972 in
theorem aux_lem_13471 : AuxNs5972 := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p dep (aux_sym_1256.aux_sym_7932 p) N) :=
      Nat.cast_nonneg _
  have he : ∀ w : aux_sym_7815 (AuxNs4792 ι V), w.eval (submoduleDef_4 p dep N y) =
      (submoduleDef_144 p dep N y w).dualAnnihilator :=
    eval_eq_of_prime_lem p dep N y
  refine ⟨he x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold auxDef_13695 finrankSubmoduleDef_11; rw [he, he, finrank_of_submodule_lem_4]
  · exact div_nonneg (le_of_submodule_lem_24 _ _) hd
  · exact aux_le_lem_3887 (finrank_le_of_submodule_lem_21 _ _) hd
  · intro h
    unfold auxDef_13695
    rw [he, he, eq_zero_of_submodule_lem_7 (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold auxDef_13695; exact aux_le_lem_9943 (le_of_submodule_lem_32 _ _ _) hd
  · unfold auxDef_13695
    exact aux_le_lem_9943 (by
      show finrankSubmoduleDef_10 _ (x'.eval (submoduleDef_4 p dep N y) ⊓ x''.eval (submoduleDef_4 p dep N y)) ≤ _
      exact le_of_submodule_lem_14 _ _ _) hd
  · unfold auxDef_13695
    exact aux_le_lem_9943 (by
      show finrankSubmoduleDef_10 (x.eval (submoduleDef_4 p dep N y) ⊔ x'.eval (submoduleDef_4 p dep N y)) _ ≤ _
      exact le_of_submodule_lem_57 _ _ _) hd

end aux_sym_5167.aux_sym_10058.AuxStruct12

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_10514
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

namespace AuxNs5497
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → AuxNs265 p}

omit [Fintype ι] in
theorem eval_le_lem_11 (x : aux_sym_7815 (AuxNs4792 ι V)) :
    x.eval (submoduleDef_4 p dep N y) ≤ (submoduleDef_144 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (submoduleDef_4 p dep N y) ⊔ x'.eval (submoduleDef_4 p dep N y) ≤
      (submoduleDef_144 p dep N y x ⊓ submoduleDef_144 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (submoduleDef_4 p dep N y) ⊓ x'.eval (submoduleDef_4 p dep N y) ≤
      (submoduleDef_144 p dep N y x ⊔ submoduleDef_144 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem eval_le_lem_9 (x : aux_sym_7815 (AuxNs4792 ι V)) :
    (submoduleDef_144 p dep N y x).map (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype ≤
      aux_sym_8427 p dep (aux_sym_1256.aux_sym_7932 p) N (x.eval (submoduleDef_4 p dep N y)) := by
  have h := iff_of_submodule_lem_16.1 (eval_le_lem_11 (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (submoduleDef_144 p dep N y x).dualAnnihilator =
      aux_decl_558 p dep (aux_sym_1256.aux_sym_7932 p) N ((submoduleDef_144 p dep N y x).map
              (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype) := by
    rw [aux_decl_558, Submodule.comap_map_eq_of_injective (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).injective_subtype]
  rw [e, eq_of_submodule_lem_11]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)

theorem finset_eval_lem (v : V) (θ : ℝ) :
    (aux_sym_7815.atom (AuxNs4792.t v Finset.univ θ) : aux_sym_7815 (AuxNs4792 ι V)).eval (submoduleDef_4 p dep N y) =
      aux_decl_558 p dep (aux_sym_1256.aux_sym_7932 p) N (submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) (y v) (aux_sym_5845 Finset.univ) (θ * N)) :=
  rfl

end AuxNs5497

open AuxNs5497 in
theorem aux_lem_9314 : AuxNs5497 := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ submoduleDef_41 p dep (aux_sym_1256.aux_sym_7932 p) 1 (θ * N),
      F * Q ∈ aux_sym_8427 p dep (aux_sym_1256.aux_sym_7932 p) N (x'.eval (submoduleDef_4 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype) hA
    exact eval_le_lem_9 x' hm
  have key := finrank_finset_le_of_submodule_lem_3 (N := N) (b := x'.eval (submoduleDef_4 p dep N y)) (θ := θ * N) hF hb
  rw [← finset_eval_lem (N := N) (y := y) v θ] at key
  rw [auxDef_13695]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end aux_sym_5167.aux_sym_10058.AuxStruct12

end

end
