import Proofs.WittVector.WittNumberFieldMvpoly35
import Proofs.MvPolynomial.MvpolySubmodulePrime11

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
