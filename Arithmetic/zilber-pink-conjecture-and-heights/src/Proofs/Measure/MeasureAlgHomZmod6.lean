module

public import Proofs.Measure.MeasurePrimeCoprime2
public import Proofs.Measure.MeasureIntegrableIntegral111
public import Proofs.Measure.MeasurePolyMatrixLe6

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028
export _root_.aux_sym_4249.AuxNs1028 (aux_sym_4202 aux_decl_156 aux_sym_5807 aux_sym_127)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028
open _root_.aux_sym_4249 _root_.aux_sym_4249.AuxNs1028
open aux_sym_10020

section auxDef_5037
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ}
open Classical in
def auxDef_205 [Infinite K] (hM : M.aux_sym_127 = 1) (N : Fin k → OnePoint K) (z : Fin k → M.F) (s : K × K) : M.F :=
  if h : ∃ D : aux_sym_10033.AuxStruct29 M k, (∀ v, D.g v = aux_sym_10033.aux_sym_439 (N v)) ∧ D.z = z then (h.choose.h hM).aux_sym_347 s else 0
open Classical in
def aux_decl_254 [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Fin k → OnePoint K) (z : Fin k → M.F)
    (s : OnePoint K) : M.F :=
  aux_sym_1256.aux_sym_10283 p (Finset.univ.image N) (Function.extend N z 0) s
def aux_sym_5246 (K : Type) [Field K] : Fin 3 → OnePoint K := ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty]
def aux_sym_267 (ρ : ℕ) (x : M.F) : M.F := (x.aux_decl_82 1 0 one_pos).aux_decl_133 ρ
def aux_sym_5829 (W : AuxStruct53 K) (l : ℝ≥0) {Γ : Type} (Z : aux_sym_1797 → Γ) : W.M.F := l • W.F (aux_sym_1917.F (Setoid.ker Z))
end auxDef_5037

variable {p : ℕ} [Fact p.Prime] [NeZero p]
def algHomZmodDef_7 (s : ZMod p) : OnePoint (AlgebraicClosure (ZMod p)) := (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s :)
def zmodDef_112 {n : ℕ} (x : ZMod (p ^ n)) : ZMod p := (x.val : ZMod p)

def AuxNs5297 (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) : Type 1 :=
  ∀ {σ : Type} [Fintype σ], (σ → aux_sym_1797 → ZMod (p ^ n)) → (σ × Fin n → ℝ≥0) → W.M.F

structure ZmodDistNnrealStruct {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} (ζ : AuxNs5297 W n) (κ κ₁ : ℝ) (l : ℝ≥0) : Prop where
  add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a b,
    AuxNs2909 (fun ω α => E α ω) → ζ E (a + b) = ζ E a ⊞₂ ζ E b
  smul : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) (t : ℝ≥0) a,
    AuxNs2909 (fun ω α => E α ω) → ζ E (t • a) = t • ζ E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a b, AuxNs2909 (fun ω α => E α ω) →
    aux_sym_10020.aux_sym_6129 (ζ E a) (ζ E b) = ∑ x, ∑ y, (a x : ℝ) * aux_decl_156 σ n κ x y * b y
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) (i : τ ↪ σ) a,
    AuxNs2909 (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → ζ E a = ζ (E ∘ i) fun q => a (i q.1, q.2)
  aux_sym_2144 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a (g : aux_sym_4202),
    AuxNs2909 (fun ω α => E α ω) → g • ζ E a = ζ (fun α => aux_decl_574 g (E α)) a
  aux_sym_4519 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a (α γ : σ) (β χ : ZMod (p ^ n)),
    α ≠ γ → IsUnit β → AuxNs2909 (fun ω α => E α ω) → (∀ m, aux_sym_5807 (fun j => a (α, j)) m ≤ aux_sym_5807 (fun j => a (γ, j)) m) →
    ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a = ζ E a
  zmod_fld_5 : ∀ {Δ : Type} (E : aux_sym_1797 → ZMod (p ^ n)) (Z : aux_sym_1797 → Δ) (f : Δ → ZMod (p ^ n)) a, AuxNs2909 E → Indep E Z →
    ∑ j, a ((), j) ≤ 1 →
    ζ (fun _ : Unit => fun ω => E ω + f (Z ω)) a ⊞₂ aux_sym_5829 W l Z = ζ (fun _ : Unit => E) a ⊞₂ aux_sym_5829 W l Z
  mod : ∀ (E E' : aux_sym_1797 → ZMod (p ^ n)) a, AuxNs2909 E → AuxNs2909 E' →
    dist (ζ (fun _ : Unit => E) a) (ζ (fun _ : Unit => E') a) ≤
      4 * (l * ∑ j, a ((), j)) * √(aux_sym_1256.H fun ω => E ω - E' ω)
  zmod_fld_3 : ∀ {Δ : Type} (E : aux_sym_1797 → ZMod (p ^ n)) (Z : aux_sym_1797 → Δ) a, AuxNs2909 E → Indep E Z →
    aux_sym_10020.aux_sym_6129 (ζ (fun _ : Unit => E) a) (aux_sym_5829 W 1 fun ω => (E ω, Z ω)) = aux_sym_127 n κ₁ fun j => a ((), j)
  aux_sym_778 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a,
    AuxNs2909 (fun ω α => E α ω) → aux_sym_1256.auxDef_12226 W (ζ E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) (Z : aux_sym_1797 → Δ) a b
    (y y' : W.M.F), AuxNs2909 (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z → aux_sym_1256.aux_sym_10166 W Z y → aux_sym_1256.aux_sym_10166 W Z y' →
    dist (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') ^ 2 = dist (ζ E a) (ζ E b) ^ 2 + dist y y' ^ 2
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a,
    AuxNs2909 (fun ω α => E α ω) → (ζ E a).aux_sym_181 = 0
  tail : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a (A : ℝ≥0),
    AuxNs2909 (fun ω α => E α ω) → (A * dist (ζ E a) ((ζ E a).aux_decl_133 A)) ^ 2 ≤ 3 * aux_sym_10020.aux_sym_2804 (ζ E a) ^ 4

def aux_sym_2011 {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} (ζ : AuxNs5297 W n) (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ) (e : ℝ) : Prop :=
  ∀ (E : σ → aux_sym_1797 → ZMod (p ^ n)) (N : Fin k → ZMod (p ^ n)) (β χ : ZMod (p ^ n)) (s : ZMod p),
    AuxNs2909 (fun ω α => E α ω) → Function.Injective (fun v => zmodDef_112 (N v)) → IsUnit β → s * zmodDef_112 β = zmodDef_112 χ →
    k * aux_sym_10020.aux_sym_2804 (ζ E a) ^ 2 - (aux_sym_127 n κ (fun j => a (α, j)) - aux_sym_127 n κ fun j => a (γ, j)) - e ≤
      aux_sym_10020.aux_sym_6129 (aux_decl_254 p (fun v => algHomZmodDef_7 (zmodDef_112 (N v)))
          (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (algHomZmodDef_7 s))
        (ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a)

def aux_sym_2084 {W : aux_sym_1256.zmodPrimeDef_17 p} {n η Λ} (𝒥 : aux_sym_1256.AuxNs1114 W n η Λ) : AuxNs5297 W n :=
  fun E a => 𝒥.comb E fun q => a (q.1, q.2.2) * (aux_sym_1256.lo η q.2.1).toNNReal

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs1028
