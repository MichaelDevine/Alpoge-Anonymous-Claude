module

public import Proofs.Measure.MeasureIntegrableIntegral111
public import Proofs.Measure.MeasureFilterDist21
public import Proofs.Measure.MeasureZmodPrime136

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs3858 aux_sym_23 aux_decl_243 aux_decl_921)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020

section aux_sym_7303
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
open Classical in
def aux_sym_5944 {k : ℕ} (c : Fin k → ℤ) (z : Fin k → M.F) (s : ℤ) : M.F :=
  aux_sym_10283 p (Finset.univ.image fun i => ((c i : K) : OnePoint K))
    (fun v => if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0)
    ((s : K) : OnePoint K)
end aux_sym_7303

def aux_sym_1186 : Fin 3 → ℕ := ![0, 2, 3]
def nnrealDef_214 (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def aux_sym_11024 (η l : ℝ) : ℝ≥0 := (aux_sym_231 η l).toNNReal
def aux_sym_2232 (η l : ℝ) : ℝ≥0 := (lo η l).toNNReal
def aux_decl_292 {m : ℕ} (E₁ E₂ : aux_sym_1797 → ZMod m) (s : ℤ) : aux_sym_1797 → ZMod m := fun ω => E₁ ω + (s : ZMod m) * E₂ ω
def auxDef_3367 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (α : ℝ) (x y : X) : X :=
  (1 - α).toNNReal • x ⊞₂ α.toNNReal • y

variable {p : ℕ} [Fact p.Prime] [NeZero p]
structure AuxStruct14 (W : zmodPrimeDef_17 p) (n : ℕ) (lam η : ℝ) where
  G : ℕ → (aux_sym_1797 → ZMod (p ^ n)) → W.M.F
  q : ℕ → (aux_sym_1797 → ZMod (p ^ n)) → W.M.F
  f : ℕ → (aux_sym_1797 → ZMod (p ^ n)) → W.M.F
  aux_sym_478 : ∀ E, AuxNs2909 E → G 0 E = 0
  aux_sym_10068 : ∀ j ≤ n, AuxStruct273 (G j)
  fld_1174 : ∀ j ≤ n, Le (G j) (G j)
  fld_879 : ∀ j ≤ n, ∀ E, AuxNs2909 E → G j (fun ω => -E ω) = G j E
  zmod_fld_2 : ∀ j ≤ n, ∀ E E', AuxNs2909 E → AuxNs2909 E' → (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) →
    G j E = G j E'
  aux_sym_5971 : ∀ j ≤ n, Le (G j) (aux_sym_9505 W)
  fld_2418 : ∀ j ≤ n, ∀ E, AuxNs2909 E → aux_sym_2804 (G j E) ^ 2 = j * aux_sym_197 η ∧ AuxNs3858 (G j E)
  aux_sym_2680 : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, AuxStruct273 fun E => auxDef_3367 α (G j E) (G (j + 1) E)
  aux_sym_1350 : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, Le (fun E => auxDef_3367 α (G j E) (G (j + 1) E)) (aux_sym_9505 W)
  aux_sym_8891 : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ E, AuxNs2909 E → AuxNs3858 (auxDef_3367 α (G j E) (G (j + 1) E)) ∧
    aux_sym_2804 (auxDef_3367 α (G j E) (G (j + 1) E)) ^ 2 ≤ (j + 1) * aux_sym_197 η ∧
    dist (auxDef_3367 α (G j E) (G (j + 1) E)) (G (j + 1) E) ^ 2 = (1 - α) ^ 2 * aux_sym_197 η
  fld_474 : ∀ j < n, AuxStruct273 (q j)
  aux_sym_2672 : ∀ j < n, Le (q j) fun E => aux_sym_11024 η lam • aux_sym_9505 W E
  fld_686 : ∀ j < n, ∀ E, AuxNs2909 E → aux_sym_2804 (q j E) ≤ 2 * lam * √(n + 1)
  aux_sym_7143 : ∀ j < n, AuxStruct273 (f j)
  aux_sym_1246 : ∀ j < n, Le (f j) (aux_sym_9505 W)
  log_fld_37 : ∀ j < n, ∀ E, AuxNs2909 E → aux_sym_2804 (f j E) ^ 2 = Real.log p + j * aux_sym_197 η
  fld_1160 : ∀ j < n, ∀ E₁ E₂, AuxNs2909 (aux_sym_352 E₁ E₂) → AuxNs3858 (q j E₁ ⊞₂ aux_sym_11024 η lam • G j E₂)
  fld_430 : ∀ j < n, ∀ E₁ E₂ (s s' : ℤ), AuxNs2909 (aux_sym_352 E₁ E₂) → (p : ℤ) ∣ s - s' →
    q j (aux_decl_292 E₁ E₂ s) ⊞₂ aux_sym_11024 η lam • G j E₂ = q j (aux_decl_292 E₁ E₂ s') ⊞₂ aux_sym_11024 η lam • G j E₂
  aux_sym_10704 : ∀ j < n, ∀ (r : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F), r = f j ∨ r = G (j + 1) →
    ∀ E₁ E₂, AuxNs2909 (aux_sym_352 E₁ E₂) →
    let x := fun v : Fin 3 => lam.toNNReal • r (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) ⊞₂ lam.toNNReal • G j E₂
    let u := aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) x 6
    AuxNs3846 u ∧ aux_sym_23 W (nnrealDef_214 η lam) u = q j (aux_decl_292 E₁ E₂ 6) ⊞₂ aux_sym_11024 η lam • G j E₂ ∧
    ∀ {Δ : Type} (Z : aux_sym_1797 → Δ) (y : Fin 3 → W.M.F), Indep (aux_sym_352 E₁ E₂) Z → (∀ v, aux_sym_34 Z (y v)) →
      aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) y 6
  nnreal_fld_2 : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ E, AuxNs2909 E →
    AuxNs3846 (aux_decl_243 W lam.toNNReal (fun E' => ρ • q j E') E) ∧
    dist (aux_decl_243 W lam.toNNReal (fun E' => ρ • q j E') E) (lam.toNNReal • G (j + 1) E) ^ 2 ≤
      lam ^ 2 / ρ
  nnreal_fld_7 : ∀ j < n, ∀ ϱ : ℝ≥0, lam ≤ ϱ → ∀ E E', AuxNs2909 (aux_sym_352 E E') →
    aux_decl_921 E (lam.toNNReal • aux_sym_9505 W (aux_decl_292 E E' p) ⊞₂ ϱ • G j E') = lam.toNNReal • f j E
  aux_sym_10021 : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) (α : ℝ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → 2 * Real.exp (aux_sym_197 η) / k ≤ α → α ≤ 1 →
    AuxNs2909 (aux_sym_352 E₁ E₂) →
    let x := fun v : Fin k =>
      aux_sym_2232 η lam • (auxDef_3367 α (G j (aux_decl_292 E₁ E₂ (c v))) (G (j + 1) (aux_decl_292 E₁ E₂ (c v))) ⊞₂ G j E₂)
    (∀ v, (k * aux_sym_2804 (x v)) ^ 2 - aux_sym_2804 (aux_sym_5944 p c x s) ^ 2 ≤ 2 * k * lo η lam * (aux_sym_231 η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * aux_sym_2232 η lam)⁻¹ • aux_sym_5944 p c x s)
      (auxDef_3367 (α - 1 / k) (G j (aux_decl_292 E₁ E₂ s)) (G (j + 1) (aux_decl_292 E₁ E₂ s)) ⊞₂
        auxDef_3367 (1 / k) (G j E₂) (G (j + 1) E₂)) ≤
        η * √(2 * aux_sym_197 η) / k
  aux_sym_10245 : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → AuxNs2909 (aux_sym_352 E₁ E₂) →
    dist (aux_sym_5944 p c (fun v => q j (aux_decl_292 E₁ E₂ (c v)) ⊞₂ aux_sym_11024 η lam • G j E₂) s)
      ((k : ℝ≥0) • (q j (aux_decl_292 E₁ E₂ s) ⊞₂ aux_sym_11024 η lam • G j E₂)) ≤ 7 * lam * √(aux_sym_197 η)

def AuxStruct14.aux_sym_10526 {W : zmodPrimeDef_17 p} {n : ℕ} {lam η : ℝ} (T : AuxStruct14 W n lam η) (j : ℕ) (α : ℝ)
    (E : aux_sym_1797 → ZMod (p ^ n)) : W.M.F := auxDef_3367 α (T.G j E) (T.G (j + 1) E)

structure AuxNs2966 (aux_sym_1473 : zmodPrimeDef_17 p) (n : ℕ) (lam η : ℝ) where
  W : zmodPrimeDef_17 p
  [dense : W.IsDense]
  φ : W.M.toAuxStruct26.Hom aux_sym_1473.M.toAuxStruct26
  aux_sym_6360 : ∀ S : W.M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := aux_sym_1473.M) (φ.app Unit S) = aux_sym_3844.aux_sym_6360 S
  aux_sym_5140 : ∀ (g : auxDef_4947) (y : W.M.F), aux_sym_3844.aux_decl_926 φ aux_sym_6360 (g • y) = g • aux_sym_3844.aux_decl_926 φ aux_sym_6360 y
  fld_208 : ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs392 → aux_sym_3844.aux_decl_926 φ aux_sym_6360 (W.F x) = aux_sym_1473.F x
  T : AuxStruct14 W n lam η
attribute [instance] AuxNs2966.dense
def AuxNs2966.aux_decl_62 {aux_sym_1473 : zmodPrimeDef_17 p} {n : ℕ} {lam η : ℝ} (S : AuxNs2966 aux_sym_1473 n lam η) (y : S.W.M.F) : aux_sym_1473.M.F :=
  aux_sym_3844.aux_decl_926 S.φ S.aux_sym_6360 y

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
