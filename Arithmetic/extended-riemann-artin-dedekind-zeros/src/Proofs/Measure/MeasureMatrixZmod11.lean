module
public import Proofs.Measure.MeasureIntegralZmod4
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

abbrev aux_decl_584 (r : ℕ) : Type := Fin (r + 1) → ℕ → ℝ → ℝ≥0

def matrixDef_314 {R : Type*} [CommRing R] (r : ℕ) (s : R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => ((l : ℕ).choose i : R) * s ^ ((l : ℕ) - i)

def aux_sym_8814 {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) : Fin (r + 1) → R :=
  (matrixDef_314 r s).mulVec Z

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}

def zmodDef_34 {r : ℕ} (S : aux_sym_10109 D) (n : ℕ) (a : aux_decl_584 r) (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) (v : ℤ) : W.M.F :=
  aux_sym_9833.Cone.aux_decl_413 S n a fun ω => aux_sym_8814 (v : ZMod (p ^ n)) (Z ω)

def zmodDef_173 {r : ℕ} (S : aux_sym_10109 D) (n : ℕ) (a : aux_decl_584 r) (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) : W.M.F :=
  aux_sym_9833.Cone.aux_decl_413 S n (a ∘ Fin.rev) Z

abbrev AuxNs269 : Type := Option ℤ

def AuxNs269.aux_sym_205 (p : ℕ) : AuxNs269 → OnePoint (ZMod p)
  | none => OnePoint.infty
  | some v => OnePoint.some (v : ZMod p)

def zmodDef_159 {r : ℕ} (S : aux_sym_10109 D) (n : ℕ) (a : aux_decl_584 r) (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) : AuxNs269 → W.M.F
  | none => zmodDef_173 S n a Z
  | some v => zmodDef_34 S n a Z v

def auxDef_3059 {r : ℕ} (n : ℕ) (a : aux_decl_584 r) : Prop := ∀ i, aux_sym_9833.AuxNs5949 n (a i)

def AuxNs3837 (p : ℕ) {r : ℕ} (a : aux_decl_584 r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ aux_decl_165 p, a i.succ j μ ≤ a i.castSucc j μ

def auxDef_11061 (p : ℕ) {r : ℕ} (a : aux_decl_584 r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ aux_decl_165 p, a i.castSucc j μ ≤ a i.succ j μ

def auxDef_13596 (p : ℕ) {r : ℕ} (a : aux_decl_584 r) : Prop :=
  AuxNs3837 p a ∧ ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ aux_decl_165 p, a i.castSucc (j + 1) μ ≤ a i.succ j μ

def nnrealDef_23 (p : ℕ) {r : ℕ} (g : ℝ → ℝ≥0) (a : aux_decl_584 r) : Prop :=
  ∀ (i : Fin r) (j : ℕ), ∀ μ ∈ aux_decl_165 p, a i.castSucc j μ ≤ a i.succ j μ + g μ

def primeSumDef (p n : ℕ) [Fact p.Prime] {r : ℕ} (a b : aux_decl_584 r) : ℝ := ∑ i, aux_sym_9833.Cone.aux_decl_156 p n (a i) (b i)

def primeDef_70 (p n : ℕ) [Fact p.Prime] {r : ℕ} (a b : aux_decl_584 r) : ℝ := primeSumDef p n a (b ∘ Fin.rev)

def aux_sym_8858 (p n : ℕ) [Fact p.Prime] {r : ℕ} (a : aux_decl_584 r) : ℝ := ∑ i, aux_sym_9833.Cone.aux_sym_127 p n (a i)

def aux_sym_7793 (r : ℕ) (i : Fin (r + 1)) : ℝ := (r : ℝ) / 2 - i

def primeFinsetSumDef_8 (p n : ℕ) [Fact p.Prime] {r : ℕ} (a : aux_decl_584 r) : ℝ :=
  2 * ∑ i, aux_sym_7793 r i * ∑ j ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a i j)) (aux_sym_9833.aux_sym_23 p fun μ => μ.toNNReal)

def auxDef_280 (r n : ℕ) (γ : ℝ → ℝ≥0) : aux_decl_584 r := fun i => (r - (i : ℕ)) • aux_sym_9833.Cone.auxDef_5939 n γ

def aux_sym_10817 (r n : ℕ) (γ : ℝ → ℝ≥0) : aux_decl_584 r := fun _ => r • aux_sym_9833.Cone.auxDef_5939 n γ

def nnrealDef_51 {r : ℕ} (n : ℕ) (c : Fin (r + 1) → ℕ → ℝ≥0) : Prop :=
  (∀ i, Antitone (c i)) ∧ ∀ i j, n ≤ j → c i j = 0

def aux_sym_10075 {r : ℕ} (c : Fin (r + 1) → ℕ → ℝ≥0) (U : Set ℝ) : aux_decl_584 r := fun i j => c i j • aux_sym_4249.AuxNs4096.aux_sym_9676 U

def aux_decl_62 {r : ℕ} (n : ℕ) (c : Fin (r + 1) → ℕ → ℝ≥0) : Fin (r + 1) × Fin n → ℝ≥0 :=
  fun q => c q.1 q.2 - c q.1 (q.2 + 1)

end aux_sym_10207.AuxNs829

