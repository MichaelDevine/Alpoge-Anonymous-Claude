module

public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasurableMeasureIntegral75

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}

structure AuxNs3906 (p n : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : Prop where
  measurable : Measurable f
  le : ∀ μ, f μ ≤ n
  fld_2099 : ∀ μ, μ ∉ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) → f μ = 0
  fld_1680 : Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) ⊆ aux_decl_165 p

def aux_sym_294 (f : ℝ → ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ => if j < f μ then 1 else 0

def auxDef_9918 {m : ℕ} (c : Fin (m + 1) → ℕ) (f : ℝ → ℕ) : aux_decl_584 m := fun i => c i • aux_sym_294 f

def auxDef_8627 (p : ℕ) : Finset (OnePoint (ZMod p)) := by
  classical
  exact {AuxNs269.aux_sym_205 p (some (-1)), AuxNs269.aux_sym_205 p (some (-2)), AuxNs269.aux_sym_205 p none}

def aux_sym_8347 (S : aux_sym_10109 D) (n : ℕ) {q : ℕ} (t₁ t₂ t₃ : aux_decl_584 q) (Z : aux_sym_1797 → Fin (q + 1) → ZMod (p ^ n)) :
    OnePoint (ZMod p) → W.M.F := by
  classical
  exact fun v => if v = AuxNs269.aux_sym_205 p none then zmodDef_159 S n t₃ Z none
    else if v = AuxNs269.aux_sym_205 p (some (-2)) then zmodDef_159 S n t₂ Z (some (-2)) else zmodDef_159 S n t₁ Z (some (-1))

def aux_decl_212 (S : aux_sym_10109 D) (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (f : ℝ → ℕ) (Z : aux_sym_1797 → Fin (m + 1) → ZMod (p ^ n)) : W.M.F :=
  ϖ⁻¹ • aux_sym_312 p (auxDef_8627 p)
    (aux_sym_8347 S n (ϖ • auxDef_9918 (fun i => 3 * (m - i)) f) (ϖ • auxDef_9918 (fun i => 3 * (m - i)) f)
      (ϖ • auxDef_9918 (fun i => 4 * (m - i + k)) f) Z) (AuxNs269.aux_sym_205 p (some 0))

def aux_sym_3755 (r m k : ℕ) (f : ℝ → ℕ) : aux_decl_584 m :=
  fun i j μ => if (i : ℕ) + j < f μ then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0

def aux_sym_2849 (r : ℕ) (f : ℝ → ℕ) : aux_decl_584 r :=
  fun i j μ => if j < f μ then ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ) : ℕ) : ℝ≥0) else 0

def aux_decl_837 (r k : ℕ) {m : ℕ} (a : aux_decl_584 m) : aux_decl_584 r :=
  fun i j μ => if h : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m then a ⟨(i : ℕ) - k, by omega⟩ j μ else 0

def finsetDef_111 (r k : ℕ) (f : ℝ → ℕ) : aux_decl_584 r :=
  fun i j μ => (Finset.range (k + 1)).sup fun k' => aux_decl_837 r k' (aux_sym_3755 r (r - k') k' f) i j μ

def aux_sym_60 (r k m : ℕ) {R : Type*} [CommRing R] (Z : Fin (r + 1) → R) : Fin (m + 1) → R :=
  fun l => if h : (l : ℕ) + k ≤ r then ((((l : ℕ) + k).choose k : ℕ) : R) * Z ⟨(l : ℕ) + k, by omega⟩ else 0

end aux_sym_10207.aux_sym_305
