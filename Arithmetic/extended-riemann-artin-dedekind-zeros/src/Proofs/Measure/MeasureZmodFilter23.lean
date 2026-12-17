module
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasurableMeasureZmodDefs
public import Proofs.Measure.MeasureZmodFilter22

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

open Classical in
def finsetSumDef_115 (g : aux_sym_6503) (f : ℕ → ℕ) : ℝ → ℕ := fun μ =>
  ∑ i ∈ Finset.range g.K, if μ ∈ g.aux_sym_2084 i then f i else 0

def aux_sym_8906 (k : ℕ) : AuxNs269 → ℝ≥0
  | none => k
  | some _ => 0

def zmodNnrealDef {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} [NeZero q] (m k : ℕ)
    (J : w.AuxNs3805 sc q a) (q' : ℕ) [NeZero q'] (ϖ : ℝ≥0) (R : ℕ) : AuxStruct302 w (Unit × Fin (m + 1) → ZMod q') :=
  nnrealDef_221 ϖ R fun v => aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (m + 1) => q') v (aux_sym_8906 k v)
    (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Unit × Fin (m + 1) => q) (aux_sym_8906 k v) fun _ => J)

def aux_sym_10693 {w : aux_sym_9833.AuxNs1686} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : aux_sym_6503) (f : ℕ → ℕ) (P : Nat.Primes)
    (E : aux_sym_1797 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then aux_sym_305.aux_decl_212 (w.sys P h) n ϖ m k (finsetSumDef_115 g f) fun o i => E o ((), i) else 0

def aux_sym_6869 (r m k n : ℕ) (g : aux_sym_6503) (i₀ kl aux_sym_2565 : ℕ) : aux_decl_584 m := fun i j μ =>
  (if j < n then ((5 * r - k : ℕ) : ℝ≥0) else 0) + (5 * m : ℝ≥0) * AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), i) j μ

def zmodDef_80 {w : aux_sym_9833.AuxNs1686} (r m k n : ℕ) (g : aux_sym_6503) (i₀ kl aux_sym_2565 : ℕ) (P : Nat.Primes)
    (E : aux_sym_1797 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then aux_sym_9833.Cone.aux_decl_413 (w.sys P h) n (aux_sym_6869 r m k n g i₀ kl aux_sym_2565) fun o i => E o ((), i) else 0

def nnrealDef_126 (g : aux_sym_6503) (f : ℕ → ℕ) (r k : ℕ) (α : Unit × Fin (r + 1)) : ℕ → ℝ → ℝ≥0 :=
  if (α.2 : ℕ) < k then 0 else nnrealFinsetIndicatorDef_6 g f

def nnrealDef_209 (g : aux_sym_6503) (f : ℕ → ℕ) (r m : ℕ) (α : Unit × Fin (r + 1)) : ℕ → ℝ → ℝ≥0 :=
  if m < (α.2 : ℕ) then 0 else nnrealFinsetIndicatorDef_6 g f

def zmodNnrealDef_25 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {f : ℕ → ℕ} {Q : ℕ} [NeZero Q] (r k m : ℕ)
    (J₁ : ∀ α, w.AuxNs3805 sc Q (nnrealDef_126 g f r k α)) (aux_sym_1634 : ∀ α, w.AuxNs3805 sc Q (nnrealDef_209 g f r m α)) (q' : ℕ) [NeZero q']
    (ϖ : ℝ≥0) (R : ℕ) : AuxStruct302 w (Unit × Fin (r + 1) → ZMod q') :=
  nnrealDef_221 ϖ R fun v => match v with
    | none => aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (r + 1) => q') none 0 (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => Q) 0 aux_sym_1634)
    | some u => aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (r + 1) => q') (some u) 0 (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => Q) 0 J₁)

def zmodDef_54 {w : aux_sym_9833.AuxNs1686} {r : ℕ} (n : ℕ) (a : aux_decl_584 r) (P : Nat.Primes)
    (E : aux_sym_1797 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then aux_sym_9833.Cone.aux_decl_413 (w.sys P h) n a fun o i => E o ((), i) else 0

def zmodDef_229 {P : Nat.Primes} {n r : ℕ} (k m : ℕ) (E : aux_sym_1797 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    aux_sym_1797 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) :=
  fun o α => aux_sym_305.aux_sym_60 r k m (fun l => E o ((), l)) α.2

end aux_sym_10207.aux_sym_142
