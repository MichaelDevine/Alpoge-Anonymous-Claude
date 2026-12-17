module

public import Proofs.Measure.MeasureZmodPrime164
public import Proofs.Measure.MeasureEventuallyFilterLe45
public import Proofs.Measure.MeasureFilterDistLe25

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (Box aux_sym_7357 distDef_23 Sc aux_sym_1850 aux_sym_76)
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_105 up)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Box
export _root_.aux_sym_4249.aux_sym_1256.Box (X Y)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Box
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
export _root_.aux_sym_4249.aux_sym_1256.Sc (lam)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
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

namespace Sc
open _root_.aux_sym_4249.aux_sym_1256.Sc
def aux_decl_53 (s : Sc) (n C₀ k : ℕ) : ℕ := s.aux_sym_363 n C₀ ^ k + 2
instance (s : Sc) (n C₀ k : ℕ) : NeZero (s.aux_decl_53 n C₀ k) := ⟨Nat.succ_ne_zero _⟩
theorem aux_le_lem_3922 (s : Sc) (n C₀ k : ℕ) : 2 ≤ s.aux_decl_53 n C₀ k := le_add_self
def aux_sym_9989 (s : Sc) : ℝ≥0 := s.lam.toNNReal
def aux_sym_7793 (s : Sc) (r : ℕ) : ℝ≥0 := (s.t ^ r).toNNReal
def aux_sym_5344 (s : Sc) (c : ℕ) : ℝ≥0 := (s.aux_sym_1530 c).toNNReal
def aux_sym_3125 (s : Sc) (C₀ : ℕ) : ℕ := ⌊s.J ^ (3 * C₀)⌋₊
end Sc
def ex (n j : ℕ) : ℕ := 50 + 2 * (n - j)
def auxDef_10778 (K : Type) [Field K] {m : ℕ} (i : Fin (m + 1)) : K := (((i : ℕ) + 1 : ℕ) : K)
def Box.aux_sym_9640 {q q' : ℕ} (B : Box q q') : aux_sym_1797 → ZMod q := aux_decl_574 (B.g 6) B.X

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {lam η : ℝ} (T : AuxStruct14 W n lam η)
variable {q : ℕ} [NeZero q]

structure AuxStruct242 (j : ℕ) (δ : ℝ) (yo : (aux_sym_1797 → ZMod q) → W.M.F) : Prop where
  eqv : Eqv yo
  aux_sym_9054 : ∀ X, AuxNs2909 X → AuxNs1023 δ (T.q j) X (fun x => (x.val : ZMod (p ^ n))) (yo X)
  up : distDef_23 δ yo fun X => aux_sym_11024 η lam • aux_sym_9505 W X
def AuxStruct325 (s : Sc) (j : ℕ) (δ : ℝ) (q' : ℕ) [NeZero q'] (yo : (aux_sym_1797 → ZMod q) → W.M.F) : Prop :=
  ∀ (X : aux_sym_1797 → ZMod q) (Y : aux_sym_1797 → ZMod q') (E : aux_sym_1797 → ZMod (p ^ n)), AuxNs2909 (aux_sym_352 X Y) →
    aux_sym_7357 s E (aux_sym_1850 Y) →
    dist (yo (aux_sym_76 X fun ω => p * aux_sym_1850 Y ω) ⊞₂ aux_sym_11024 η lam • T.G j E) (yo X ⊞₂ aux_sym_11024 η lam • T.G j E) ≤ δ
structure AuxNs2375 (j : ℕ) (δ m : ℝ) (yo : (aux_sym_1797 → ZMod q) → W.M.F) : Prop where
  one : ∀ (X : aux_sym_1797 → ZMod q) (V : aux_sym_1797 → ℤ), AuxNs2909 X → Indep X V →
    (∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) →
    dist (yo (aux_sym_76 X V)) (yo X) ≤ δ
  two : ∀ (X : aux_sym_1797 → ZMod q) (E : aux_sym_1797 → ZMod (p ^ n)), AuxNs2909 (aux_sym_352 X E) →
    dist (yo (aux_sym_76 X fun ω => -(p * aux_sym_1850 E ω)) ⊞₂ aux_sym_11024 η lam • T.G j E) (yo X ⊞₂ aux_sym_11024 η lam • T.G j E) ≤ δ
structure aux_sym_7899 (j : ℕ) (δ : ℝ) (yh : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F) : Prop where
  eqv : Eqv yh
  up : distDef_23 δ yh fun E => lam.toNNReal • aux_sym_9505 W E
  low : distDef_23 δ (fun E => lam.toNNReal • T.G (j + 1) E) yh
  high : distDef_23 δ yh fun E => lam.toNNReal • T.f j E
def aux_sym_5078 {q q' : ℕ} (θ : ℝ≥0) (B : Box q q') (z : W.M.F) : W.M.F :=
  aux_sym_23 W θ (aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) (fun v => B.g (aux_sym_1186 v) • z) 6)

variable {T}
theorem AuxStruct242.mono {j δ δ'} {yo : (aux_sym_1797 → ZMod q) → W.M.F} (h : AuxStruct242 T j δ yo) (hδ : δ ≤ δ') :
    AuxStruct242 T j δ' yo :=
  ⟨h.eqv, fun X hX E hE hI => (h.aux_sym_9054 X hX E hE hI).trans hδ,
    fun E E' hE => (h.up E E' hE).trans hδ⟩
theorem AuxStruct325.mono {s j δ δ' q'} [NeZero q'] {yo : (aux_sym_1797 → ZMod q) → W.M.F} (h : AuxStruct325 T s j δ q' yo)
    (hδ : δ ≤ δ') : AuxStruct325 T s j δ' q' yo :=
  fun X Y E hU hH => (h X Y E hU hH).trans hδ
theorem AuxNs2375.mono {j δ δ' m} {yo : (aux_sym_1797 → ZMod q) → W.M.F} (h : AuxNs2375 T j δ m yo)
    (hδ : δ ≤ δ') : AuxNs2375 T j δ' m yo :=
  ⟨fun X V hX hI hV => (h.one X V hX hI hV).trans hδ, fun X E hU => (h.two X E hU).trans hδ⟩
theorem aux_sym_7899.mono {j δ δ'} {yh : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} (h : aux_sym_7899 T j δ yh) (hδ : δ ≤ δ') :
    aux_sym_7899 T j δ' yh :=
  ⟨h.eqv, fun E E' hE => (h.up E E' hE).trans hδ, fun E E' hE => (h.low E E' hE).trans hδ,
    fun E E' hE => (h.high E E' hE).trans hδ⟩
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
