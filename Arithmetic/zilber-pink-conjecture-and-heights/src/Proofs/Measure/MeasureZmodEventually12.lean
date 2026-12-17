module

public import Proofs.Measure.MeasureSubgroupZmod8

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs131 aux_sym_740 IsRat AuxNs6603)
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

variable {A : aux_sym_279} (d : AuxNs273 A) (n C₀ : ℕ)

def AuxNs4656 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in aux_decl_282,
  ∀ (𝒮 : AuxStruct302 A n C₀ s) (V : aux_sym_1797 → ℤ), AuxNs2627 s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.aux_decl_53 n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧
    AuxNs1031 𝒮 (s.aux_sym_5656 a) (s.aux_sym_5656 a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
abbrev auxDef_12253 (s : Sc) (n C₀ j : ℕ) := Box (s.aux_decl_53 n C₀ (ex n j + 1)) (s.aux_decl_53 n C₀ (ex n j))
structure AuxNs10 {s : Sc} (𝒮 : AuxStruct302 A n C₀ s) {j : ℕ} (B : auxDef_12253 s n C₀ j) (G : A.M.F)
    (ε D : ℝ) : Prop where
  rat : IsRat d G (s.t + 1) D
  lift : AuxNs1031 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (aux_sym_1850 B.Y)
  off : ∃ I, AuxNs6681 I G ∧ aux_sym_225 (s.aux_decl_53 n C₀ (ex n j + 1)) B.aux_sym_7812 ∉ I
structure AuxNs343 {s : Sc} (𝒮 : AuxStruct302 A n C₀ s) {j : ℕ} (B : auxDef_12253 s n C₀ j) (y : A.M.F)
    (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  aux_sym_2478 : dist y (aux_decl_921 B.X y) ≤ s.aux_sym_1530 2
  shadow : AuxNs6603 ε fun p => ∃ yo, AuxStruct242 (𝒮 p).T j (ε * s.lam) yo ∧ aux_sym_740 (yo B.X) R ∧
    dist (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (yo B.X)) ≤ ε * s.lam
def AuxNs3684 {s : Sc} {j : ℕ} (B : auxDef_12253 s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  AuxNs6603 ς fun p : aux_sym_4191 C₀ s.J =>
    dist (B.g p.1 • (A.auxDef_6224 p.1 y ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • A.auxDef_6224 p.1 G))
      (A.auxDef_6224 p.1 y ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • A.auxDef_6224 p.1 G) ≤ e
variable (n C₀)
def AuxNs21 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in aux_decl_282, ∀ 𝒮 : AuxStruct302 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ AuxNs6603 (s.aux_sym_5656 a) fun p =>
    ∃ yo, AuxStruct242 (𝒮 p).T j (s.aux_sym_5656 a * s.lam) yo ∧
    AuxStruct325 (𝒮 p).T s j (s.aux_sym_5656 a * s.lam) (s.aux_decl_53 n C₀ (ex n j)) yo ∧
    dist (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (yo (aux_sym_271 (s.aux_decl_53 n C₀ (ex n j + 1)) l))) ≤
      s.aux_sym_5656 a * s.lam
def AuxNs258 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in aux_decl_282, ∀ 𝒮 : AuxStruct302 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ AuxNs6603 (s.aux_sym_5656 a) fun p =>
    ∃ yh, aux_sym_7899 (𝒮 p).T j (s.aux_sym_5656 a * s.lam) yh ∧
    ∀ E, aux_sym_7357 s E (aux_sym_1850 (aux_sym_271 (s.aux_decl_53 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (yh E)) ≤ s.aux_sym_5656 a * s.lam
def AuxNs391 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in aux_decl_282, ∀ 𝒮 : AuxStruct302 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    AuxNs1031 𝒮 (s.aux_sym_5656 a) (s.aux_sym_5656 a * s.lam) y (fun p => (𝒮 p).T.q j)
      (aux_sym_1850 (aux_sym_271 (s.aux_decl_53 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
def zmodDef_297 {s : Sc} (𝒮 : AuxStruct302 A n C₀ s)
    (x : ∀ p : aux_sym_4191 C₀ s.J, (aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, AuxNs131 s.J z L → ∃ y, IsRat d y (s.t + 1) D ∧ AuxNs1031 𝒮 ε ε y x L
def Sc.AuxNs336 (s : Sc) : ℝ := (1 + 3 / √s.t) * lo s.aux_sym_36 s.lam * aux_sym_197 s.aux_sym_36
variable (n C₀)
def AuxNs606 (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in aux_decl_282,
  ∀ (𝒮 : AuxStruct302 A n C₀ s) (z : ℝ), 10 * s.AuxNs4597 n C₀ ≤ z → z ≤ C₁ * s.J →
  zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G j) z (s.aux_sym_5656 a) (s.AuxNs336 * j * z + s.lam ^ c)

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
