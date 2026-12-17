import Proofs.Measure.MeasureZmodPrime3
import Proofs.Measure.MeasureSubgroupZmod
import Proofs.Measure.MeasurablePrimeDist

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

structure AuxNs4519 (p n : ℕ) (l θ R : ℝ≥0) (t J : ℝ) : Prop where
  aux_sym_650 : 7 ≤ p
  sum : θ + R = 3 * l
  le : θ ≤ 2 * l ∧ l ≤ R ∧ R ≤ 2 * l
  aux_sym_6188 : n * Real.log p ≤ t ^ 2 ∧ 4 ≤ t ∧ t ^ 2 ≤ J
  aux_sym_2300 : 16 * l * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) ≤ 1

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {j : ℕ}

def pre (c : ℝ≥0) (x : aux_sym_6687 W j) : aux_sym_6687 W (j + 1) := fun L => c • aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ x (aux_sym_5456 p j ∘ L)
def aux_decl_293 {D : AuxNs413 W} {η l : ℝ} (L : AuxNs896 D η l) : ℕ → ∀ j, aux_sym_6687 W j
  | i + 1, j + 1 => auxDef_6216 (aux_decl_293 L i j)
  | _, j => L.G j
structure DistNnrealStruct (l θ R : ℝ≥0) (t : ℝ) (x : aux_sym_6687 W (j + 1)) (x' : aux_sym_6687 W j) (q : aux_sym_6687 W (j + 1)) :
    Prop where
  aux_sym_2841 : AuxStruct273 x ∧ AuxStruct273 x' ∧ AuxStruct273 q
  le : Le x (aux_sym_9505 W) ∧ Le x' (aux_sym_9505 W) ∧ Le q fun E => R • aux_sym_9505 W E
  split : ∀ {Δ : Type} A₁ A₂ (Z : aux_sym_1797 → Δ) (c : Fin 3 → W.M.F), AuxNs2909 (aux_sym_352 A₁ A₂) →
      Indep (aux_sym_352 A₁ A₂) Z → (∀ v, aux_sym_34 Z (c v)) →
    dist (nnrealDef_28 θ fun v => (l • x (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ c v)
      ((q (aux_decl_292 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ nnrealDef_28 θ c) ^ 2 ≤
          20 * l * t * aux_sym_2804 (aux_sym_10645 (nnrealDef_28 θ c))
def zmodNnrealDef_17 (θ : ℝ≥0) (y : aux_sym_6687 W (j + 1)) (y' : aux_sym_6687 W j) (E E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))) : W.M.F :=
  nnrealDef_28 θ fun v => y (aux_decl_292 E E₂ ((aux_sym_1186 v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂
def nnrealDef_24 (θ : ℝ≥0) (y : aux_sym_6687 W (j + 1)) (y' : aux_sym_6687 W j) (y₄ : aux_sym_6687 W (j + 1)) : Prop :=
  Eqv y₄ ∧ ∀ E E₂, AuxNs2909 (aux_sym_352 E E₂) → y₄ E = aux_decl_921 E (zmodNnrealDef_17 θ y y' E E₂)

section Source
variable {Δ : Type} {Q : ℕ} [NeZero Q] (Z : aux_sym_1797 → Δ) (x : Δ → ZMod Q) (a : W.M.F)
structure AuxNs86 (j : ℕ) (m J : ℝ) : Prop where
  loc : Loc Z
  aux_sym_4795 : AuxNs2909 (x ∘ Z)
  fix : aux_sym_34 Z a
  size : 2 * (p : ℝ) ^ j ≤ m ∧ m * J ^ 5 ≤ Q ∧ Real.log Q ≤ J
def nnrealDef_212 (l : ℝ≥0) (V : aux_sym_1797 → ℤ) : W.M.F := aux_decl_921 V (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) V))
def nnrealDef_100 (l : ℝ≥0) (Y : aux_sym_6687 W j) : Prop :=
  Eqv Y ∧ ∀ E, AuxNs2909 E → Indep E Z → Y E = nnrealDef_212 Z x a l (aux_sym_1850 E)
def AuxNs4561 {Γ : Type} (J : ℝ) (T : aux_sym_1797 → Γ) (S : Γ → ℤ) (g : auxDef_4947) : Prop :=
  aux_decl_574 g T = T ∧ aux_sym_297 (fun ω => aux_decl_574 g (x ∘ Z) ω ≠ aux_sym_76 (x ∘ Z) (S ∘ T) ω) ≤ J⁻¹ ^ 3
def AuxStruct325 (j : ℕ) (m J d : ℝ) : Prop := ∀ {Γ : Type} (T : aux_sym_1797 → Γ) (S : Γ → ℤ), Indep T Z →
  (∀ ω, |(S (T ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (T ω)) → ∃ g, AuxNs4561 Z x J T S g ∧ dist (g • a) a ≤ d
def aux_sym_6592 (q : aux_sym_6687 W j) (m J d : ℝ) : Prop :=
  ∀ {Γ : Type} (T : aux_sym_1797 → Γ) (S : Γ → ℤ), Indep T Z → (∀ ω, |(S (T ω) : ℝ)| ≤ m) →
  AuxNs2909 (aux_sym_4713 (p ^ j) (S ∘ T)) → ∃ g, AuxNs4561 Z x J T S g ∧
      dist (g • a ⊞₂ q (aux_sym_4713 _ (S ∘ T))) (a ⊞₂ q (aux_sym_4713 _ (S ∘ T))) ≤ d
def aux_sym_9554 (r : aux_sym_6687 W j) (d : ℝ) : Prop := AuxNs1023 d r Z (fun z => ((x z).val : ZMod (p ^ j))) a
end Source

def aux_sym_1233 {D : AuxNs413 W} {η l : ℝ} (L : AuxNs896 D η l) (n : ℕ) (E : aux_sym_1797 → Fin n → ZMod (p ^ n)) :
    W.M.F :=
  aux_sym_4518 Finset.univ fun i : Fin n => aux_sym_2232 η l • (L.G (n - i)).up n fun ω => E ω i
structure AuxNs423 (n : ℕ) (q : ℕ → ℕ) where
  idx : ℕ → ℕ
  box : ∀ i : Fin n, Box (q i) (q (i + 1))
  aux_sym_1207 : ∀ i : Fin n, (box i).aux_sym_7812 = idx i ∧ (box i).aux_sym_4378 = idx (i + 1)
abbrev AuxNs423.X {n q} (c : AuxNs423 n q) (i : ℕ) : aux_sym_1797 → ZMod (q i) := aux_sym_271 (q i) (c.idx i)
abbrev AuxNs423.name {n q} (c : AuxNs423 n q) (i : ℕ) : aux_sym_247 := aux_sym_225 (q i) (c.idx i)
def AuxNs4698 {D : AuxNs413 W} {η l : ℝ} (L : AuxNs896 D η l) {n q} (c : AuxNs423 n q) (I : Finset aux_sym_247)
    (δ : ℝ) (u : W.M.F) : Prop :=
  ∀ E : aux_sym_1797 → Fin n → ZMod (p ^ n), AuxNs2909 E → Indep E (aux_sym_9859 I) →
    dist (aux_sym_1233 L n (fun ω i => E ω i + aux_sym_4713 _ (aux_sym_1850 (c.X i)) ω) ⊞₂ u) (aux_sym_1233 L n E ⊞₂ u) ≤ δ

end aux_sym_5167.E.AuxNs6906
