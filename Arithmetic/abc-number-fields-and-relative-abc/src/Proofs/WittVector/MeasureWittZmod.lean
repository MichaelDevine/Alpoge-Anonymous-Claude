import Proofs.WittVector.MeasureWittMatrix
import Proofs.Measure.MeasureZmodPrimeDefs12

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 zmodPrimeDef_17)

def auxDef_11538 : Prop := AuxNs5939 → wittMatrixZmodDef_2 E.aux_sym_5792.aux_decl_896

def auxDef_4871 : Prop := matrixZmodPrimeDef_10 → measureDef_16 → AuxNs5939

def AuxNs728 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (l : ℝ≥0) (E : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n)),
  AuxNs4129 ζ ξ κ l → AuxNs2909 (fun ω α => E α ω) → ∀ (σ : ℝ) (s : AuxStruct286),
    (G.AuxStruct286.M dep s (V := ι → AuxNs265 p)).eval (auxDef_2123 ξ E (aux_decl_863 dep p) σ) =
      (G.AuxStruct286.M dep s (V := ι → ZMod (p ^ n))).eval (G.aux_sym_7011 ζ E σ) ∧
    (G.AuxStruct286.AuxStruct4 dep s (V := ι → AuxNs265 p)).eval (auxDef_2123 ξ E (aux_decl_863 dep p) σ) =
      (G.AuxStruct286.AuxStruct4 dep s (V := ι → ZMod (p ^ n))).eval (G.aux_sym_7011 ζ E σ) ∧
    evalDef_17 ξ E (aux_decl_863 dep p) σ s = G.zmodEvalDef s ζ E σ ∧
    ∀ (ω : ι → ℝ≥0) (γ : ℝ), (G.AuxStruct286.S dep s (V := ι → AuxNs265 p) (.c ω γ)).eval (auxDef_2123 ξ E (aux_decl_863 dep p) σ) =
      (G.AuxStruct286.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (G.aux_sym_7011 ζ E σ)

def zmodPrimeNnrealDef_5 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (l : ℝ≥0) (E : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n))
  (d : AuxStruct249 ζ κ (aux_sym_10603 dep) E) (P : aux_sym_5591) (s : AuxStruct286) (σ : ℝ), AuxNs4129 ζ ξ κ l → Nonempty (G.aux_sym_788 dep) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → ∀ (z : ι → AuxNs265 p) (T : Finset ι) (θ : ℝ),
    (G.AuxStruct286.S dep s (.t z T θ)).eval (auxDef_2123 ξ E (aux_decl_863 dep p) σ) =
      d.aux_sym_3431.M P ⊓ zmodFinsetDef_25 ξ E z T ((aux_sym_325 dep T).card * P.A - θ * P.N) ⊔ d.aux_sym_3431.AuxStruct4 P

def primeDef_166 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]
  (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxStruct92 p Ω (aux_sym_10603 dep) κ) (P : aux_sym_5591) (D : ℕ) (m : AuxNs462 X P D), primeDef_39 →
  P.AuxNs149 (aux_sym_10603 dep) κ → P.R + P.Δ + 3 ≤ p →
  ∃ (h : aux_decl_146 p (dep := dep) m.a.T D P.N) (χ : (ι → AuxNs265 p) → AuxStruct4 (aux_sym_7932 p) dep),
    (∀ y, mvpolyLinearMapFinsetDef_4 h.π (χ y) y) ∧ ∀ x y, auxDef_100 D x y → aux_decl_827 D m.a.T h.ϱ (χ y) x

def wittZmodPrimeDef : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (l : ℝ≥0) (E : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n))
  (P : aux_sym_5591) (s : Finset (ι → AuxNs265 p)), AuxNs3243 → wittZmodPrimeDef_5 → p ≠ 2 → (∀ i, dep i ≤ n) →
  AuxNs4129 ζ ξ κ l → AuxNs2909 (fun ω α => E α ω) → P.AuxNs149 (aux_sym_10603 dep) κ →
  ∃ (d : AuxStruct249 ζ κ (aux_sym_10603 dep) E) (D : ℕ) (m : AuxNs462 d.aux_sym_3431 P D), ∀ y ∈ s, ∀ x, auxDef_100 D x y → ∀ T : Finset ι,
    (aux_sym_325 dep T).Nonempty → ∀ d' (a : ℝ), a ≤ ∑ β ∈ aux_sym_325 dep T, (P.A + P.Δ - 3 - AuxNs5507.aux_sym_8177 p (aux_sym_10603 dep) D d' β) →
      (m.a.G.aux_sym_60 {d'}).linearMapDef_4 (aux_sym_2167 m.a.T x) ≤
        m.lift (zmodFinsetDef_25 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T a)

def zmodPrimeNnrealDef_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (l : ℝ≥0) (E : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n))
  (d : AuxStruct249 ζ κ (aux_sym_10603 dep) E) (P : aux_sym_5591), matrixZmodPrimeDef_10 → AuxNs4129 ζ ξ κ l → P.AuxNs149 (aux_sym_10603 dep) κ →
  ∀ (z : ι → AuxNs265 p) (T : Finset ι) (a : ℝ), (aux_sym_325 dep T).Nonempty →
    aux_sym_3844.aux_sym_6360 (d.aux_sym_3431.M P ⊓ zmodFinsetDef_25 ξ E z T a ⊔ d.aux_sym_3431.AuxStruct4 P) =
      aux_sym_3844.aux_sym_6360 (d.aux_sym_3431.M P ⊓ d.aux_sym_3431.Y 0 (aux_sym_4076 (aux_sym_325 dep T)) 0 a ⊔ d.aux_sym_3431.AuxStruct4 P)

def AuxNs4815 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] (D : ℕ)
  (y : ι → AuxNs265 p), ∃ x : aux_sym_384 dep → AuxNs265 p, auxDef_100 D x y

def wittZmodPrimeDef_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (l : ℝ≥0) (E : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n))
  (P : aux_sym_5591) (ok : P.AuxNs149 (aux_sym_10603 dep) κ) (h_step_26491 : P.R + P.Δ + 3 ≤ p) (s : Finset (ι → AuxNs265 p)), p ≠ 2 →
  (∀ i, dep i ≤ n) → AuxNs4129 ζ ξ κ l → AuxNs2909 (fun ω α => E α ω) →
  ∃ (d : AuxStruct249 ζ κ (aux_sym_10603 dep) E) (D : ℕ) (m : AuxNs462 d.aux_sym_3431 P D) (h : aux_decl_146 p (dep := dep) m.a.T D P.N), ∀ y ∈ s,
    ∀ T : Finset ι, (aux_sym_325 dep T).Nonempty →
      FinsetSumStruct4 (G.auxDef_7393 d ok h_step_26491 h) y T (zmodFinsetDef_25 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T)

def auxDef_4600 : Prop := primeDef_39 → AuxNs3243 → matrixZmodPrimeDef_10 → wittZmodPrimeDef_5 → primeDef_166 →
  wittZmodPrimeDef → zmodPrimeNnrealDef_4 → AuxNs4815 → wittZmodPrimeDef_4

def wittZmodPrimeDef_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (l : ℝ≥0) (E : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n))
  (d : AuxStruct249 ζ κ (aux_sym_10603 dep) E) (P : aux_sym_5591) (ok : P.AuxNs149 (aux_sym_10603 dep) κ) (h_step_26491 : P.R + P.Δ + 3 ≤ p) (D : ℕ) (m : AuxNs462 d.aux_sym_3431 P D)
  (h : aux_decl_146 p (dep := dep) m.a.T D P.N) (s : AuxStruct286) (σ : ℝ) (k : ℕ) {V : Type} (y : V → ι → AuxNs265 p) (a : AuxNs4792 ι V),
  AuxNs728 → zmodPrimeNnrealDef_5 → AuxNs4129 ζ ξ κ l → (∀ i, 0 < dep i ∧ dep i ≤ n) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → a.AuxNs149 k →
  (∀ v T θ, a = .t v T θ → (aux_sym_325 dep T).Nonempty → FinsetSumStruct4 (G.auxDef_7393 d ok h_step_26491 h) (y v) T
      (zmodFinsetDef_25 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y v i)) T)) →
  aux_decl_732 (G.auxDef_7393 d ok h_step_26491 h)
    ((G.AuxStruct286.S dep s (G.auxDef_14061 (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
      (auxDef_2123 ξ E (aux_decl_863 dep p) σ)) (submoduleDef_4 p dep P.N y a)

def auxDef_3355 : Prop := wittZmodPrimeDef_4 → AuxNs728 → zmodPrimeNnrealDef_5 → wittZmodPrimeDef_2 → AuxNs1141 → measureDef_16

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
