import Proofs.WittVector.WittMvpolyMatrix32

open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.E.aux_sym_5792 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (zmodPrimeDef_17)

section AuxNs5479
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def matrixDef_230 (dep : ι → ℕ) (y : ι → AuxNs265 p) : Matrix (G.AuxStruct196 dep) (G.AuxStruct196 dep) (AuxNs265 p) :=
  Matrix.of (G.aux_sym_53 dep y fun a => Pi.single a 1)

def auxDef_7564 (dep : ι → ℕ) : G.AuxStruct196 dep → G.AuxStruct196 dep → AuxNs265 p := fun a => Pi.single a 1
end AuxNs5479

def AuxNs5194 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] {ι A : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → AuxNs265 p) (w : G.AuxStruct196 dep → A → AuxNs265 p),
    AuxNs564 (matrixDef_230 dep y) ∧ Matrix.of (G.aux_sym_53 dep y w) = matrixDef_230 dep y * Matrix.of w

def tendstoNhdsEvalDef : Prop := ∀ {α L : Type} [aux_sym_7861 L] (x : aux_sym_7815 α) (f : α → aux_sym_6440 L) (b : α → ℝ),
  Tendsto (fun ε => AuxStruct315.val (x.eval fun a => (f a).step (b a - ε))) (𝓝[>] 0)
    (𝓝 (AuxStruct315.val (x.eval fun a => (f a).step (b a))))

def AuxNs2001 : Prop := ∀ {α L : Type} [aux_sym_7861 L] (x : aux_sym_7815 α) (f g : α → aux_sym_6440 L) (b : α → ℝ),
  (∀ ε > 0, ∃ Θ : LatticeHom L L, (∀ u, AuxStruct315.val (Θ u) = AuxStruct315.val u) ∧
    x.AuxNs366 fun a => ∀ c, Θ ((f a).step c) ≤ (g a).step (c - ε) ∧ (g a).step c ≤ Θ ((f a).step (c - ε))) →
  AuxStruct315.val (x.eval fun a => (f a).step (b a)) = AuxStruct315.val (x.eval fun a => (g a).step (b a))

def AuxNs6172 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n)
  (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (l : ℝ≥0) {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  (dep : ι → ℕ) (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : G.AuxStruct196 dep → A → AuxNs265 p) (σ : ℝ) (x : aux_sym_7815 (G.AuxNs470 dep (ι → AuxNs265 p))),
    AuxNs4129 ζ ξ κ l → AuxNs2909 (fun ω α => Z α ω) → AuxNs564 (Matrix.of w) →
    ∃ E : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n), AuxNs2909 (fun ω α => E α ω) ∧
      AuxStruct315.val (x.eval (auxDef_2123 ξ Z w σ)) = AuxStruct315.val (x.eval (auxDef_2123 ξ E (auxDef_7564 dep) σ))

def zmodPrimeNnrealDef : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n)
  (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (E E' : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n)) (σ : ℝ) (x : aux_sym_7815 (G.AuxNs470 dep (ι → AuxNs265 p))),
    AuxNs4129 ζ ξ κ l → AuxNs2909 (fun ω α => E α ω) → AuxNs2909 (fun ω α => E' α ω) →
    AuxStruct315.val (x.eval (auxDef_2123 ξ E (auxDef_7564 dep) σ)) = AuxStruct315.val (x.eval (auxDef_2123 ξ E' (auxDef_7564 dep) σ))

end aux_sym_5167.aux_sym_10058.aux_sym_8238
