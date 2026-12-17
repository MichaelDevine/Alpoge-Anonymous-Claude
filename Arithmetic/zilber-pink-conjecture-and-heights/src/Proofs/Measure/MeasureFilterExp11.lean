module

public import Proofs.Measure.MeasureEventuallyFilter35

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

def aux_sym_10420 {n : ℕ} (o : Fin n) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if j = o then t else 0

def nnrealDef_31 {n : ℕ} (o : Fin n) (i : ℕ) (j : Fin n) : ℝ≥0 :=
  if j = o then i else if j < o then 1 else 0

def nnrealDef_68 {σ : Type} {n : ℕ} (o : σ → Fin n) (t : σ → ℝ≥0) (p : σ × Fin n) : ℝ≥0 :=
  aux_sym_10420 (o p.1) (t p.1) p.2

namespace AuxNs6363
variable (R : AuxNs6363)

def aux_sym_270 (Y : auxDef_6683) : Prop := ∀ ε > 0, R.AuxNs1162 Y fun i => Real.exp (ε * R.J i)

end AuxNs6363

namespace AuxStruct239
variable {R : AuxNs6363} (W : AuxStruct239 R)

def aux_sym_10063 (o : Fin R.n) (t : ℝ≥0) (Z : auxDef_6683) : W.X :=
  W.K (fun _ : Unit => Z) fun p => aux_sym_10420 o t p.2

def AuxStruct286 : Prop := ∀ (u u' : ℕ → ℕ) (ξ aux_sym_444 : ℝ≥0) (x z : W.X), (aux_sym_360.inf u).AuxNs149 R → (aux_sym_360.inf u').AuxNs149 R →
  ξ * (aux_sym_360.inf u).depth R = aux_sym_444 * (aux_sym_360.inf u').depth R →
  (aux_sym_360.inf u).depth R * W.aux_sym_5047 _ x (W.ν (.inf u) (ξ • z)) =
    (aux_sym_360.inf u').depth R * W.aux_sym_5047 _ x (W.ν (.inf u') (aux_sym_444 • z))

def Top (𝔭 : aux_sym_360) (w : W.X) : Prop := ∀ x, W.aux_sym_5047 𝔭 x (W.ν 𝔭 w) ≤ W.D x

def AuxNs465 (𝔭 : aux_sym_360) (w Θ : W.X) : Prop :=
  ∀ x, W.aux_sym_5047 𝔭 x (W.ν 𝔭 w) + aux_sym_6129 x Θ ≤ W.aux_sym_5047 𝔭 x (W.ν 𝔭 (w ⊞ Θ))

end AuxStruct239
end aux_sym_4249.AuxNs1028
