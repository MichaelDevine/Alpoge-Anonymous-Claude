import Proofs.Metric.ZmodDistLogDefs3
import Proofs.Measure.MeasureZmodNnreal2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_96
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def AuxStruct302 (S : AuxNs1460 d n) (Z : σ → auxDef_263) (p m : ℝ) : Prop :=
  S.AuxNs6603 m fun P => ∃ E, zmodDef_125 ((P : ℕ) ^ n) Z E p

abbrev auxDef_2943 (A : aux_sym_279) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def auxDef_12249 (S : AuxNs1460 d n) (w : auxDef_2943 A n σ) : Prop :=
  ∀ P ∈ S.W, ∀ E (g : aux_sym_4202), AuxNs2909 (fun ω α => E α ω) → g • w P E = w P fun α => aux_decl_574 g (E α)

def distDef_20 (S : AuxNs1460 d n) (Z : σ → auxDef_263) (w : auxDef_2943 A n σ) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.AuxNs6603 m fun P => ∀ E, zmodDef_125 ((P : ℕ) ^ n) Z E p → dist (A.auxDef_6224 P y) (w P E) ≤ e

def AuxNs5071 (S : AuxNs1460 d n) (Z : σ → auxDef_263) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  distDef_20 S Z (fun P E => S.ζ P E a) y e p m

def aux_decl_973 (S : AuxNs1460 d n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * aux_decl_156 σ n S.κ x y * b y

def aux_sym_1573 (S : AuxNs1460 d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(aux_decl_973 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def aux_sym_9582 (S : AuxNs1460 d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.aux_sym_10696) +
    Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2)

end aux_sym_5167.E.aux_sym_96
