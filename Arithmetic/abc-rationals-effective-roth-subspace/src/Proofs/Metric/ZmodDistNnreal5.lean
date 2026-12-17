import Proofs.Metric.ZmodDistLogDefs2

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs6801

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def aux_decl_738 (S : AuxNs2854 d n) (Z : σ → auxDef_3536) (p m : ℝ) : Prop :=
  S.AuxNs6862 m fun P => ∃ E, AuxNs2068 ((P : ℕ) ^ n) Z E p

abbrev zmodDef_201 (A : aux_sym_279) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def auxDef_9306 (S : AuxNs2854 d n) (w : zmodDef_201 A n σ) : Prop :=
  ∀ P ∈ S.aux_sym_5528, ∀ E (g : aux_sym_4202), AuxNs2909 (fun ω α => E α ω) → g • w P E = w P fun α => aux_decl_574 g (E α)

def AuxNs1308 (S : AuxNs2854 d n) (Z : σ → auxDef_3536) (w : zmodDef_201 A n σ) (y : A.M.F) (e p m : ℝ) :
    Prop :=
  S.AuxNs6862 m fun P => ∀ E, AuxNs2068 ((P : ℕ) ^ n) Z E p → dist (A.auxDef_6224 P y) (w P E) ≤ e

def AuxNs4748 (S : AuxNs2854 d n) (Z : σ → auxDef_3536) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p m : ℝ) : Prop :=
  AuxNs1308 S Z (fun P E => S.aux_sym_5969 P E a) y e p m

def sumDef_16 (S : AuxNs2854 d n) (a b : σ × Fin n → ℝ) : ℝ :=
  ∑ x, ∑ y, a x * aux_decl_156 σ n S.κ x y * b y

def nnrealDef_119 (S : AuxNs2854 d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(sumDef_16 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def nnrealCardSumDef_4 (S : AuxNs2854 d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.aux_sym_4213) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.aux_sym_2456) +
    Fintype.card (σ × Fin n) * (2 * S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^ 2)

end aux_sym_4781.AuxNs6801
