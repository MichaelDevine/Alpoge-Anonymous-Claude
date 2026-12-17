import Proofs.Metric.ZmodDistNnreal8

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs96
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ}

def auxDef_12172 (I : Finset aux_sym_247) (g : aux_sym_4202) : Prop := ∃ K : Finset aux_sym_247, Disjoint I K ∧ Renaming g.1 K

def auxDef_200 (S : AuxNs1460 d n) (I : Finset aux_sym_247) (y : A.M.F) (e m : ℝ) : Prop :=
  S.AuxNs6603 m fun P => ∃ (Γ : Type) (E : aux_sym_1797 → Γ) (w : (A.res P).M.F), Indep E (aux_sym_1256.aux_sym_9859 I) ∧
    (∀ h : aux_sym_4202, aux_decl_574 h E = E → h • w = w) ∧ dist (A.auxDef_6224 P y) w ≤ e

def auxDef_12039 (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → auxDef_263) (y : A.M.F)
    (e p m : ℝ) : Prop :=
  S.AuxNs6603 m fun P => ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), zmodDef_125 ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : aux_sym_4202, (∀ α, aux_decl_574 h (E α) = E α) → h • w = w) ∧ dist (A.auxDef_6224 P y) w ≤ e

def aux_sym_311 (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset aux_sym_247) (F : σ → auxDef_263)
    (g : aux_sym_4202) (p m : ℝ) : Prop :=
  S.AuxNs6603 m fun P => ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), zmodDef_125 ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => aux_decl_574 g⁻¹ (E α) ω) (aux_sym_1256.aux_sym_9859 I)

structure AuxNs215 (S : AuxNs1460 d n) (I : Finset aux_sym_247) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.AuxNs1402 y → S.AuxNs1402 z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : aux_sym_4202) (y : A.M.F), auxDef_12172 I g → S.AuxNs1402 y → Φ y - a' * aux_sym_2804 y.aux_sym_2728 ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.AuxNs1402 y → Φ y ≤ a * aux_sym_2804 y.aux_sym_2728

end aux_sym_5167.E.AuxNs96
