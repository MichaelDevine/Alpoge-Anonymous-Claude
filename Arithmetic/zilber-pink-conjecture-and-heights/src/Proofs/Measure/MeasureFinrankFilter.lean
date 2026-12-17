import Proofs.General.ExpLogSqrt
import Proofs.Measure.MeasureZmodPrime160

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_5792
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

abbrev aux_sym_5 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) : ℕ := Fintype.card (aux_sym_9450.aux_sym_384 dep)

def auxDef_9887 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) (Q : AuxNs2746 dep → ℝ → Prop) : Prop :=
  ∀ S : AuxNs2746 dep, S.P.ε ≤ ε₀ → Q S C

def measureCardDef : Prop := ∀ (B : Type) [Fintype B], ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (auxDef_11378 B (N + s)) ≤ (1 + aux_sym_3048 (Fintype.card B) * (s / N)) * volume.real (auxDef_11378 B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (aux_sym_8954 τ (c + s) (N + s)) ≤ volume.real (aux_sym_8954 τ c N) + aux_sym_3048 (Fintype.card B) * (s / N) * volume.real (auxDef_11378 B N)

def auxDef_4928 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  auxDef_9887 dep (aux_sym_65 (aux_sym_5 dep)) 1 fun S C => ∃ t, S.AuxStruct27 t C

def measureDef_8 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : AuxNs2746 dep),
  S.prodDef_64 * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) ≤
    (aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
  ((aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
    S.prodDef_64 * ((1 + aux_sym_10311 (aux_sym_5 dep) * S.P.ε) * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N))

def measureCardDef_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : AuxNs2746 dep), ∃ V' : ℝ,
  S.prodDef_64 * V' ≤ (aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) 0 0
    (S.P.N - 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
  V' ≤ volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) ∧
  (1 - auxDef_8745 (aux_sym_5 dep) * S.P.ε) * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) ≤ V'

def cardDef_120 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : AuxNs2746 dep)
  (τ : aux_sym_9450.aux_sym_384 dep → ℝ) (c : ℝ), AuxNs4360.aux_sym_7418 τ →
  AuxNs4360.aux_sym_9299 S τ (c + 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) ≤
    AuxNs4360.aux_sym_9299 S τ c S.P.N + auxDef_611 (aux_sym_5 dep) * S.P.ε * S.X.aux_sym_7933 S.P

def cardDef_19 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ) (S : AuxNs2746 dep) t,
  S.AuxStruct27 t C₀ → ∀ (τ : aux_sym_9450.aux_sym_384 dep → ℝ) (c c' : ℝ), AuxNs4360.aux_sym_7418 τ →
  c + Fintype.card (aux_sym_9450.aux_sym_384 dep) ≤ c' + 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ →
  AuxNs4360.aux_sym_4293 S τ c * aux_sym_6360 (S.aux_decl_164 t) ≤ AuxNs4360.aux_sym_9299 S τ c' S.P.N + auxDef_10824 (aux_sym_5 dep) C₀ * S.P.ε * S.X.aux_sym_7933 S.P

def cardDef_122 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  auxDef_9887 dep (auxDef_7220 (aux_sym_5 dep) C₀) 1 fun S C => ∀ t, S.AuxStruct27 t C₀ →
    |Fintype.card (aux_sym_6119 S.p dep S.P.N) * aux_sym_6360 (S.aux_decl_164 t) - S.X.aux_sym_7933 S.P| ≤ C * S.P.ε * S.X.aux_sym_7933 S.P

def auxDef_6309 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  auxDef_9887 dep (auxDef_8550 (aux_sym_5 dep) C₀) 1 fun S C => ∀ t, S.AuxStruct27 t C₀ →
    aux_sym_6360 (⊤ : S.m.N.Sub Unit) - aux_sym_6360 (((S.aux_decl_164 t).pow _).matrixDef_198 S.auxDef_140 ⊔ S.m.lift (S.X.AuxStruct4 S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.aux_sym_7933 S.P

def auxDef_9938 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ C ε₀ : ℝ) : Prop :=
  auxDef_9887 dep C ε₀ fun S C => ∀ t, S.AuxStruct27 t C₀ → ∀ Z, S.X.AuxStruct4 S.P ≤ Z → Z ≤ S.X.M S.P →
    |aux_sym_6360 (S.aux_sym_7112 t Z) - (aux_sym_6360 Z - aux_sym_6360 (S.X.AuxStruct4 S.P))| ≤ C * S.P.ε * S.X.aux_sym_7933 S.P

def auxDef_13981 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  auxDef_9938 dep C₀ (auxDef_5326 (aux_sym_5 dep) C₀) 1

def auxDef_4553 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  auxDef_9887 dep (auxDef_324 (aux_sym_5 dep) C₀) 1 fun S C => ∀ t, S.AuxStruct27 t C₀ → ∀ z T θ, (aux_sym_325 dep T).Nonempty →
    AuxStruct315.aux_decl_247 (S.aux_sym_7112 t (S.finsetCardDef_74 z T θ)) (S.aux_decl_364 t (S.submoduleFinsetDef_7 z T θ)) ≤ C * S.P.ε * S.X.aux_sym_7933 S.P

def nnrealDef_153 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  auxDef_9887 dep (auxDef_2496 (aux_sym_5 dep) C₀) 1 fun S C => ∀ t, S.AuxStruct27 t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : aux_sym_9450.aux_sym_384 dep, 1 / 2 ≤ ω β.1.1) →
    AuxStruct315.aux_decl_247 (S.aux_sym_7112 t (S.nnrealDef_58 ω γ)) (S.aux_decl_364 t (S.submoduleNnrealDef_9 ω γ)) ≤ C * S.P.ε * S.X.aux_sym_7933 S.P

def finrankEvalDef {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) : Prop :=
  auxDef_9887 dep C ε₀ fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : aux_sym_7815 α),
    (x.AuxNs366 fun a => S.Pair (Z a) (b a)) → (y.AuxNs366 fun a => S.Pair (Z a) (b a)) →
    |AuxStruct315.rel (x.eval Z) (y.eval Z) - S.X.aux_sym_7933 S.P * (finrankSubmoduleDef_10 (x.eval b) (y.eval b) /
      Module.finrank (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N))| ≤ C * (aux_decl_877 x + aux_decl_877 y) * S.P.ε * S.X.aux_sym_7933 S.P

def auxDef_12646 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ), finrankEvalDef dep (aux_sym_10846 (aux_sym_5 dep)) 1

def measureCardDef_3 : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (n : ℕ) (ε : ℝ), 0 < ε →
  100 * (Fintype.card B + 1) * ε ≤ 1 → 1 ≤ n → (∀ β, j β + 1 ≤ n) →
  0 < logSqrtDef_6 (Fintype.card B) n ε ∧ 0 < auxDef_3513 (Fintype.card B) n ε ∧
  ∀ σ, auxDef_11294 (Fintype.card B) n ε ≤ σ → ∃ P : aux_sym_5591, P.A = logSqrtDef_6 (Fintype.card B) n ε * σ ∧
    P.N = ε / logSqrtDef_6 (Fintype.card B) n ε * σ ∧ P.R = sqrtDef_23 (Fintype.card B) n ε * σ ∧ P.ε = ε ∧
    P.AuxNs149 j (σ ^ 2) ∧ auxDef_3513 (Fintype.card B) n ε ≤ P.r * volume.real (auxDef_11378 B P.N)

def auxDef_5509 : Prop := measureCardDef
def auxDef_9758 : Prop := auxDef_4928
def auxDef_5256 : Prop := measureCardDef → measureDef_8
def auxDef_6394 : Prop := measureCardDef → measureCardDef_2
def auxDef_6464 : Prop := measureCardDef → cardDef_120
def auxDef_5771 : Prop := cardDef_120 → cardDef_19
def auxDef_13453 : Prop := measureDef_8 → cardDef_122
def auxDef_6150 : Prop := measureCardDef_2 → auxDef_6309
def auxDef_498 : Prop := cardDef_122 → auxDef_6309 → auxDef_13981
def auxDef_718 : Prop := auxDef_13981 → cardDef_120 → cardDef_19 → auxDef_4553
def auxDef_2043 : Prop := auxDef_13981 → cardDef_122 → cardDef_19 → nnrealDef_153
def auxDef_6027 : Prop := auxDef_4928 → auxDef_4553 → nnrealDef_153 → auxDef_13981 → cardDef_122 → auxDef_12646

end aux_sym_5167.E.aux_sym_5792
