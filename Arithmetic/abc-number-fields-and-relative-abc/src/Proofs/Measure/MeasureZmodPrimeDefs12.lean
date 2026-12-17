import Proofs.Topology.ZmodPrimeTendsto3
import Proofs.Measure.MeasureZmodEventuallyDefs4
import Proofs.Measure.MeasureZmodPrime10

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.G
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_4249.AuxNs4096 (aux_sym_7815 aux_sym_2678 AuxStruct286 finrankSubmoduleDef_10)
open aux_sym_4249.AuxNs4096.AuxNs5507 (AuxStruct249 AuxNs2746 aux_sym_5591 AuxNs462 aux_decl_146 aux_sym_10603 aux_sym_325 aux_sym_4076 finrank_eval_le_lem aux_lem_31541 eventually_filter_nonempty_lem_2 nonempty_of_prime_lem aux_decl_877 aux_eq_lem_15621
  aux_le_lem_5951)

structure ZmodPrimeNnrealStruct : Prop where
  aux_sym_2783 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {κ : ℝ} {E : AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)}
    (d : AuxStruct249 ζ κ (aux_sym_10603 dep) E) {σ : ℝ} {s : AuxStruct286} {P : aux_sym_5591}, Nonempty (aux_sym_788 dep) → P.A = s.A * σ →
      (AuxStruct286.M dep s (V := ι → ZMod (p ^ n))).eval (aux_sym_7011 ζ E σ) = d.aux_sym_3431.M P
  aux_sym_2056 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {κ : ℝ} {E : AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)}
    (d : AuxStruct249 ζ κ (aux_sym_10603 dep) E) {σ : ℝ} {s : AuxStruct286} {P : aux_sym_5591}, Nonempty (aux_sym_788 dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
      (AuxStruct286.AuxStruct4 dep s (V := ι → ZMod (p ^ n))).eval (aux_sym_7011 ζ E σ) = d.aux_sym_3431.AuxStruct4 P
  aux_sym_7982 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {κ : ℝ} {E : AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)}
    (d : AuxStruct249 ζ κ (aux_sym_10603 dep) E) {σ : ℝ} {s : AuxStruct286} {P : aux_sym_5591}, Nonempty (aux_sym_788 dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ),
      (AuxStruct286.S dep s (.t z T θ)).eval (aux_sym_7011 ζ E σ) =
        d.aux_sym_3431.M P ⊓ d.aux_sym_3431.Y (fun β => ((z β.1.1).val : ℤ)) (aux_sym_4076 (aux_sym_325 dep T)) 0
          ((aux_sym_325 dep T).card * P.A - θ * P.N) ⊔ d.aux_sym_3431.AuxStruct4 P
  aux_sym_2845 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {κ : ℝ} {E : AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)}
    (d : AuxStruct249 ζ κ (aux_sym_10603 dep) E) {σ : ℝ} {s : AuxStruct286} {P : aux_sym_5591}, Nonempty (aux_sym_788 dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (ω : ι → ℝ≥0) (γ : ℝ),
      (AuxStruct286.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (aux_sym_7011 ζ E σ) =
        d.aux_sym_3431.M P ⊓ d.aux_sym_3431.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.aux_sym_3431.AuxStruct4 P
  aux_sym_968 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ},
    (∀ l, dep l ≤ n) → ∀ (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ),
      AuxNs4096.aux_sym_9450.submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) (AuxNs4096.aux_sym_9450.wittDef_21 p (aux_sym_1256.aux_sym_7932 p) y) w θ =
        AuxNs4096.aux_sym_9450.submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p)
          (AuxNs4096.aux_sym_9450.wittDef_21 p (aux_sym_1256.aux_sym_7932 p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {κ : ℝ}
  {E : AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)} (d : AuxStruct249 ζ κ (aux_sym_10603 dep) E) {P : aux_sym_5591}

variable (ok : P.AuxNs149 (aux_sym_10603 dep) κ) (h_step_26491 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : AuxNs462 d.aux_sym_3431 P D}
  (h : aux_decl_146 p (dep := dep) m.a.T D P.N)
abbrev auxDef_7393 : AuxNs2746 dep := ⟨p, W.M, κ, d.aux_sym_3431, P, ok, D, m, h_step_26491, h⟩

end Prime

end aux_sym_5167.G
