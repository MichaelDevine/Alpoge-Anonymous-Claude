import Proofs.NumberField.NumberFieldMvpolyPrime6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs4269
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def wittMvpolyPrimeDef_19 (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : aux_sym_3628 p ι (AuxStruct4 K fun _ : Fin d => n) :=
  aux_sym_3628.aux_decl_111 (fun l => n - dep l) fun l => eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : Fin d => n) K) (Ξ l)

def wittMvpolyPrimeDef_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : AuxStruct4 K dep), (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (wittMvpolyPrimeDef_19 p n K dep Ξ) R) =
      ev K dep (aux_sym_3628.aux_decl_111 (fun l => n - dep l) fun l => eval z (Ξ l)) R

def wittMvpolyPrimeDef_54 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : AuxStruct4 K dep), (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ submoduleDef_45 p dep K 1 N →
    ev K dep (wittMvpolyPrimeDef_19 p n K dep Ξ) R ∈ submoduleDef_45 p (fun _ : Fin d => n) K 1 (e₀ * N)

def wittMvpolyPrimeDef_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ) (R : AuxStruct4 K dep),
    (∀ l, dep l ≤ n) → R ∈ submoduleComapDef dep K (aux_sym_3628.aux_decl_111 (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (wittMvpolyPrimeDef_19 p n K dep Ξ) R ∈ submoduleComapDef (fun _ : Fin d => n) K y 1 θ

end aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs4269
