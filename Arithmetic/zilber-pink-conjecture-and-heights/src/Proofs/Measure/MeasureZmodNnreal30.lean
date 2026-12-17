module
public import Proofs.Measure.MeasureZmodDist67
public import Proofs.Measure.MeasureZmodPrimeLe86
public import Proofs.Measure.MeasureZmodDistLe83
public import Proofs.Measure.MeasureZmodNnreal37
public import Proofs.Measure.MeasureDistLog11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxNs2014

def aux_sym_8131 (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : ℝ≥0 := min t (x - j * t)

theorem aux_lem_4221 {σ τ τ' : Type} {ω : AuxNs26} {S : ℝ} {n q Q Q₁ : ℕ} (x : τ) (y : τ')
    (h₁ : AuxNs2627 ω S n fun _ : τ => q) (h₂ : AuxNs2627 ω S n fun _ : τ' => Q₁) (hq : q ≤ Q) (hQ : Q ≤ Q₁) (h_step_17208 : 0 < Q) :
    AuxNs2627 ω S n fun _ : σ => Q := by
  intro _
  refine ⟨le_trans (Real.log_le_log (by exact_mod_cast h_step_17208) (by exact_mod_cast hQ)) (h₂ y).1, fun P hP => ?_⟩
  exact le_trans ((h₁ x).2 P hP) (by exact_mod_cast hq)

theorem of_nnreal_lem_234 {σ : Type} [Fintype σ] [DecidableEq σ] {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.AuxNs346 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.AuxNs346 ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem of_nnreal_lem_442 {σ : Type} [Fintype σ] [DecidableEq σ] {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → ℤ} {B e : ℝ} (h : w.AuxNs3528 ω S n a V B e)
    (hab : ∀ P ∈ ω.S, a P = b P) : w.AuxNs3528 ω S n b V B e := by
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem of_nnreal_lem_448 {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : AuxNs1686}
    {ω : AuxNs26} {S : ℝ} {n : ℕ} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : AuxNs2219 ω S n a) (aux_sym_9233 : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.AuxNs346 ω S n a p B e) : w.AuxNs346 ω S n a' q B e := by
  obtain rfl : p = fun α => q (eq α) := funext hp
  intro X hX
  have hX' : AuxNs2909 fun o (α : σ) => X (eq α) o := by
    have := aux_sym_1069.aux_lem_17925 hX (Equiv.piCongrLeft (fun β => ZMod (q β)) eq).symm
    convert this using 1
    funext o
    funext α
    simp [Equiv.piCongrLeft_symm_apply]
  have h1 := (h (fun α => X (eq α)) hX').aux_sym_89 hst eq
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → aux_sym_1850 (X β₁) = aux_sym_1850 (X β₂) := by rintro _ _ rfl; rfl
  have e1 : ((fun α => aux_sym_1850 (X (eq α))) ∘ eq.symm) = fun β => aux_sym_1850 (X β) := by
    funext β
    exact key _ _ (eq.apply_symm_apply β)
  rw [e1] at h1
  refine of_nnreal_lem_442 h1 fun P hP => ?_
  funext β
  simp [aux_sym_9233 P hP]

end AuxNs2014

end aux_sym_9833
