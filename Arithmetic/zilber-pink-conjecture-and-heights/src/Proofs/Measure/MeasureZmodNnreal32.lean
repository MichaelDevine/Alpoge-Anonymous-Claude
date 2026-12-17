module
public import Proofs.Measure.MeasurableMeasureNnreal7
public import Proofs.Measure.MeasureZmodNnreal37
public import Proofs.Measure.MeasureDistLog11
public import Proofs.Measure.MeasureZmodPrimeLe86
public import Proofs.Measure.MeasureZmodDistLe83
public import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

section Reindex
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem AuxNs1686.AuxNs346.aux_sym_89 {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : AuxNs2219 ω S n a) {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q' : σ' → ℕ} [∀ β, NeZero (q' β)]
    (eqv : σ ≃ σ') {B e : ℝ} (h : w.AuxNs346 ω S n a (fun α => q' (eqv α)) B e) :
    w.AuxNs346 ω S n (fun P => a P ∘ eqv.symm) q' B e := by
  intro X hX
  have hX' : AuxNs2909 fun o α => X (eqv α) o := by
    have := aux_sym_1069.aux_lem_17925 hX (Equiv.piCongrLeft (fun β => ZMod (q' β)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').aux_sym_89 hst eqv
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → aux_sym_1850 (X β₁) = aux_sym_1850 (X β₂) := by
    rintro _ _ rfl
    rfl
  have h2 : ((fun α => aux_sym_1850 (X (eqv α))) ∘ eqv.symm) = fun β => aux_sym_1850 (X β) := by
    funext β
    exact key _ _ (eqv.apply_symm_apply β)
  rw [h2] at h1
  exact h1

theorem aux_lem_3515 {ω : AuxNs26} {S : ℝ} {n Q : ℕ} (h : AuxNs2627 ω S n fun _ : Unit => Q) (ι : Type) :
    AuxNs2627 ω S n fun _ : ι => Q := fun _ => h ()

theorem aux_lem_4221 {ω : AuxNs26} {S : ℝ} {n q₀ q₁ Q : ℕ} (h₀ : AuxNs2627 ω S n fun _ : Unit => q₀)
    (h₁ : AuxNs2627 ω S n fun _ : Unit => q₁) (hq₀ : 0 < q₀) (hlo : q₀ ≤ Q) (hhi : Q ≤ q₁) :
    AuxNs2627 ω S n fun _ : Unit => Q := by
  intro _
  refine ⟨(Real.log_le_log (by exact_mod_cast hq₀.trans_le hlo) (by exact_mod_cast hhi)).trans (h₁ ()).1,
    fun P hP => ((h₀ ()).2 P hP).trans (by exact_mod_cast hlo)⟩

omit [Fintype σ] [DecidableEq σ] in
theorem aux_lem_20656 {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ' : Type} {q : σ → ℕ} {q' : σ' → ℕ} (h : AuxNs2627 ω S n q)
    (h' : AuxNs2627 ω S n q') : AuxNs2627 ω S n (Sum.elim q q') := by
  rintro (x | x)
  exacts [h x, h' x]

end Reindex

def auxDef_5066 (r : ℕ) : Fin (2 ^ r) ⊕ Fin (2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
  Equiv.ofBijective
    (Sum.elim (fun β => ⟨2 * β, by have := β.2; rw [pow_succ]; omega⟩)
      (fun β => ⟨2 * β + 1, by have := β.2; rw [pow_succ]; omega⟩))
    (by
      constructor
      · rintro (x | x) (y | y) hxy <;> simp [Fin.ext_iff] at hxy
        · exact congrArg Sum.inl (Fin.ext hxy)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext hxy)
      · intro k
        have hk : (k : ℕ) < 2 ^ r * 2 := lt_of_lt_of_eq k.2 (pow_succ 2 r)
        rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
        · exact ⟨Sum.inl ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩
        · exact ⟨Sum.inr ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩)

theorem aux_eq_lem_7722 (r : ℕ) (β : Fin (2 ^ r)) : ((auxDef_5066 r (Sum.inl β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β :=
  rfl

theorem aux_eq_lem_7890 (r : ℕ) (β : Fin (2 ^ r)) :
    ((auxDef_5066 r (Sum.inr β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β + 1 :=
  rfl

end aux_sym_9833
