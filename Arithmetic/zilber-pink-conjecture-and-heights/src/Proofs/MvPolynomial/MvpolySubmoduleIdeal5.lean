import Proofs.MvPolynomial.MvpolyDetLinearMap
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapLe10

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (AuxStruct4 K (auxDef_2553 r n))}

private theorem aux_lem_21502 {θ : ℝ} {A B : AuxStruct4 K (auxDef_2553 r n)} (hA : idealPrimeDef_5 p q θ A) (hB : idealPrimeDef_5 p q θ B) :
    idealPrimeDef_5 p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

private theorem aux_lem_24786 {s t : ℝ} {A B : AuxStruct4 K (auxDef_2553 r n)} (hA : idealPrimeDef_5 p q s A) (hB : idealPrimeDef_5 p q t B) :
    idealPrimeDef_5 p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [aux_lem_3213]
  refine Ideal.sum_mem _ fun x hx => ?_
  have aux_sym_8921 : aux_sym_377 p 1 x.1 + aux_sym_377 p 1 x.2 = aux_sym_377 p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, aux_lem_25787]
  by_cases h₁ : aux_sym_377 p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

theorem aux_lem_18735 : idealPrimeDef_3 := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ aux_sym_7393 p c Q, idealPrimeDef_5 p q δ A := fun A hA I hI =>
    hq (aux_sym_9444.aux_le_lem_5763 (by linarith) Q (aux_sym_9444.aux_mem_lem_2395 hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : idealPrimeDef_5 p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb => aux_lem_24786 (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => aux_lem_21502 hx hy
    convert h using 2
    push_cast
    ring

end aux_sym_5167.aux_sym_9444
