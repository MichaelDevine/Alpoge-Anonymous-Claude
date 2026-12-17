import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.General.AuxLeLemmas198

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace aux_sym_4729.aux_sym_7103.aux_sym_6279
open MvPolynomial AuxNs4961 aux_sym_4729.K
variable {ι 𝓕 : Type} [Fintype ι] [DecidableEq ι] {R N j : ℕ}
theorem aux_sym_7314 {β : Type} [AuxNs165 ℂ β] (B : aux_sym_6058 R) (c : aux_decl_368 ℂ β ≤ R) {S : β → Prop} (h : aux_sym_7604 R fun x : Unit × β => S x.2) {x} (hx : S x) :
    ∃ x, S x ∧ auxDef_6426 ℂ (A 1 (A 2 R)) x :=
  have c0 : ∀ x, aux_decl_368 ℂ Unit ≤ x := fun x => Fintype.card_empty.trans_le x.zero_le
  (AuxNs366.aux_lem_6471 _ _ _ B (c0 _) c _ h () () x hx).1.imp fun _ k => ⟨k.1, AuxNs366.aux_sym_8548.1 _ _ _ (aux_sym_7269 B) (c0 _) (aux_sym_151 c) _ _ nofun k.2⟩
def aux_sym_9860 (Z : (ι → ℂ) → Prop) (p₀ : ι → ℂ) (φ : 𝓕 → ι → MvPolynomial ι ℂ) (b : Fin (N + 1) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (N + 1) → MvPolynomial ι ℂ) : Prop := eval p₀ P = 1 ∧ ∀ p, Z p → (∀ f r, ∑ t, eval p (φ f t) * eval p (Q t r) = 0) ∧
  ∀ s r, eval p (Q (b s) r) = if s = r then eval p P else 0
theorem aux_sym_4960 {Z : (ι → ℂ) → Prop} {p₀ : ι → ℂ} {φ : 𝓕 → ι → MvPolynomial ι ℂ} {b : Fin (N + 1) → ι} {P : MvPolynomial ι ℂ}
    {Q : ι → Fin (N + 1) → MvPolynomial ι ℂ} (B : aux_sym_6058 R) (n : Fintype.card ι ≤ R) (n' : N ≤ R) (l : j ≤ R) (h : aux_sym_7604 R Z) (a : ∀ t, aux_sym_1701 R (p₀ t))
    (u : ∀ f t, AuxNs30 R (φ f t)) (d : P.totalDegree ≤ j ∧ ∀ t r, totalDegree (Q t r) ≤ j) (s : aux_sym_9860 Z p₀ φ b P Q) :
    ∃ P Q, (AuxNs30 (A 4 R) P ∧ ∀ t r, AuxNs30 (A 4 R) (Q t r)) ∧ aux_sym_9860 Z p₀ φ b P Q := by
  have : aux_sym_2733 (aux_sym_4813 B) (Fintype.card ι) 0 := ⟨n⟩
  have : aux_sym_2733 (aux_sym_4813 B) N 0 := ⟨n'⟩
  have : aux_sym_2733 (aux_sym_4813 B) j 0 := ⟨l⟩
  obtain ⟨x, x1, aux_sym_9368⟩ := aux_sym_7314 (β := Option (ι × Fin (N + 1)) → aux_sym_5412 ι j → ℂ) (aux_sym_7269 B) (aux_le_lem_3231 B _)
    (S := fun x => aux_sym_9860 Z p₀ φ b (aux_sym_9551 (x none)) fun t r => aux_sym_9551 (x (some (t, r)))) (by
      have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 B) h).comp
      have : aux_sym_8737 ℂ (aux_sym_4813 B) p₀ 0 := ⟨fun t => a t.1⟩
      have := fun f t => aux_sym_360.aux_sym_1783 (s := aux_sym_4813 B) (u f t)
      unfold aux_sym_9860
      exact aux_lem_3209 B) (x := fun o m => (o.elim P fun q => Q q.1 q.2).coeff (aux_sym_1403 m)) (by
        simpa only [Option.elim, coeff_eq_of_mvpoly_lem_9 d.1, fun t r => coeff_eq_of_mvpoly_lem_9 (d.2 t r)] using s)
  rw [aux_eq_lem_6854, aux_eq_lem_6854] at aux_sym_9368
  have aux_sym_6886 : ∀ o, AuxNs30 (A 4 R) (aux_sym_9551 (x o)) := fun o => of_card_lem_56 (fun m => aux_sym_9368 (o, m, ())) (aux_sym_255 B (aux_sym_151 n) (aux_sym_151 l))
  exact ⟨_, _, ⟨aux_sym_6886 none, fun _ _ => aux_sym_6886 _⟩, x1⟩
end aux_sym_4729.aux_sym_7103.aux_sym_6279
