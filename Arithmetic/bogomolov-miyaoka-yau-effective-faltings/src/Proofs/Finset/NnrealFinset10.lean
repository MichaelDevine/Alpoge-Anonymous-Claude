import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_7575 : auxDef_7916 := by
  intro hS hA hB hK L _ S G e ζ lam D β hβ
  obtain ⟨-, -, -, h_step_54295, h_step_20114, -, -⟩ := hS L S
  obtain ⟨-, -, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, -⟩ := hK L S G e ζ lam D
  have hn := (mem_filter.1 hβ).1
  obtain ⟨aux_sym_6589, hfe⟩ := (h_step_20114 D.aux_sym_1380 β hn).2 hβ
  obtain ⟨aux_sym_875, aux_sym_8036, hff, hγ⟩ := h_step_54295 β hn aux_sym_6589
  have hw := (hγ _ (S.aux_sym_1375.2 aux_sym_875)).2 (.inr rfl)
  have hd : S.d (S.aux_sym_2786 β).1 = 0 := (D.aux_sym_1380.2 _ (S.aux_sym_1375.2 hn)).2 (by
    rw [S.aux_sym_5386]; exact (mem_filter.1 hβ).2)
  have hPQ : S.aux_sym_2786 β ≠ S.aux_sym_2786 (S.aux_sym_3399 β) := fun h => aux_sym_8036 (S.aux_sym_9172 h).symm
  have e1 := D.edge β hn
  have e2 := D.edge _ aux_sym_875
  have aux_sym_9003 := fun k => aux_sym_5336 k β
  have aux_sym_6212 := fun k => aux_sym_5336 k (S.aux_sym_3399 β)
  have aux_sym_2337 := fun k => (aux_sym_5336 k (S.aux_sym_2786 β)).1
  have kf : ∀ (k : ℕ), ∀ β ∈ S.aux_sym_1207, (G.π ^ k) β ∈ S.aux_sym_1207 ∧ S.aux_sym_3399 ((G.π ^ k) β) = (G.π ^ k) (S.aux_sym_3399 β) := by
    intro k
    induction k with
    | zero => exact fun β h => ⟨h, rfl⟩
    | succ k ih =>
      intro β h
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← (ih β h).2]
      exact ⟨(aux_sym_5555 _).2.2 (ih β h).1, aux_sym_3657 _ (ih β h).1⟩
  rcases hP : S.aux_sym_2786 β with ⟨w, P⟩
  rcases hQ : S.aux_sym_2786 (S.aux_sym_3399 β) with ⟨w', Q⟩
  rw [hP] at e1 hd
  rw [hQ] at e2
  rw [hP, hQ] at hw hPQ
  obtain rfl : w' = w := hw
  have hg := (D.aux_sym_1380.1 w').2 hd
  have hB' := (hB L (S.K w') (S.X w') P Q hg fun h => hPQ (h ▸ rfl)).1
  have inj : ∀ {A B : aux_sym_9762 L (S.K w')}, (⟨w', A⟩ : S.aux_sym_10325) = ⟨w', B⟩ → A = B := fun h => by simpa using h
  refine ⟨fun k φ φ' h h1 h2 => ?_, fun φ h h1 => ?_⟩
  · have h' : (G.π ^ k) (S.aux_sym_3399 β) = S.aux_sym_3399 β := by rw [← (kf k β hβ).2, h]
    have p1 := (aux_sym_9003 k).2
    have p2 := (aux_sym_6212 k).2
    have aux_sym_838 := aux_sym_2337 k
    rw [h] at p1
    rw [h'] at p2
    rw [p1, hP] at aux_sym_838
    obtain ⟨ψ, hψ⟩ := aux_sym_9236 k w' aux_sym_838.symm
    rw [hP, hψ.2.2] at p1
    rw [hQ, hψ.2.2] at p2
    have aux_sym_8407 := (hB' ψ).1 (inj p1) (inj p2)
    have a1 := e1 k φ ψ h h1 hψ
    have a2 := e2 k φ' ψ h' h2 hψ
    rw [mul_add, pow_add, ← a1, ← a2]
    linear_combination (-(aux_sym_7321 φ β.2 * aux_sym_7321 φ' (S.aux_sym_3399 β).2)) * aux_sym_8407
  · have h' : G.π (S.aux_sym_3399 β) = β := by rw [← aux_sym_3657 β hβ, h, hff]
    have p1 := (aux_sym_9003 1).2
    have p2 := (aux_sym_6212 1).2
    have aux_sym_838 := aux_sym_2337 1
    rw [show (G.π ^ 1) β = S.aux_sym_3399 β from h] at p1
    rw [show (G.π ^ 1) (S.aux_sym_3399 β) = β from h'] at p2
    rw [p1, hP, hQ] at aux_sym_838
    obtain ⟨ψ, hψ⟩ := aux_sym_9236 1 w' aux_sym_838.symm
    rw [hP, hQ, hψ.2.2] at p1 p2
    have h2 := (aux_sym_4183 1 w' ψ hψ).2.1 2
    rw [(hB' ψ).2 (inj p1) (inj p2)] at    h2
    have a1 := e1 2 φ 1 (by rw [pow_two,   Equiv.Perm.mul_apply, h, h']) h1 h2
    rw [((hA L _ (S.X w')).1 P).2, mul_one] at a1
    rw [a1, ← h, (D.len β hn).2, two_mul]

end aux_sym_5167.AuxNs6291.AuxNs3879
