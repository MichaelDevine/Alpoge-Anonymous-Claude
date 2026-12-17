import Proofs.Topology.ZmodPrimeFilter12

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_4249.aux_sym_1256.AuxNs284 (aux_sym_118)

namespace AuxNs6237

section Field
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem aux_eq_lem_5627 {k : ℕ} {c : Fin (k + 2) → ℤ} (hc : Function.Injective fun i => (c i : K))
    (z : Fin (k + 2) → M.F) (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → z v = 0) (s : ℤ) :
    aux_sym_5944 p c z s = z 0 ⊞₂ z 1 := by
  classical
  have aux_sym_5829 : ∀ i, (if h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) then z h.choose else 0) =
      z i := fun i => by
    have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
    simp only [dite_eq_left h]
    rw [hc (OnePoint.coe_injective h.choose_spec)]
  have ne : ((c 0 : K) : OnePoint K) ≠ ((c 1 : K) : OnePoint K) := fun e => by
    have := hc (OnePoint.coe_injective e)
    simp at this
  unfold aux_sym_5944
  rw [eq_of_finset_lem_73 (N := {((c 0 : K) : OnePoint K), ((c 1 : K) : OnePoint K)}) p]
  · refine Eq.trans ?_ (congrArg₂ (· ⊞₂ ·) (aux_sym_5829 0) (aux_sym_5829 1))
    convert aux_eq_lem_6162 p _ _ ne
  · intro v aux_sym_6589
    rcases Finset.mem_insert.1 aux_sym_6589 with rfl | aux_sym_6589
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.1 aux_sym_6589]
      exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
  · intro v aux_sym_6589 hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 aux_sym_6589
    rw [aux_sym_5829]
    refine hz i ?_
    by_contra hi
    have : i = 0 ∨ i = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases this with rfl | rfl <;> simp at hn
end Field

end AuxNs6237

open AuxNs6237 in
theorem aux_lem_5909 : AuxNs6237 := by
  intro p _ _ V k z r σ hk hz
  have hc := AuxNs284.aux_injective_lem_112 (AlgebraicClosure (ZMod p)) p hk
  let z' : Fin (k + 2) → V.M.F := fun v => if 2 ≤ (v : ℕ) then 0 else z v
  have two : aux_sym_5944 p (aux_sym_118 _) z' σ = z 0 ⊞₂ z 1 := by
    rw [aux_eq_lem_5627 p hc z' (fun v aux_sym_6589 => ite_eq_left_iff.2 fun h => absurd aux_sym_6589 h) σ]
    simp [z']
  rw [← two]
  refine (dist_sum_le_lem_22 p hc z z' σ).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have aux_sym_3399 : ∀ i : Fin k, dist (z i.succ.succ) (z' i.succ.succ) ≤ r := fun i => by
    simp only [z', Fin.val_succ, le_add_iff_nonneg_left, zero_le, ite_true]
    exact hz _ (by simp)
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => aux_sym_3399 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  simp only [z', Fin.val_zero, Fin.val_succ]
  simp only [show ¬ 2 ≤ 0 from by omega, show ¬ 2 ≤ 0 + 1 from by omega, ite_false, dist_self, zero_add]
  exact sum

end aux_sym_5167.E.AuxNs6720
