module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly89

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [aux_sym_6047 k L]

theorem eq_of_alg_hom_lem_287 {x y : L} (P : aux_sym_360 k L) {a b : k}
    (hx : P.aux_sym_61 (x - algebraMap k L a) = 1) (hy : P.1 (y - algebraMap k L b) < 1)
    (hsep : ∀ Q : aux_sym_360 k L, Q.1 (x - algebraMap k L a) < 1 → Q.1 (y - algebraMap k L b) < 1 → Q = P) :
    adjoin k {x, y} = ⊤ := by
  set M := adjoin k {x, y}
  have h_step_42628 : x ∈ M := subset_adjoin k _ (Set.mem_insert x {y})
  have h_step_9341 : y ∈ M := subset_adjoin k _ (Set.mem_insert_of_mem x rfl)
  have hM : M ≠ ⊥ := fun h => by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h ▸ h_step_42628)
    rw [← hc, ← map_sub, P.alg_hom_eq_zero_lem_20] at hx
    exact zero_ne_one hx
  have := aux_sym_6047.aux_sym_60 M hM
  let m := aux_sym_328.aux_sym_378 (k := k) M.val
  have hφ : ∀ f : M, m.φ f = f := fun _ => rfl
  have h_step_23817 : ∀ Q, m.aux_sym_81 Q = m.aux_sym_81 P → Q = P := fun Q hQ => by
    have key : ∀ (z : L) (hz : z ∈ M) (c : k), P.1 (z - algebraMap k L c) < 1 →
        Q.1 (z - algebraMap k L c) < 1 := fun z hz c h => by
      have e : z - algebraMap k L c = m.φ (⟨z, hz⟩ - algebraMap k M c) := rfl
      rw [e, aux_iff_lem_1133, hQ, ← aux_iff_lem_1133, ← e] at *
      exact h
    refine hsep Q (key x h_step_42628 a ?_) (key y h_step_9341 b hy)
    rw [← P.aux_lem_281 (fun h => by simp [h, aux_sym_360.aux_sym_61] at hx), hx]
    exact one_pos
  have hx' : x - algebraMap k L a = m.φ (⟨x, h_step_42628⟩ - algebraMap k M a) := rfl
  have he : m.e P = 1 := by
    have := m.aux_eq_lem_12350 P (⟨x, h_step_42628⟩ - algebraMap k M a)
    rw [← hx', hx] at this
    exact Int.eq_one_of_mul_eq_one_right (m.aux_sym_1729 P).le this.symm
  have hs : (m.aux_lem_16053 (m.aux_sym_81 P)).toFinset = {P} :=
    Finset.ext fun Q => by simpa using ⟨h_step_23817 Q, fun h => h ▸ rfl⟩
  have aux_sym_8921 := sum_eq_lem_631 m (m.aux_sym_81 P)
  rw [hs, Finset.sum_singleton, he] at aux_sym_8921
  have hsurj := (m.aux_iff_lem_962).1 (by exact_mod_cast aux_sym_8921.symm)
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨w, rfl⟩ := hsurj z
  exact w.2

end aux_sym_5167.aux_sym_3096
