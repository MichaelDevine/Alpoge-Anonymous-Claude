module
public import Proofs.ArtinGalois.CurveReductionAlgebraArtinGaloisNs2758

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [CoreArithmeticNs2252 k L]

theorem artin_galois_eq_lem_10206 {x y : L} (P : CoreArithmeticNs226 k L) {a b : k}
    (hx : P.nat_deg_exists_lem (x - algebraMap k L a) = 1) (hy : P.1 (y - algebraMap k L b) < 1)
    (hsep : ∀ Q : CoreArithmeticNs226 k L, Q.1 (x - algebraMap k L a) < 1 → Q.1 (y - algebraMap k L b) < 1 → Q = P) :
    adjoin k {x, y} = ⊤ := by
  set M := adjoin k {x, y}
  have h_step_hyp_48178 : x ∈ M := subset_adjoin k _ (Set.mem_insert x {y})
  have h_step_hyp_10622 : y ∈ M := subset_adjoin k _ (Set.mem_insert_of_mem x rfl)
  have hM : M ≠ ⊥ := fun h => by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h ▸ h_step_hyp_48178)
    rw [← hc, ← map_sub, P.artin_galois_ne_zero_lem_566] at hx
    exact zero_ne_one hx
  have := CoreArithmeticNs2252.core_arithmetic_prop_lem_12 M hM
  let m := ArtinGaloisNs82.matrix_linear_prop_of_mvpoly_poly_lem_16 (k := k) M.val
  have hφ : ∀ f : M, m.φ f = f := fun _ => rfl
  have h_step_hyp_26934 : ∀ Q, m.tensor_liouville_le_lem_2 Q = m.tensor_liouville_le_lem_2 P → Q = P := fun Q hQ => by
    have key : ∀ (z : L) (hz : z ∈ M) (c : k), P.1 (z - algebraMap k L c) < 1 →
        Q.1 (z - algebraMap k L c) < 1 := fun z hz c h => by
      have e : z - algebraMap k L c = m.φ (⟨z, hz⟩ - algebraMap k M c) := rfl
      rw [e, abs_iff_lem_118, hQ, ← abs_iff_lem_118, ← e] at *
      exact h
    refine hsep Q (key x h_step_hyp_48178 a ?_) (key y h_step_hyp_10622 b hy)
    rw [← P.val_lt_lem_2 (fun h => by simp [h, CoreArithmeticNs226.nat_deg_exists_lem] at hx), hx]
    exact one_pos
  have hx' : x - algebraMap k L a = m.φ (⟨x, h_step_hyp_48178⟩ - algebraMap k M a) := rfl
  have he : m.e P = 1 := by
    have := m.artin_galois_iff_lem_626 P (⟨x, h_step_hyp_48178⟩ - algebraMap k M a)
    rw [← hx', hx] at this
    exact Int.eq_one_of_mul_eq_one_right (m.polynomial_rings_lt_lem_40 P).le this.symm
  have hs : (m.abs_eq_lem_744 (m.tensor_liouville_le_lem_2 P)).toFinset = {P} :=
    Finset.ext fun Q => by simpa using ⟨h_step_hyp_26934 Q, fun h => h ▸ rfl⟩
  have IsPolyCoeffNatDegLePred6 := sum_mem_lem_1454 m (m.tensor_liouville_le_lem_2 P)
  rw [hs, Finset.sum_singleton, he] at IsPolyCoeffNatDegLePred6
  have hsurj := (m.finrank_surj_iff_lem).1 (by exact_mod_cast IsPolyCoeffNatDegLePred6.symm)
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨w, rfl⟩ := hsurj z
  exact w.2

end Arithmetic2.CurveReduction
