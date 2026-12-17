import Mathlib
import Proofs.Matrix.MatrixFinrankComplex5

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs4685
open aux_sym_6671 aux_sym_6671.aux_sym_4804 Matrix

theorem aux_lem_14913 {K : Type} [CommRing K] {R R' : ℕ} {x : K} (h : aux_sym_1701 R x) (l : R ≤ R') : aux_sym_1701 R' x := by
  obtain ⟨P, p0, p1, p2, aux_sym_838⟩ := h
  exact ⟨P, p0, p1.trans l, fun i => (p2 i).trans (by exact_mod_cast l), aux_sym_838⟩

theorem aux_le_lem_5843 (R : ℕ) : 2 * R + 3 ≤ A 1 R := by
  show 2 * R + 3 ≤ ack 6 R
  rw [← ack_two]
  exact ack_le_ack (by norm_num) le_rfl

theorem aux_lem_2845 : auxDef_566 := by
  intro D D' R ⟨b, ⟨n1, c1⟩, a1⟩ ⟨_, ⟨aux_sym_6544, c2⟩, a2⟩
  have l := aux_le_lem_5843 R
  unfold aux_sym_6058 at b
  have hR : ((R : ℤ)) ≤ ((A 1 R : ℕ) : ℤ) := by exact_mod_cast (by omega : R ≤ A 1 R)
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · show 65536 ≤ A 1 R
    omega
  · show D.n + D'.n ≤ A 1 R
    omega
  · intro i j k
    show |(aux_sym_1102 D.L D'.L).c i j k| ≤ ((A 1 R : ℕ) : ℤ)
    obtain ⟨i, rfl⟩ := (aux_sym_2758 D.n D'.n).surjective i
    obtain ⟨j, rfl⟩ := (aux_sym_2758 D.n D'.n).surjective j
    obtain ⟨k, rfl⟩ := (aux_sym_2758 D.n D'.n).surjective k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp only [aux_sym_1102, aux_eq_lem_15578, Sum.elim_inl, Sum.elim_inr, aux_sym_10721, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, abs_zero] <;>
      first | exact (c1 _ _ _).trans hR | exact (c2 _ _ _).trans hR | positivity
  · rintro ⟨p, u⟩
    obtain ⟨i, rfl⟩ := (aux_sym_2758 D.n D'.n).surjective (p : Fin (D.n + D'.n))
    rcases i with i | i
    · have e : AuxNs165.e (K := ℝ) (aux_sym_2382 D D').y₀ (aux_sym_2758 D.n D'.n (.inl i), u) = AuxNs165.e (K := ℝ) D.y₀ (i, u) := by
        show aux_sym_5035 D.y₀ D'.y₀ (aux_sym_2758 D.n D'.n (.inl i)) = D.y₀ i
        rw [aux_eq_lem_15578]; rfl
      rw [e]
      exact aux_lem_14913 (a1 (i, u)) (by omega)
    · have e : AuxNs165.e (K := ℝ) (aux_sym_2382 D D').y₀ (aux_sym_2758 D.n D'.n (.inr i), u) = AuxNs165.e (K := ℝ) D'.y₀ (i, u) := by
        show aux_sym_5035 D.y₀ D'.y₀ (aux_sym_2758 D.n D'.n (.inr i)) = D'.y₀ i
        rw [aux_eq_lem_15578]; rfl
      rw [e]
      exact aux_lem_14913 (a2 (i, u)) (by omega)

end aux_sym_4729.AuxNs4685
