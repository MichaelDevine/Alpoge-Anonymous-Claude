module
public import Proofs.AbelianHeights.MatrixLinearNs1572AbelianHeights716

@[expose] public section

namespace Corollaries.MatrixLinearNs1572

open Module Polynomial

private noncomputable def degDef_6 {K : Type} [Field K] {M : ℕ} (n : ℕ)
    (matrix_linear_nonempty_lem_12 : Fin M → K × K) :
    (degreeLT K (n + 1) × degreeLT K (n + 1)) →ₗ[K] Fin M → K :=
  LinearMap.pi fun i ↦
    (matrix_linear_nonempty_lem_12 i).1 • (leval (matrix_linear_nonempty_lem_12 i).2 ∘ₗ (degreeLT K (n + 1)).subtype ∘ₗ LinearMap.fst K _ _) +
      leval (matrix_linear_nonempty_lem_12 i).2 ∘ₗ (degreeLT K (n + 1)).subtype ∘ₗ LinearMap.snd K _ _

private lemma matrix_linear_eq_of_deg_lem_6 {K : Type} [Field K] {M : ℕ} (n : ℕ) (matrix_linear_nonempty_lem_12 : Fin M → K × K)
    (AB : degreeLT K (n + 1) × degreeLT K (n + 1)) (i : Fin M) :
    degDef_6 n matrix_linear_nonempty_lem_12 AB i = abelianHeightsDef_716 AB.1 AB.2 (matrix_linear_nonempty_lem_12 i).1 (matrix_linear_nonempty_lem_12 i).2 := by
  simp [degDef_6, abelianHeightsDef_716, leval]

private lemma nat_deg_le_of_deg_lem_2 {K : Type} [Field K] {n : ℕ} {A : K[X]}
    (hA : A ∈ degreeLT K (n + 1)) : A.natDegree ≤ n := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE] at hA
  exact natDegree_le_of_degree_le hA

theorem finrank_deg_lt_lem : NatDegStruct4 := by
  intro K _ M n matrix_linear_nonempty_lem_12 hM
  have hdim : finrank K (Fin M → K) <
      finrank K (degreeLT K (n + 1) × degreeLT K (n + 1)) := by
    rw [finrank_fin_fun, finrank_eq_card_basis (degreeLT.basisProd K (n + 1) (n + 1)),
      Fintype.card_fin]
    lia
  obtain ⟨⟨A, B⟩, det_exists_lem_30, coeff_ne_zero_of_val_lem⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((degDef_6 n matrix_linear_nonempty_lem_12).ker_ne_bot_of_finrank_lt hdim)
  refine ⟨A, B, ?_, nat_deg_le_of_deg_lem_2 A.2,
    nat_deg_le_of_deg_lem_2 B.2, fun i ↦ ?_⟩
  · by_contra! h
    exact coeff_ne_zero_of_val_lem (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  · rw [← matrix_linear_eq_of_deg_lem_6 n matrix_linear_nonempty_lem_12 (A, B) i, LinearMap.mem_ker.1 det_exists_lem_30, Pi.zero_apply]

end Corollaries.MatrixLinearNs1572
