module
public import Proofs.NumberField.NumberFieldPolyFinrank20

@[expose] public section

namespace AuxNs3019.AuxNs3904

open Module Polynomial

private noncomputable def linearMapDef_115 {K : Type} [Field K] {M : ℕ} (n : ℕ)
    (aux_sym_8060 : Fin M → K × K) :
    (degreeLT K (n + 1) × degreeLT K (n + 1)) →ₗ[K] Fin M → K :=
  LinearMap.pi fun i ↦
    (aux_sym_8060 i).1 • (leval (aux_sym_8060 i).2 ∘ₗ (degreeLT K (n + 1)).subtype ∘ₗ LinearMap.fst K _ _) +
      leval (aux_sym_8060 i).2 ∘ₗ (degreeLT K (n + 1)).subtype ∘ₗ LinearMap.snd K _ _

private lemma aux_eq_lem_11974 {K : Type} [Field K] {M : ℕ} (n : ℕ) (aux_sym_8060 : Fin M → K × K)
    (AB : degreeLT K (n + 1) × degreeLT K (n + 1)) (i : Fin M) :
    linearMapDef_115 n aux_sym_8060 AB i = aux_sym_9266 AB.1 AB.2 (aux_sym_8060 i).1 (aux_sym_8060 i).2 := by
  simp [linearMapDef_115, aux_sym_9266, leval]

private lemma poly_le_lem_82 {K : Type} [Field K] {n : ℕ} {A : K[X]}
    (hA : A ∈ degreeLT K (n + 1)) : A.natDegree ≤ n := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE] at hA
  exact natDegree_le_of_degree_le hA

theorem aux_lem_5096 : polyDef_96 := by
  intro K _ M n aux_sym_8060 hM
  have hdim : finrank K (Fin M → K) <
      finrank K (degreeLT K (n + 1) × degreeLT K (n + 1)) := by
    rw [finrank_fin_fun, finrank_eq_card_basis (degreeLT.basisProd K (n + 1) (n + 1)),
      Fintype.card_fin]
    lia
  obtain ⟨⟨A, B⟩, aux_sym_5181, aux_sym_8036⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((linearMapDef_115 n aux_sym_8060).ker_ne_bot_of_finrank_lt hdim)
  refine ⟨A, B, ?_, poly_le_lem_82 A.2,
    poly_le_lem_82 B.2, fun i ↦ ?_⟩
  · by_contra! h
    exact aux_sym_8036 (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  · rw [← aux_eq_lem_11974 n aux_sym_8060 (A, B) i, LinearMap.mem_ker.1 aux_sym_5181, Pi.zero_apply]

end AuxNs3019.AuxNs3904
