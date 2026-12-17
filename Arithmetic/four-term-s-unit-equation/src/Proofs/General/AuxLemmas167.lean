import Proofs.Topology.ZmodPrimeEventually2

noncomputable section
namespace aux_sym_5167.G
open aux_sym_4249 aux_sym_4249.AuxNs1028

theorem aux_lem_19473 (h : ∀ T : AuxNs4834, T.AuxNs406 → auxDef_4707 T) : auxDef_195 := by
  intro T hT
  by_contra aux_sym_8036
  have key : ∀ i : ℕ, ∃ (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ),
      ((i : ℕ) : ℝ) ≤ J ∧ T.Val i J y ∧ M ≠ 0 ∧ aux_sym_17 M ≤ T.k * J ∧ ¬ AuxNs3792 T J y M := by
    intro i
    have hi : ¬ T.AuxNs1608 i i := fun hh => aux_sym_8036 ⟨i, i, hh⟩
    simp only [AuxNs4834.AuxNs1608, not_forall, exists_prop] at hi
    obtain ⟨J, aux_sym_5952, y, hy, M, hM, aux_sym_2101, hc⟩ := hi
    exact ⟨J, y, M, aux_sym_5952, hy, hM, aux_sym_2101, hc⟩
  choose J y M aux_sym_5952 using key
  obtain ⟨i, hi⟩ := h T hT J y M fun i => ⟨(aux_sym_5952 i).1, (aux_sym_5952 i).2.1, (aux_sym_5952 i).2.2.1, (aux_sym_5952 i).2.2.2.1⟩
  exact (aux_sym_5952 i).2.2.2.2 hi

theorem aux_lem_943 (hD : zmodPrimeListDef AuxNs4096.auxDef_1670) (hL : nnrealDef_55 AuxNs4096.auxDef_1670) (hA : auxDef_1698 AuxNs4096.auxDef_1670)
    (hR : AuxNs2484 AuxNs4096.auxDef_1670) (hB : auxDef_13123 AuxNs4096.auxDef_1670) : auxDef_195 :=
  aux_lem_19473 (hB hL (hA hD) hR)

theorem aux_lem_24996 (hP : ∀ R : AuxNs6363, 0 < R.n → Nonempty (AuxNs4096.AuxNs392 AuxNs4096.auxDef_1670 R))
    (hD : zmodPrimeListDef AuxNs4096.auxDef_1670) (hW : auxDef_3267 AuxNs4096.auxDef_1670) (hA : auxDef_1698 AuxNs4096.auxDef_1670)
    (hR : AuxNs2484 AuxNs4096.auxDef_1670) (hB : auxDef_13123 AuxNs4096.auxDef_1670) : auxDef_195 :=
  aux_lem_943 hD (hW hP) hA hR hB

end aux_sym_5167.G
