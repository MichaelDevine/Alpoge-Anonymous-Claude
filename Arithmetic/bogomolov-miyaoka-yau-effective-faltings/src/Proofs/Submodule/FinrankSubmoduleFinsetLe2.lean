import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair

open Module

namespace FinrankSubmoduleNs15

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

omit [AuxNs699 k F] in
theorem aux_le_lem_931 {D : AuxNs84 k F} (h : 0 ≤ D) : 0 ≤ D.aux_sym_377 := by
  unfold AuxNs84.aux_sym_377 Finsupp.sum
  exact Finset.sum_nonneg fun P _ => Finsupp.le_def.mp h P

omit [AuxNs699 k F] in
theorem finsupp_eq_lem_38 (P : aux_sym_9762 k F) : AuxNs84.aux_sym_377 (Finsupp.single P (1 : ℤ) : AuxNs84 k F) = 1 := by
  unfold AuxNs84.aux_sym_377
  exact Finsupp.sum_single_index rfl

theorem aux_lem_29187 {D : AuxNs84 k F} (hD : 0 ≤ D) :
    ∀ n : ℕ, (n : ℤ) ≤ D.aux_sym_377 → ∃ D' : AuxNs84 k F, 0 ≤ D' ∧ D' ≤ D ∧ D'.aux_sym_377 = n := by
  classical
  intro n
  induction n with
  | zero => exact fun _ => ⟨0, le_rfl, hD, by simp [AuxNs84.aux_sym_377]⟩
  | succ n ih =>
    intro hn
    push_cast at hn
    obtain ⟨D', h0, hle, aux_sym_8921⟩ := ih (by omega)
    obtain ⟨P, hP⟩ : ∃ P, D' P < D P := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      have h_step_12015 : D' = D := le_antisymm hle (Finsupp.le_def.mpr hc)
      rw [h_step_12015] at aux_sym_8921
      omega
    refine ⟨D' + Finsupp.single P 1, ?_, ?_, ?_⟩
    · rw [Finsupp.le_def]
      intro Q
      have h1 := Finsupp.le_def.mp h0 Q
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
      rw [Finsupp.single_apply]
      split_ifs <;> omega
    · rw [Finsupp.le_def]
      intro Q
      have h1 := Finsupp.le_def.mp hle Q
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        omega
      · omega
    · rw [AuxNs84.aux_lem_25787, aux_sym_8921, finsupp_eq_lem_38]
      push_cast
      ring

end FinrankSubmoduleNs15

open FinrankSubmoduleNs15 in
theorem aux_lem_10880 : auxDef_8185 := by
  intro hL k F _ _ _ _ X U c hU hdim hc
  have : FiniteDimensional k (X.R 2 0) := hL.fld_1753 k F _
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hU
  have hpos : 0 < finrank k U := by omega
  let b : Fin (finrank k U) → F := fun i => (Module.finBasis k U i : F)
  have aux_sym_989 : ∀ i, b i ≠ 0 := fun i h =>
    (Module.finBasis k U).ne_zero i (Subtype.ext (by simpa [b] using h))
  have h_step_5851 : ∀ i, b i ∈ U := fun i => (Module.finBasis k U i).2
  have aux_sym_8036 : (Finset.univ : Finset (Fin (finrank k U))).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  let φ : aux_sym_9762 k F → ℤ := fun P => Finset.univ.sup' aux_sym_8036 fun i => -P.aux_sym_61 (b i)
  have hφ : (Function.support φ).Finite := by
    refine (Set.finite_iUnion fun i => hL.fld_2726 k F (b i) (aux_sym_989 i)).subset ?_
    intro P hP
    simp only [Set.mem_iUnion]
    by_contra aux_sym_3246
    have h_step_50504 : ∀ i, P.aux_sym_61 (b i) = 0 := fun i => by
      by_contra h
      exact aux_sym_3246 ⟨i, h⟩
    apply hP
    simp only [φ, h_step_50504, neg_zero, Finset.sup'_const]
  let E : AuxNs84 k F := AuxNs84.auxDef_165 φ
  have hE : ∀ P, E P = φ P := AuxNs84.aux_eq_lem_7444 φ hφ
  have aux_sym_1561 : ∀ P i, -P.aux_sym_61 (b i) ≤ E P := fun P i => by
    rw [hE]
    exact Finset.le_sup' (fun i => -P.aux_sym_61 (b i)) (Finset.mem_univ i)
  have h_step_19212 : ∀ P, ∃ i, E P = -P.aux_sym_61 (b i) := fun P => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' aux_sym_8036 fun i => -P.aux_sym_61 (b i)
    exact ⟨i, (hE P).trans hi⟩
  have h_step_14723 : ∀ i, b i ∈ aux_sym_2217 k E := fun i => by
    rw [hL.aux_sym_3971]
    intro P
    exact Or.inr (by have := aux_sym_1561 P i; omega)
  have h_step_15072 : U ≤ aux_sym_2217 k E := by
    intro u hu
    have h' := congrArg Subtype.val ((Module.finBasis k U).sum_repr ⟨u, hu⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    rw [← h']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_step_14723 i)
  have h_step_33124 : E ≤ (2 : ℤ) • X.K := by
    rw [Finsupp.le_def]
    intro P
    obtain ⟨i, hi⟩ := h_step_19212 P
    have hm : b i ∈ aux_sym_2217 k ((2 : ℤ) • X.K + 0) := hU (h_step_5851 i)
    have h1 := (((hL.aux_sym_3971 k F _ _).mp hm) P).resolve_left (aux_sym_989 i)
    simp only [add_zero] at h1
    omega
  have h_step_10512 : ((2 : ℤ) • X.K).aux_sym_377 = 4 * (aux_sym_2928 k F : ℤ) - 4 := by
    rw [AuxNs84.aux_lem_9692, hL.fld_1093 k F X]
    ring
  have hD0 : 0 ≤ (2 : ℤ) • X.K - E := by
    rw [Finsupp.le_def]
    intro P
    have := Finsupp.le_def.mp h_step_33124 P
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have h_step_30953 : E.aux_sym_377 ≤ 4 * (aux_sym_2928 k F : ℤ) - 4 := by
    have := aux_le_lem_931 hD0
    rw [AuxNs84.aux_lem_22815, h_step_10512] at this
    omega
  refine ⟨E, ⟨h_step_15072, fun P => ?_⟩, ?_, h_step_30953⟩
  · obtain ⟨i, hi⟩ := h_step_19212 P
    exact ⟨b i, h_step_5851 i, aux_sym_989 i, by omega⟩
  by_contra hlt
  obtain ⟨D, h0, hle, aux_sym_8921⟩ := aux_lem_29187 hD0 (c + 1) (by
    rw [AuxNs84.aux_lem_22815, h_step_10512]
    push_cast
    omega)
  have h_step_52749 : E ≤ (2 : ℤ) • X.K - D := by
    rw [Finsupp.le_def]
    intro P
    have := Finsupp.le_def.mp hle P
    simp only [Finsupp.coe_sub, Pi.sub_apply] at this ⊢
    omega
  have h_step_55333 : U ≤ aux_sym_2217 k ((2 : ℤ) • X.K - D) := h_step_15072.trans (aux_le_lem_9854 hL.aux_sym_3971 h_step_52749)
  have h_step_5335 : ((2 : ℤ) • X.K - D).aux_sym_377 = 4 * (aux_sym_2928 k F : ℤ) - 4 - (c + 1) := by
    rw [AuxNs84.aux_lem_22815, h_step_10512, aux_sym_8921]
    push_cast
    ring
  have h_step_6363 := hL.fld_1690 k F ((2 : ℤ) • X.K - D) (by rw [h_step_5335]; omega)
  have : FiniteDimensional k (aux_sym_2217 k ((2 : ℤ) • X.K - D)) := hL.fld_1753 k F _
  have hmono := Submodule.finrank_mono h_step_55333
  rw [h_step_5335] at h_step_6363
  have : (finrank k U : ℤ) ≤ finrank k (aux_sym_2217 k ((2 : ℤ) • X.K - D)) := by exact_mod_cast hmono
  omega

end aux_sym_5167.AuxNs6291.Pair
